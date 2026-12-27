import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 10699336765825203077155) (lf 126454038577176) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 4765294659) (lf 8523603999)) (node (node (lf 1302673) (lf 3457357) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 128657222615126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477220814650114056) (lf 61030076604459)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (lf 1387141674136125460) (lf 6375989323) (lf 7449976881)) (node (node (lf 981886983952629915) (lf 10200743943) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124061) (lf 1540282755446259734) (lf 3547567))) (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 88253503491431971867082756) (lf 17046683688) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734412128323) (lf 1004422578034032798)) (node (node (lf 1319057) (lf 3359067) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 138555109113976) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 1941613)) (node (node (lf 118209782210711) (lf 3539325) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711974) (lf 1712209) (lf 16712016089)) (node (node (lf 12684894365) (lf 14630469639) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 136903762043033) (lf 3260687))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 119858981978166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630279) (lf 7315431461)) (node (node (lf 84672462880915) (lf 3391845) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 120410416439491) (lf 139104127639725)) (node (node (lf 119307817394327) (lf 10200743941) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297241) (lf 6107619411) (lf 2089087)) (node (node (lf 6375858207) (lf 12080021521) (lf 6375858207) (lf 6375858207)) (lf 4228309023) (lf 1558295504352788506) (lf 3375385))) (node (node (node (lf 1417361) (lf 3162439) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 117661166649416) (lf 58827831877675) (lf 58827831877675)) (lf 118211393167559) (lf 15638257831)) (node (node (lf 117108525670547) (lf 3539307) (lf 117108525670547) (lf 117108525670547)) (lf 3691421747) (lf 13758980293) (lf 61030076833871)) (node (node (lf 50031738740763) (lf 14630469637) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 121510330671253) (lf 2081016)) (node (node (lf 2214846489) (lf 15704342545) (lf 2214846489) (lf 2214846489)) (lf 860289795624386718) (lf 139103053717709) (lf 3391779)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 139648178307096) (lf 11476983971) (lf 11476983971)) (lf 5570617411) (lf 69825364451359)) (node (node (lf 1433735) (lf 3375445) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 126458467762266) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 13355938164705535279146)) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447573) (lf 7449862223) (lf 202317522370608)) (node (node (lf 2214830107) (lf 12080021511) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 119311441649815) (lf 3227913))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 5167980613) (lf 6376005665)) (node (node (lf 1543675923) (lf 3211615) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 43435877294147) (lf 7315742765)) (node (node (lf 7896026205551489900678) (lf 3441023) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437260579116744491030) (lf 663631) (lf 136904768684216)) (node (node (lf 14832607389) (lf 15704342535) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 136903761928345) (lf 3391763))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 138550679928886) (lf 819750800901554310) (lf 819750800901554310)) (lf 56630151028807) (lf 195720318058532)) (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 981897982156300482) (lf 138554371571884)) (node (node (lf 119309428007061) (lf 12080021509) (lf 119309428007061) (lf 119309428007061)) (lf 136351858475160) (lf 6107586579) (lf 210015244501054)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 34638576148527) (lf 121510733373595) (lf 3490073))) (node (node (node (lf 1679493) (lf 3375433) (lf 1679493) (lf 1679493)) (node (lf 10994736874783114616866) (lf 136352864600136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127008023044291) (lf 16040911015)) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (lf 3959873587) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 10404369013426501156891) (lf 15704342533) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105016045559979) (lf 118761551593620) (lf 3195139)) (node (node (lf 270365) (lf 16912449553) (lf 270365) (lf 270365)) (lf 1144019320927797406) (lf 1135028616763703452) (lf 3227941)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 13422362664) (lf 29139809902627) (lf 29139809902627)) (lf 1614019) (lf 122610245099727)) (node (node (lf 1695919) (lf 3490133) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 139652607492186) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 15906726091)) (node (node (lf 100615582834835) (lf 3187075) (lf 100615582834835) (lf 100615582834835)) (lf 101167217803412) (lf 16040730831) (lf 679987)) (node (node (lf 4093911069) (lf 12482723847) (lf 4093911069) (lf 4093911069)) (lf 4094074909) (lf 118761685827734) (lf 3195149))) (node (node (node (lf 73735) (lf 3522871) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 193520355377184)) (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 12175256455500821782594) (lf 1024109)) (node (node (lf 10330320810210796666888) (lf 57349) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015642742935) (lf 663625) (lf 25502392380)) (node (node (lf 2214846487) (lf 16912449543) (lf 2214846487) (lf 2214846487)) (lf 1135011022429847708) (lf 1117012018962432152) (lf 3227925))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 117660227125306) (lf 26940786663433) (lf 26940786663433)) (lf 56630687883331) (lf 196819964190790)) (node (node (lf 46732801155093) (lf 3457383) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 5436448843) (lf 7449960527)) (node (node (lf 7969822186296669536392) (lf 12482723845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399019) (lf 186922681647172) (lf 17114718431)) (node (node (lf 14966579355) (lf 14227767313) (lf 14966579355) (lf 14966579355)) (lf 96114251522628260181950494) (lf 999920078253801626) (lf 3244315))) (node (node (node (lf 918828892453732484) (lf 3490121) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 119860995244116) (lf 102815948431523) (lf 102815948431523)) (lf 8486466154191170060422) (lf 136904835915977)) (node (node (lf 7822230220957683957892) (lf 3506545) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959840787) (lf 15906611405) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 16912449541) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637226) (lf 52232641470535) (lf 3260675)) (node (node (lf 88521156264080) (lf 10200875032) (lf 88521156264080) (lf 88521156264080)) (lf 4094042145) (lf 6376087639) (lf 3211559)))) (node (node (node (node (lf 1597603) (lf 3277107) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 15435874344) (lf 29140078370853) (lf 29140078370853)) (lf 1613893) (lf 140202699612319)) (node (node (lf 270353) (lf 3424599) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 139653412798566) (lf 15906218155) (lf 15906218155)) (lf 128107132035209) (lf 16040943787)) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 14966972615) (lf 3080313)) (node (node (lf 10537361557) (lf 14227767303) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 136903762043093) (lf 3326221))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 102266795671606) (lf 56628540137507) (lf 56628540137507)) (lf 918844288368394372) (lf 1892515)) (node (node (lf 82814444134824463330082835) (lf 3490145) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228243495) (lf 129206509478091) (lf 8389500973)) (node (node (lf 1261025489527668744) (lf 139269) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 855785096552431766) (lf 5839167571) (lf 16980484317)) (node (node (lf 4228112411) (lf 10200743953) (lf 4228112411) (lf 4228112411)) (lf 4228341807) (lf 52232909905947) (lf 3211543))) (node (node (node (lf 368669) (lf 3195205) (lf 368669) (lf 368669)) (node (lf 1333088032240467976) (lf 136351925076026) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 98531217821735768159698950) (lf 1612349146650951718)) (node (node (lf 83418980840616371454885892) (lf 3391851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 401453) (lf 7315529805) (lf 7449927727)) (node (node (lf 32437673631771) (lf 14227767301) (lf 32437673631771) (lf 32437673631771)) (lf 34638576115755) (lf 186922681532436) (lf 140203706269886)) (node (node (lf 8191210140627843104918) (lf 14630469649) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 139103053766869) (lf 3490077))) (node (node (node (lf 385055) (lf 3244363) (lf 385055) (lf 385055)) (node (lf 129205167022243) (lf 138552693194836) (lf 129205167022243) (lf 129205167022243)) (lf 40136939708425) (lf 16644907208)) (node (node (lf 47830433718291) (lf 3424627) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834773) (lf 5436465223) (lf 1076488969238724782)) (node (node (lf 120409073901723) (lf 139271) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 3422855203) (lf 109961363914776) (lf 3422855203) (lf 3422855203)) (lf 1441185969645944864) (lf 6376054863) (lf 3408169))))) (node (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 128653061865496) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 1433745) (lf 3490125) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (lf 1477224663142154248) (lf 1630363545496281162)) (node (node (lf 47830836371475) (lf 3375481) (lf 47830836371475) (lf 47830836371475)) (lf 1387137825643986964) (lf 7449731147) (lf 7449747505)) (node (node (lf 981886983818403986) (lf 10201653272) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107771) (lf 12617996332616565440534) (lf 3383707))) (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 100067638165556) (lf 99517413499043) (lf 99517413499043)) (lf 5167947843) (lf 1144036915530088606)) (node (node (lf 1450129) (lf 3391835) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 139654620758136) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 893035)) (node (node (lf 6715326495144419672198) (lf 3359103) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036711958) (lf 5436465229) (lf 16712016057)) (node (node (lf 14832378013) (lf 14630838362) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 136903762026697) (lf 3293455))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 126456051843126) (lf 100617059360931) (lf 100617059360931)) (lf 47833655337027) (lf 23891640388)) (node (node (lf 1220629) (lf 3424613) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 129206509461699) (lf 138554371817676)) (node (node (lf 101715094462601) (lf 10201636888) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 5839151171) (lf 69826438225983)) (node (node (lf 86441664369572614550798358) (lf 12080783412) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341879) (lf 12765570287405265141786) (lf 3408153))) (node (node (node (lf 1679505) (lf 3211591) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 119860189937736) (lf 58827831894059) (lf 58827831894059)) (lf 127007486189767) (lf 131407277777095)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 14832738507) (lf 61030076833839)) (node (node (lf 50031738707987) (lf 14630821978) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455803985946) (lf 120960776315076) (lf 2064632)) (node (node (lf 270367) (lf 15704662122) (lf 270367) (lf 270367)) (lf 1144019321196298414) (lf 139103053717661) (lf 3522851)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 12080021544) (lf 1368227) (lf 1368227)) (lf 11880072519325024026691) (lf 69825364418639)) (node (node (lf 1695879) (lf 3391829) (lf 1695879) (lf 1695879)) (node (lf 7315267629) (lf 128657491050586) (lf 7315267629) (lf 7315267629)) (lf 110514274869385) (lf 1630362445917274154)) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103915996881045) (lf 14027448523) (lf 1657385143260282928)) (node (node (lf 1946378261) (lf 12080701492) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 122609976533143) (lf 3260681))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 117659824472116) (lf 30239321546787) (lf 30239321546787)) (lf 5704851525) (lf 23623090256)) (node (node (lf 1812111379) (lf 3277151) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 58829979623499) (lf 8389501035)) (node (node (lf 7896026205551422750854) (lf 3473791) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091751) (lf 5436448841) (lf 2072701)) (node (node (lf 8117414157133615939732) (lf 15704580202) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 851282596235411612) (lf 1117012018962530504) (lf 3522835))) (node (node (node (lf 684626317392527492) (lf 3473729) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 139650191573046) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687899719) (lf 195720318058532)) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 6789122479188201341064) (lf 12080685108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136351858458776) (lf 102157552558725185994768402) (lf 1720444884026638398)) (node (node (lf 14966595743) (lf 12483436602) (lf 14966595743) (lf 14966595743)) (lf 34638576148511) (lf 122610245001371) (lf 3522841))) (node (node (node (lf 1417373) (lf 3408201) (lf 1417373) (lf 1417373)) (node (lf 10994736881380318609451) (lf 138551887888456) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 127008023109831) (lf 15503777959)) (node (node (lf 117110136348821) (lf 3441009) (lf 117110136348821) (lf 117110136348821)) (lf 3691405347) (lf 15906513101) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 15704563818) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 120960574849172) (lf 3219847)) (node (node (lf 270361) (lf 16912621692) (lf 270361) (lf 270361)) (lf 4228358193) (lf 1135028616763637916) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 1597575) (lf 1597575)) (node (lf 2751766563) (lf 14227767336) (lf 2751766563) (lf 2751766563)) (lf 13624729795) (lf 140202699612375)) (node (node (lf 927837191354318982) (lf 3539285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 128658296356966) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035269) (lf 15906726059)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 103366241058964) (lf 13893198023) (lf 24830951474)) (node (node (lf 4093878293) (lf 12483354682) (lf 4093878293) (lf 4093878293)) (lf 8389107765) (lf 999917878962077846) (lf 3244301))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 136351522422836) (lf 56628540153895) (lf 56628540153895)) (lf 117111747289283) (lf 23622975520)) (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (lf 3154468903) (lf 12175328513094859710530) (lf 893005)) (node (node (lf 1261025489527685140) (lf 1105925) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 104465954168998) (lf 114912791199888) (lf 208915598770236)) (node (node (lf 4228128799) (lf 16912539772) (lf 4228128799) (lf 4228128799)) (lf 1135011022027194524) (lf 1117012018828214424) (lf 3277077))) (node (node (node (lf 368657) (lf 3424579) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (lf 56630687948871) (lf 196819964190758)) (node (node (lf 46732801187861) (lf 3506535) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 5167996997) (lf 7449960495)) (node (node (lf 7969822190145161576584) (lf 12483338298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638710399003) (lf 186922681647124) (lf 17114718399)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 120960977551514) (lf 3277083))) (node (node (node (lf 253969) (lf 3539273) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (lf 8486466157489704943750) (lf 136355080093896)) (node (node (lf 7822230220957885309060) (lf 3539313) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 92484965266054652776169490) (lf 8707854109071898132676) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 52232641470487) (lf 3293443)) (node (node (lf 1335331) (lf 98966247473176) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 6376087631) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3375413) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3020234789) (lf 15704342568) (lf 3020234789) (lf 3020234789)) (lf 42336097181763) (lf 140202699579599)) (node (node (lf 401425) (lf 3473751) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 136355146301546) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 131407411765419)) (node (node (lf 100615985488019) (lf 3441021) (lf 100615985488019) (lf 100615985488019)) (lf 34638307680279) (lf 16040714439) (lf 3080313)) (node (node (lf 12684861595) (lf 14228185172) (lf 12684861595) (lf 12684861595)) (lf 95509714816837451367415836) (lf 119311441764505) (lf 3162383))) (node (node (node (lf 1237127) (lf 3277117) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 109963377180726) (lf 56628540203047) (lf 56628540203047)) (lf 954873085387358340) (lf 1925315)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 120410282221763) (lf 8389501005)) (node (node (lf 84122774184073) (lf 1187845) (lf 84122774184073) (lf 84122774184073)) (lf 104465886920854) (lf 6107603027) (lf 16980484285)) (node (node (lf 6375596059) (lf 10201735192) (lf 6375596059) (lf 6375596059)) (lf 4228341791) (lf 1558297154224275530) (lf 3227927))) (node (node (node (lf 630829) (lf 3227973) (lf 630829) (lf 630829)) (node (lf 1333091880732508168) (lf 138550948364346) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 113812943986883) (lf 1612349146650951718)) (node (node (lf 99516071190675) (lf 3441003) (lf 99516071190675) (lf 99516071190675)) (lf 401449) (lf 7315497029) (lf 8523735119)) (node (node (lf 32437539397651) (lf 14228168788) (lf 32437539397651) (lf 32437539397651)) (lf 32439015923739) (lf 121510599237829) (lf 17114833145)) (node (node (lf 1318945) (lf 14630920282) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 121510733455517) (lf 3522845))) (node (node (node (lf 647199) (lf 3260747) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 139652204838996) (lf 837765199746654370) (lf 837765199746654370)) (lf 44535120453641) (lf 1925227)) (node (node (lf 30238650343447) (lf 3473779) (lf 30238650343447) (lf 30238650343447)) (lf 29140480991253) (lf 6376005711) (lf 1144045712696787118)) (node (node (lf 120409073868947) (lf 1187847) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 12617996332616565440534) (lf 3449251)) (node (node (lf 2886000675) (lf 116558433779736) (lf 2886000675) (lf 2886000675)) (lf 175926021586976) (lf 8523604055) (lf 3424553))))) (node (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 136349643374616) (lf 11476967587) (lf 11476967587)) (lf 5570601027) (lf 69825364451415)) (node (node (lf 1695889) (lf 3195219) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 138552827412566) (lf 3288703019) (lf 3288703019)) (lf 1477224663142137864) (lf 1630363545496281130)) (node (node (lf 47832446984211) (lf 3408249) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 6375989319) (lf 7315529777)) (node (node (lf 981886983952621714) (lf 327687) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504365) (lf 122610110881991) (lf 3178761))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 94569074278532) (lf 102266661453876) (lf 94569074278532) (lf 94569074278532)) (lf 5704818755) (lf 1144036915530023070)) (node (node (lf 1712273) (lf 3440987) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 139654889193596) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443753096) (lf 8389501035)) (node (node (lf 7895918115861830975622) (lf 3383707) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146124410372118) (lf 5436465229) (lf 16711884985)) (node (node (lf 12684861589) (lf 15435874311) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 119311307448473) (lf 3326223))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 128655075131446) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 23891640356)) (node (node (lf 29138736029715) (lf 3457381) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 129207314800843) (lf 138554371817644)) (node (node (lf 119309428007063) (lf 327685) (lf 119309428007063) (lf 119309428007063)) (lf 101717040857240) (lf 5839151123) (lf 210015244632158)) (node (node (lf 10805829787) (lf 12214255633) (lf 10805829787) (lf 10805829787)) (lf 8523341871) (lf 122610379350219) (lf 3424537))) (node (node (node (lf 1286277) (lf 3227975) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 126457259802696) (lf 58827831861283) (lf 58827831861283)) (lf 127008023060679) (lf 131407277777063)) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 15906480331) (lf 69826438291535)) (node (node (lf 10404224882845128286226) (lf 15435874309) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 3162371)) (node (node (lf 2214830105) (lf 16643981329) (lf 2214830105) (lf 2214830105)) (lf 1144019321196298398) (lf 1135028616763703500) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 12214255656) (lf 1400995) (lf 1400995)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 1433759) (lf 3424597) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 136354072559706) (lf 4094009381) (lf 4094009381)) (lf 119311039013063) (lf 1630363545428901930)) (node (node (lf 84023517546408279781031942) (lf 3506553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366442524836) (lf 14027448519) (lf 202317522141232)) (node (node (lf 4093878299) (lf 12214255623) (lf 4093878299) (lf 4093878299)) (lf 68723570860061) (lf 122060287959238) (lf 3326217))) (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 119858847760436) (lf 56627600613411) (lf 56627600613411)) (lf 5704884293) (lf 23623090208)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 58829979639883) (lf 7315742797)) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 5436448841) (lf 25502392428)) (node (node (lf 1302559) (lf 16643981319) (lf 1302559) (lf 1302559)) (lf 1135011022429913260) (lf 977398781112287384) (lf 3178773))) (node (node (node (lf 7379382255801213173892) (lf 3506497) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981061849222) (lf 109963645616186) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 47834057990211) (lf 1892455)) (node (node (lf 29139004497941) (lf 3408231) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 1053962173263995074) (lf 7449960551)) (node (node (lf 7969714099905612644488) (lf 12214255621) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 13422362641) (lf 10671579287) (lf 10671579287)) (lf 69823216705591) (lf 122060556427466) (lf 3162395))) (node (node (node (lf 1679517) (lf 3424585) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 139651399532616) (lf 102816082665643) (lf 102816082665643)) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 6641530511650192507012) (lf 3457393) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3691405331) (lf 14832738501) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 16643981317) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 990910679573102740) (lf 3227907)) (node (node (lf 88521290514576) (lf 17046683665) (lf 88521290514576) (lf 88521290514576)) (lf 4228358177) (lf 1135028616360984732) (lf 3326245)))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1335443) (lf 1335443)) (node (lf 3020202019) (lf 14362001448) (lf 3020202019) (lf 3020202019)) (lf 1630403) (lf 122610245099679)) (node (node (lf 1187857) (lf 3359063) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 136354877866086) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 130307900137643)) (node (node (lf 100615985504407) (lf 3375485) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163456660) (lf 14966972619) (lf 2039929)) (node (node (lf 10478020867438799962132) (lf 13422362631) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 8389107757) (lf 122060220711062) (lf 3260685))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 138550545711156) (lf 30239724199971) (lf 30239724199971)) (lf 117111747322053) (lf 1925351)) (node (node (lf 5570224147) (lf 3440993) (lf 5570224147) (lf 5570224147)) (lf 4228243499) (lf 12175328519692063703115) (lf 892973)) (node (node (lf 1261021641035644936) (lf 1089543) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 104465954168982) (lf 114912791167120) (lf 208915598770236)) (node (node (lf 6375612447) (lf 17046683655) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 1794139) (lf 3326229))) (node (node (node (lf 630801) (lf 3490115) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 126456320278586) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98530627489893313900199942) (lf 1612349146650951718)) (node (node (lf 83417800140907063963435012) (lf 3539303) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 401455) (lf 7315497035) (lf 8523735143)) (node (node (lf 7969822190145161560200) (lf 13422362629) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487979) (lf 1531270608053633044) (lf 17114587327)) (node (node (lf 14966579351) (lf 14362001425) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 122060489179290) (lf 3391773))) (node (node (node (lf 385041) (lf 3162443) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 128657088397396) (lf 102816082649251) (lf 102816082649251)) (lf 1646665) (lf 16644907238)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1695823) (lf 1144045712696983758)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 47834326425623) (lf 3326211)) (node (node (lf 2617548835) (lf 100065759117336) (lf 2617548835) (lf 2617548835)) (lf 175926021685296) (lf 8523604059) (lf 3309863)))) (node (node (node (node (lf 1089541) (lf 3391797) (lf 1089541) (lf 1089541)) (node (lf 3557105701) (lf 16643981352) (lf 3557105701) (lf 3557105701)) (lf 46734143692867) (lf 140202699579551)) (node (node (lf 663569) (lf 3490135) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 138554169589866) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 15772246187)) (node (node (lf 118208171532435) (lf 3473789) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 16040845519) (lf 3080313)) (node (node (lf 14832345243) (lf 14362001415) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 136903762043081) (lf 3211535))) (node (node (node (lf 1368199) (lf 3309885) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 116560447045686) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 954875284410613892) (lf 1925283)) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 129206375243971) (lf 8389500973)) (node (node (lf 101715094462613) (lf 1089553) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974297) (lf 5704933443) (lf 16980353213)) (node (node (lf 4228112407) (lf 327697) (lf 4228112407) (lf 4228112407)) (lf 8523341883) (lf 1558297154224275482) (lf 3277079))) (node (node (node (lf 9887797121271134814212) (lf 3293509) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1333091880732491784) (lf 139650460008506) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 118210990497987) (lf 16040927463)) (node (node (lf 117108257235091) (lf 3457387) (lf 117108257235091) (lf 117108257235091)) (lf 11879694480) (lf 12249124497688531386436) (lf 8523735087)) (node (node (lf 50031738724379) (lf 14362001413) (lf 50031738724379) (lf 50031738724379)) (lf 94902964506261946789871642) (lf 121510599237781) (lf 17047716088)) (node (node (lf 2214846493) (lf 15435874321) (lf 2214846493) (lf 2214846493)) (lf 140200551833775) (lf 139103053766861) (lf 3359007))) (node (node (node (lf 647215) (lf 3342667) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 119861129461846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 61030211084363)) (node (node (lf 47830836387863) (lf 3506547) (lf 47830836387863) (lf 47830836387863)) (lf 33538661720085) (lf 7449747535) (lf 1144045712428351662)) (node (node (lf 837756402579759250) (lf 1105937) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124085) (lf 1540282755446358038) (lf 3482023)) (node (node (lf 3422871587) (lf 117657945423896) (lf 3422871587) (lf 3422871587)) (lf 175925887369248) (lf 6376054815) (lf 3457321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351843) (lf 138548666662936) (lf 1351843) (lf 1351843)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 1302663) (lf 3342675) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 139652339056726) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 13355938164705535279146)) (node (node (lf 47832447049751) (lf 3424633) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674136010772) (lf 7449731143) (lf 202317522370640)) (node (node (lf 1286173) (lf 1105960) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 122610110881943) (lf 3211529))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 98967120789636) (lf 109963242962996) (lf 98967120789636) (lf 98967120789636)) (lf 46734412161093) (lf 1144036915261587614)) (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 1663051) (lf 7315742797)) (node (node (lf 7896026202252887867526) (lf 3408255) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036613654) (lf 5436465225) (lf 136904835801273)) (node (node (lf 14832345237) (lf 15436144742) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 136903762026649) (lf 3358995))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (lf 47834058006599) (lf 23891312676)) (node (node (lf 46730922074131) (lf 3506533) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 129207314768067) (lf 130307833036972)) (node (node (lf 101715094446217) (lf 1089576) (lf 101715094446217) (lf 101715094446217)) (lf 136351858475188) (lf 6107586627) (lf 210015244632126)) (node (node (lf 10805829783) (lf 12215001142) (lf 10805829783) (lf 10805829783)) (lf 8523341855) (lf 122610379350171) (lf 3473689))) (node (node (node (lf 1417349) (lf 3342663) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 128656283091016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393151171) (lf 16040911047)) (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 14027432133) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 15436128358) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834533905444192282) (lf 120960776315028) (lf 3187075)) (node (node (lf 2214830105) (lf 16644186232) (lf 2214830105) (lf 2214830105)) (lf 1144019321196232862) (lf 995415378645057692) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 12482723880) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 105785658223678075989245982)) (node (node (lf 1695903) (lf 3473749) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 138553095848026) (lf 7315234853) (lf 7315234853)) (lf 128107668906183) (lf 131407546245323)) (node (node (lf 87421443301523) (lf 3539321) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524820) (lf 14966989007) (lf 202317387923504)) (node (node (lf 2214830101) (lf 12214919222) (lf 2214830101) (lf 2214830101)) (lf 4094074925) (lf 122060287959190) (lf 3178765))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 126455917625396) (lf 30239724216359) (lf 30239724216359)) (lf 97926090784102505085681668) (lf 193520355377184)) (node (node (lf 5570207763) (lf 3342687) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 58829979607107) (lf 7315742765)) (node (node (lf 18143619768341) (lf 3539327) (lf 18143619768341) (lf 18143619768341)) (lf 101717107859607) (lf 663629) (lf 208915598770236)) (node (node (lf 2214846491) (lf 16644104312) (lf 2214846491) (lf 2214846491)) (lf 1135011022429913244) (lf 1117012018962530456) (lf 3195157))) (node (node (node (lf 900799099506311300) (lf 3522881) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26940786663461) (lf 116560715481146) (lf 26940786663461) (lf 26940786663461)) (lf 56630151012419) (lf 61029808136231)) (node (node (lf 46731190542357) (lf 3424615) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 1679437) (lf 8523735147)) (node (node (lf 7969822190145161576596) (lf 12214902838) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399027) (lf 46734814781461) (lf 1720444884026638398)) (node (node (lf 12819095707) (lf 13422960712) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 122060556427418) (lf 3195163))) (node (node (node (lf 1679533) (lf 3457353) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 117661971955796) (lf 129204361732267) (lf 129204361732267)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 7822122132367603810436) (lf 3482023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 15906480325) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 16644087928) (lf 102814874558611) (lf 102814874558611)) (lf 105015911211163) (lf 1761367) (lf 3252619)) (node (node (lf 88521290481808) (lf 17046839422) (lf 88521290481808) (lf 88521290481808)) (lf 4228259873) (lf 1826911) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3227955) (lf 1597587) (lf 1597587)) (node (lf 3557072931) (lf 14630469672) (lf 3557072931) (lf 3557072931)) (lf 1663171) (lf 140202699612367)) (node (node (lf 139273) (lf 3408215) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 138553901154406) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 16040943819)) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 16040714443) (lf 3080313)) (node (node (lf 10805813403) (lf 13422878792) (lf 10805813403) (lf 10805813403)) (lf 8389107741) (lf 119311441764553) (lf 3293453))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 139650057355316) (lf 56628003266595) (lf 56628003266595)) (lf 7822338331541218279556) (lf 1892547)) (node (node (lf 3422773267) (lf 3473761) (lf 3422773267) (lf 3422773267)) (lf 7449468971) (lf 120410416455883) (lf 8389501005)) (node (node (lf 1261025489527685128) (lf 1106053) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101167352037526) (lf 114912656949392) (lf 208915598770236)) (node (node (lf 2080595991) (lf 17046757502) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 52232909905995) (lf 3162391))) (node (node (node (lf 368645) (lf 3178821) (lf 368645) (lf 368645)) (node (lf 1333091880732508196) (lf 128655343566906) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 98531217785703672605851654) (lf 196819494158374)) (node (node (lf 83418980732527781374738436) (lf 3359083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288703017) (lf 5436448837) (lf 7449927759)) (node (node (lf 1269787) (lf 13422862408) (lf 1269787) (lf 1269787)) (lf 33539064487963) (lf 1531270608053633044) (lf 140203773386943)) (node (node (lf 14966841503) (lf 14362484822) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 121510733455565) (lf 3440925))) (node (node (node (lf 647185) (lf 3195211) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (lf 44535120453701) (lf 15638249672)) (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 33538661834789) (lf 5436465227) (lf 1144045712696983726)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 103366643761306) (lf 52232641372183) (lf 3350935)) (node (node (lf 2885984291) (lf 102264782405656) (lf 2885984291) (lf 2885984291)) (lf 175926021685280) (lf 6376087583) (lf 3375401)))) (node (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 3557138469) (lf 16912449576) (lf 3557138469) (lf 3557138469)) (lf 4899512387) (lf 1144036915530088654)) (node (node (lf 1187977) (lf 3539287) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 139653681234026) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 3506557) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 10805813397) (lf 14362402902) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 119311441666201) (lf 3244303))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 117659958689846) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 954875284611965060) (lf 128658297077922)) (node (node (lf 10403111059) (lf 3375461) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 129207314784459) (lf 139104127639757)) (node (node (lf 119307280507029) (lf 1187973) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297269) (lf 5704933395) (lf 139104060407996)) (node (node (lf 6375596055) (lf 1187880) (lf 6375596055) (lf 6375596055)) (lf 4228309039) (lf 1558297154224209946) (lf 3326231))) (node (node (node (lf 1286289) (lf 3342661) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 127007083520195) (lf 15638257863)) (node (node (lf 99516339626131) (lf 3506539) (lf 99516339626131) (lf 99516339626131)) (lf 11879678096) (lf 14027432139) (lf 69826438324327)) (node (node (lf 50029859659795) (lf 14362386518) (lf 50029859659795) (lf 50029859659795)) (lf 11584834534455804051498) (lf 119311307415701) (lf 2081020)) (node (node (lf 2214846489) (lf 15436226662) (lf 2214846489) (lf 2214846489)) (lf 140200551833759) (lf 139103053766813) (lf 3522847))) (node (node (node (lf 9961593105864873607174) (lf 3391821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 126458199326806) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 61030211084331)) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (lf 1387141674136125476) (lf 5302214727) (lf 7449976913)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124077) (lf 1540278906820018198) (lf 3514795)) (node (node (lf 3422904355) (lf 119856968712216) (lf 3422904355) (lf 3422904355)) (lf 1597507) (lf 8523604047) (lf 3506473))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c5df8c1297b300940118021103a222c60f4b53804a008c010801f164a16442208519177e2554240886b0ef220741818b5305c225325dfcbd904522efc19b894c96a72d444a88b530669310e5b48306988300044a085a108fe252407a802300420d044a682e10606206c40f87830ef6248c48d858f0bde30fc4ba875b157225c261fc3c30e9130f622585fb18772fcc61ccb430af12fbe4848898977b2ba42bc47fb924a225223fc7fb01ea11fc3908bef000225041a180f5127624cc011801f003a251416d825d0ff21de44458bab12b203a40a8804f0ce22ef45ec447f800225041a18025003e1ca42d385a912b225545d5853111161de443588b308fe15dc3154c3585420c423fdc95d0002250407a893b0046007c3fd8975186a2564615888b0ef21fe44a28c3785b609723fdc95d01ea1fec5f7c94d166221c61148bd88ff703d4011801f0786251416d825d0fee1fe43fd87ff0f061de43bd877f1246222c42488710e922fbc1fd4c0d965222fa5eccc0d17b130d61a185a101d22c940a785670c3a068c0f64c338e821d7a618c1db02a520fe3d088e3107d30be2258650985b0e4c4b84bd1804600841708b80800300045e8896c97b713ec5ed4c2b804a00842ac4bef804a008400f85ef0c5215644ac858f0b2a165c2208bee8f4b0c7c1fd477780fe1ddc3d24c298e9a309e1fd87030c61306e1c4836097d314c43184bb3980e1d125d7c8cb124a21a2000cc1b01fe03f407a80008ffb15042f885bc800307ac00f802102721f1c3be87fd0f8a1dec45a87c10f06248c4a68023175e25245f4839312e21d6c4ba85fb0e9218c43a283c507d614a436a800117652ebe011801f166208a45d74c2582f61752611cbd509092f8e5f185589843222c48c88b2983f0c0c3888554983b10342374c1b92ba03d40128021003e07ac09c87c30f8a1de43bd888b116a3064592855912b130662f7862c982f1b943a24c158ef2222c2ac4c1392aa14c42424c11867e1ca2607c1eb027130365f88bfe981705ec1bc48018f022002604c9090ff5301e5b188be980b075c601c2cb07cd30065fe873097832f043fd4bff804a008c3234bfd9556207a5fdcaab11192fe636a865097ef1b543294bf587ae0dca5f9c5fb0e912fc65e987f897df11fc4aa4bd183d6008400f8bd097db1d145f5cb6311612fa60118021003e04e41838be797ae1f0a5f2c2cb01252f8e4468be18c662f7e3bd88b495cb2b944914bdd97ae211a5edc4fd0e892f66011801f175d2f5e48c881c97ab21ac5e9c91911812f4638d8139179f24345e6c8bb0f912f2e21a85629793209c5e3c92510892efe5978bbe978b1dec48347cd92221f325e1c907178324244244bbf92ca08cc4a24bbd846625925ddc7490a121d1a3cec07f02ce1e743e7c9130f9d2ee6358864496cb1c6c5b28748976f1b6c3a24bb58f06248c3a44bb384aa25125d8c3a106e52ebe12c8944975700940108baa975b242c57f8652975714e42aa4ba9867e0cd25d3c3830e612e963be87fc97471c4c40d892511e92e863088b9f898a17525cec4330ac52e6e4828b999232245a5cbc779122e1cc25cac5990e512c365868922966f00940108b3697272b2440d4b918ef223325c7c5f50e912e362f7858e926324c43fe4b8b960e0bfa412c78110492e264458b878ef22e16482871a97072d9438d4b818e3a24145bfc919103a0c0a5bec77f11212dee220859096f315545bbc8c511de223a5bac30316e722445b8c8bb10452dbe4358b6d9232222a5b5c64716d32bcc4104b678daa1c7c3a38b6592062d8e492892296c32ca44814b5f8c8e2d76584871c96b7241c5acc90911d52d5e309859492731124328493191de242a000c939000224c45aac07f04821e7c3f9c9010fe520ce3c1883296a724ec49983d507a6024a5a8c2e3169f008c0108302969b119459a4b4784ba2d1c3fe4b4b88822cd25a4c77f10e12d1e3be890b0e3d2d1622985790a1219425a1c899121224a25a0c79f167f24044324b3d8a82180c59dc4530af12ce62208650966f14ec2aa4b358b2e1642583c71d160e2072599c53b12b12cc619f8336965f11942ce859090131f4c4718808965b0b8c1c482fe96570b8411983030cae206c594c92511952c9e2158646964b16642c74b238556099a590c8751222215a58fc6f30a36024a58ec6a30d092c6e35586829633245446bc92511ad2c5e31c801a962b139414c8070962713942e94b1184ae2c3e4658b0d924a1fda585c26d06e92c264608b0792322412582c107020a2aca581c3210ca62c064168aff91de234257ec0c30aa52bee1ed861d0eb12be60d4837295ef0dcc0eb85ce95eb05ec2e74af38efa2312578c0ff06452bbe215855095db08cc1904aeb8afa154c574cae511292b9e3bc888b0aa52b963c1888895a3001c10f8ad095c717740384ae1874a2b0256fc59f0b212b763ce879180ba1dac3c84adb8d9a194a56cc765000d2b5e31d863d00352b560698ad3800e2b4602e8765159f24443c74acd8e3a0c84565c903159324944134ac7912a1e0c4818716958b11042bc4ac391961942560c6c10d7e01c255fc4c5157b185c2e64abb879a1d1a55cc6b1156f0e4c3974ab588ca1632559c23904762ac6003807f0ed2244c3ce4aaf8f3a01fa556c72d15571dec48d4aa982321642553c0e90ad1) (ReplayFast.packedGroup 6 0x271c19a83b503d60fca661c5a70b52274c4e78539085615545fdcbfb0e69330610789bf043a270c030805f139633540618cd713ae330c4dd85a70b5204fc4e989cf0a7210ac2aa88890f0623d466589c7061a0cd466083b0998726fc66a80c319ae275c10780830102018402f876f01ea03fc18689c70762330c19a43f38272094c1f94cd78b3a16844e789bb03d6315a66ac20f062133360f589ba99932e1c39289e695572aac4614cbf867e0c3265ec5310e0d32a6298870e970f2e1c35647678896195a3b2c6df0ca51ab64f188f7122e26fc65e89e70ece1ab43b289bb06f61c74483877b109230660f588a985b60ff23b2c37b0e3a241c3bd884912061e0c413821d138633a419e89c706f6083c3b283a10e22272c1db8321049e0fd23e4c0e906251ab64df821d1386083c35683128f1f10a432146ad93c61ab42ae89170f1e33823dbc54315b11e3e031806119b11dbe0f581328ecf26fc10e89c3041e1d9c186476b81fe1da61db83228ecf083c4df821d13861ab43b389bb197a33544f3476781d20c42356ccbd0d5a26fc10e89c3122e23dc44589d30a7215bc10785af0aa2154c32080c306220c4c3b2837b19511d960a4833d062633344e346ad937e32f44f3821d1386084c10d88c11116278c4eb8cd70ede167c2cd833d19ba273c4e989c70d5a190438d89070ef6212445a897b127602542ac8551015e14f429d80070eca1da43b3876b0f1e22a402e81e9032618cc31683f70a4e0f0c1e0860e8edf245c4f18ce1041e23044df821d0436084c65e89d719ae1dbc4e989bb13ce222c4f1808500c6017c49f87b7018603bc00b80a7017a132c668897b1276025438d89070ef622d465f8425000e1d943b3878f00ba079c2a9853b13b630642ea47b793c6230465e89e7137e083c10e821b13ae335c3b789d319a226ec4e1897b1276025438d8907121a1dec3bf88490f920c4c1bd8cc907420d2406380cf139607ac18b805d07ee0ff43c783bb04a61d9c09b87b702191dbe4dd89d7137e279c2cb89cf0e36241c486877b0efe212445a87c90ede0d22675c6a10e7d33a64f58ce78d561cba3b7c043138625ec04a831703d604e409b80c301520c4c1bd83f707fa06f4169810d0f761dbc3cf807f0a4e18ca672c73d0625338e119865699c327ac66fc6ab0e5933762cf859b139e31dc4e94cd7937e08744e1888b041e335c4dd859f0b36273c4e9842b0622030c2ac4cdb8a7a14fc5694acb95960c8a66bc9bf197a335c4f34cd98d8e1cfa664c37b1991335e10e89c3041e0c3466ac37b1992334e061831099a31ab4667c42d0c8533260f5871f120e24343bd877f10921f241fe8253027132fe32185590aa21ab465f4cbd9182278c65e8cb8997f14f465f4cc5904e24943e04cbd937e084c10d888b1976275c65e89cf0b4616a44e989bb085a109429c8553197f25ec49d8095018e033c5694cbd937e10ac4e985a71376010c20f84291976275c320821d1386084c10d891711ee083c2988cbf198a271c65e8cc9061a27ac666c3a11396332e1748712997b07ac65e4cc98e5e331e1bd830c998b169c040897f067e0c4418680e306f604945d48ca91983020c0408cc099871d6c1f34cbf8b4e26ec4eb897b127602543888545000e1d943b3878f00ba079c65e89bb13ae083c041808112fe32fc4e38311061a038c1bd81250e5e2ea44f58cc18eb60e841f34cbf81fe04dc3e087c50f061dec41388eb064a093c3874cbd867e271c07f82db026e1c3c5accb590f8932ee2ce8599139e10ac4e94cb98d46190a65bc3b5067532d600387f11967244c3b44cb183d60ff2657c1e915bb2b7403f4cad851a32ae14483f499531cbc4f54ca7888215fa567c05d159e1fba652c0ff0afd328e146828907f9328622585310e0e239c561c9251585327e1708322993b1a3434284d50961326e0f183c107f5326629c89d6992f03341804c9583d618c2649c37d07ed324607a8594991f07ac09b4c8d92f624ec04a80f701f62aca645c6cb0452194a644c2e306fa0bfa643c78f00b931d62f785f518e932161c98c838e6232065cd871a98ff2ab44834c7d8ef2245c55c4c7b8a7231e6068855298ef10ac3214c758b9a276a639c2e715b131c63bc8917156d31be5bc864295b31d9c56c4c6d889615e2635cc67121931a648f8c6796fa154a632c0d10601318e24f89ce98c310ac62fc64316ee154262ec26104ca16f42dd815d02c612bc2558ad28e970ef43a54875922221d21d7c40f09c210f21d6c3af00d60eb262dc4ed086d3166276843c98af010c09c4c55950e166453d4c538baa17342ca80bf0bbe05f2571c5df15c5304e609881c98a3166c2c84c4f978a1c5a437c8ef10dd31365c48baa989717c43164c4984520c82623c66b0b29311615883fa982b1c6c60a890498832db44824b4784aa2d1c4a24c2d87861d1a5a3c023003e0b6c5a34c1f84520cda5ecc8950af12d4e396887196c6245223fc5a10e5109564b68b5304aa25345ec80f510e20cda12ac47f1292008c0108254982724643fc4bd988fe25240008941004600841a0894d04ab25141708303103620743c1877911ea248c3fc884704aa25d461f85730e250956011801f05b6095418f875b185a0fd25dfc5fb187d2d4e4b6847f129200044a080f512ba16846208b5312b22f643bc886b004a)) (q (ReplayFast.packedGroup 6 0x27c315862d0a6207ac4e789bb0b460d040aa80c3060136be5d98db313ce36a46c18d230bde021404087550c42171c6d74dbf843a26fa6d7c9eb1b7e37044598779122e36ba6e1c0a1013e0d0c2d38d9a9b83028404f862b0c5a14c40f589cf1376168c1a18d9a9b7f27ac4e1839305c226fc10e8c0198020bfa6dec1eb1a3636ee6d5862c9b730dec6d4873113d535f66be814c9b6f0e243984db3990236ca6dac06300be17aa6d9cda913d636c6358872c9b5f2e9c4e58dad86e60dec3984dab8ff622c26d4cd231766021404085d90c41369e5ef89ce98ff1c643588c7e9b4b2ca448a4da3810225fc09e80bb024536863838d9f9246367649288e69b3703a40aa4d9990e21cc26cbcc7f0e31365636a8d6a9a47348c6c1cd830ebd35866b089e29b27200412e4d918c5a363e3988d8d973222ca6c5c0a1013e04646c4c34102a5360e5d98085010217643124d2380be018c30985eb0bde1d6c4f38bdf139e348c6bf8bb30b2e0294050809f02a605542c58d7d8ac21272691cbb30bde017c03186130bd61d6c4f38bdf139e360c6be8d89166a047c6914d8988ca19d26c3c9e31b0b1b343284d839766017c03186130bd61d6c4f385ef014a027c2cb84a509461064220846513be1c644818905120e1e0c3bc877b1196230445a86511b03190c37f862a9afb2ecc02f80630c2617ac3ad89e70bde1c64483877b116a35444e785970bde017c03186130bd61d6c4f38d7d1aff34c44dd4d7d8bde2ecc02f80630c2617ac3ad89e70e32241c3bd88b51aa2273c48287791182029404f897f127e35f459a849d02261064218801b197218f44f14d7d8142027c2c58d71029935ee07a8b7a9af30b8417f4d6f818635ba3bfc77f117135de60488b49aeb038c1894d73823231426b8c34701d20d226b7c4190ad1337610e86449767018c02f8cdd1766184c2f34d6d8d320de26b5cb830e8935961b989ca976727bc66e85ef1aca273c5d989e70e2e240c3c189231a1e278c31a89ef0bde277c36a8744976727bc2f780a5013e018c49f859d1ab6277c36a8bb313c618ec21e849d088219446b4c8cf0ef6359e494874497671b543a2892312521e0c3bd88e7119e194c4df86a31766093c3844d659aa222c43c189231ac7358c68789e29ac71d1436a8d618c6a277a6afc6a10c85357622a8b41968201fa5efcd5117be1c5a6adc0a5013e1194338859d094535662ce87289aaf07ac3164d5581a20c0a6a9c2330ca53546298862a972308cc3898653172223da6a7c3c3187e0c846a6c929105724244154d4b9252352648488ce9a8f087417f8d4596d22c9a6a1c92d16fa1542635cc6b0e39350606185569a7f018c02f85ec99bb0214040862700c6017c66e85ec9a7b0df41b0477f99521dfc4784d09913a22ec4174cdd8102021431085c719ba17bc6844d3b802a005c31f4d2d912e246447b4d099a5a342269cc233137d34de29c844b085615e4574cae90aa134d620a8411093d34ce052809f010a25fc031893f08e610f424f4d2d93a6275c38a85ab0e361c5429c80a5013e240c48287830ef22254445857d0af234442a880f50882030c20c80c1093e348e33a8b1792fe24fc31b8b1699bb274c4eb8d2d13ce348c2f780a1013e34c44dd814d01863372698c1eb0e3634be3168bdf97be241a696c0850102018c02f86270eb617b25decbbd1a2134ae10e83069a53010c10e8c369a4f08743234d2585b6096a691c9d30bde0214040806300be189c2f68d0901ea275c690c539158e15f2575c53915d5347e3fd89029a3b030c068830f1385346e07f857c9a33128c4e74cf387e61914461877b123616644eb8cf30eb61cb44f54d1785b61c22679c9ef13c60fcc6794d158a721542689c75b13d5343e367874499eb110424f4cf38bf62eca674c5d90b992ece35186cf1766191240ec9e307e61a8c67889e30d4633a4687477d87e6278c0618cf3137620744e98cf50b4216a44eb89cf0a7210ac2aa888f0efa2314683c6a30c9133d64f389e307e633cc4dd881d13a633d44eb859f139e2d745934cf593ce278c1f98cf31376207406189d319bb1c5c48287791116344240ec0c319ba27ac2d380e90aba279c4e18717120a1de440e88c10c8a1a84183837b0e7d33763558cdd13a6169c6834cdd8e5a246c3bd888d1186344466e89d699e733d46798d0e9a2314e42a94d0f87e627ac686c6451a172ab44614cf399ea0fcc679875b1a0d34263ad89e69a0b07ac5f44cf399e6018c030805f1a0a1b1c39f855d0bcd341e67b89e69a0b278c4f78cf3025a0214041806300c2017c49f86c70d9e1cfc0f5855d01de005400b80bd04fa132c1bb85d5139617bc3168beb0e95340e5ae8d0199ea0fcc3224cff8996175267ec3bd171d33ce4f186a319e533ee1de8cf983d60fda679ccf313ce0fcc67bcb5d0c8933ce06183f319e6275c2cc8cbb13a633d432488c50efa223c2ac4cf58d46278a679c9e319931a8c664484f925e0fdc3c0c781109d33261bd8cc907e6278c6748cf192461e0c677c8bf0c8933b636f865099d31d6c4f78cd58d9e2fea664c3f313c627ac3558ce71987246c660c77b118619125fdc5fb0e891ab629c8bfb0aa50fce4f1820f0d5a1de43e18847170e279c66489bf043a270c6608311061a030c1bd83a119ae27ac4eb86ab198626ec3b780f501fe) (ReplayFast.packedGroup 6 0x275a6f6caff0ca1311e2208c9097c3005c05f8cfe96731c5c4828919122e22e65d38dec8b13162445c8597139e14c42cd89bb0e2e2f84483469b916a1e7a2c4c8b90e2e241448c88c1170e1a6c69f85890e2e242c47788d10c6a277c4e38bb3167216542208c46967324fc4bf8ad70ef22ecc0418081017e17541f0869d0e7a0dda34dc8b90ef234fc2c489c70e2e241c4848929121623bc46889051232230469c8bb3010237bc4f787590d361b2c5c386350d2e277c59c8c529bdf35843a34d878d3a0de26b0c6d51ac134e66c38d389bd7083456b827c9a730f0c4f74c479a72195a2c4c8b91766311c38b89051216241c48c88ef121223044688849116a24fc4bf85890b2a047c56b8b868b13277c4bf80850882162420a86570ca211bc114859f067626ec1da81eb0c66374638183fa988f1de44e988b9176602140318dd10b3e04644e7859508d2311c2ea86350995311e08c8c47162e0cdc0bd833d1396270c4df82e306fa351a6e8c8b90e2a2ecc2d984650b2a047c58b4b678d6231da45ccbb3127e25fc45c89eb16ce163c08f8717120a246448b8cdf15ae278a5b3c8b913d62d9c4ef8717120a246448b8cdf0c6a278a5b3c9c716ce03d445c8bb30b1a37444f78719120637ac49286cb104e1d641da832305d237b66d989ca9bd711044e3890b11de234469c86589ba3271c36a8717120e24244948c2c96cf2ecc2c748b99766163c45c89ef17661c5c48588ef11a22d9c08f858d08822c5c6e7cbf913bd36d61da874696cf22e44f78717120e24244948db50e8e2d9c6b0c6cf1ac136d61e189c69b2b02044bf81231afb02fc1b948b997661de42ec89d30e2e241c48488b5120624944138849121623bc46889051232222c2c6858f01ea22e408c8113138e35f41918d87876a0edc34d89ca9afb24fc4bf871105c20ba42a989c31396030c1d08313082a081c00d48b9810225fc0428063137622e40918017017e1754265844103d618cc29889cf08ca277c34b86510eb21c0c1da83fa9173110449f897f023e07ac3198531139e11944ef8ad71b0d2196298879f83d618ca3bcc05f00c6179c6e889db014a028404f88b913ce1de44eb85410be22f7c38b8dcf139e240c4dd8925112a15e42be844101ea35f23bccbb31ba224fc031858d0b1e1de44ef8ab508d210e42b480bb162d1de65d98dd113b636d445c89e70f3e27bc2c684410b1e24fc4bf8719121623bc46886510d961b343ac89e30e7a1de408f8ad68f3f17d43cf8d9513bd1e7e2fa8bdf139e193455a89d70a8217d45ef897b012a35ac38b86dd0db6241448389031232242449288a3116a24a444a862d0e9206cc03f879f120221942bc85bb080e115a6f3c44b1ba715e43288da395fe226a6b2c8ed1095356e6e983f4917336d46e889db1766017c49f80630e7a1d6c4f785f51172275c5928de71bd616342208ccd13be356c23484390ad202ec09e8da3067e03b2666cbf91a961d2245ccdb513b61d6c4f785f50e7a37442a088b91bda24a44938923121224644928899114621142de81571aca35444e78ac5014a028404f849d094615844df82db07f61c8c0aa8ccc9bdb276c2fa8d62917315042fa88b31172246445d88a3125a16f45f981571ac937ae6f3858d0e5211044ed85f50e9224a448488cf17f2197c4ef4de985b61a8c6544c8199022e9a6b2c3b5077a35926f3c3b50102017c1de89cb06e605fc05f858e9bcb24ac38688ed91de23b26f1c44b1bc314c423e4ddf8e2e31042a84b718a8217c42258d511b5615e2448c89116e20c026eec3bd0e8d376e36a844b18721d12684c0ff1a360f0c68483229bb32b244444b8793c61a8c5c386449baf0c8c58283209bab1e7c03f4dd385b626fa6e8c9db00be018c2f385eb1ba2166c2d285a713ae273c4f385f117bd37466e889e70b4616644e789d70eb627bc2f885410a6218ac45a88b9121222ec44c892d0af2343c2258d609ba326ec38f8dcf13ae165c6e089ce9b9f241c48488b51b9b17c46ab4dcb916a355a6e4cbeb0c59370638f89070a622f860f58be09b7318cc3c1c8bb11711de64e383b517661c6c48189050f061de44138895118236e44eb858f01ea0c8c17089c31b8215a41898dc78832371610786469b8302044bf80e901c6048a6dcc0a50142027c2a085f11a6215f42bc8bdf137603d42208d7d139d36ce031805f0bd61a6c1da805f00c617b44f58bb312fe018449f87630ef62b5c0bd85d50d621a741bb837b07661cdc6e1891713761de40f5884707ed1dee5d9808500c61dec679c01702f633fa3bdcb1713be278c36686a5014a027c3968915122e246c3c187790ef6232c47488c30ca233cc3838643088214c420c8daf893a273a6d4c4190c85360e351864496332c643424d238ef2360a34dc69b1766020c040806100be1d641b883731a4605fc00a8dc49a4705ec6914b9b97361cda6c1c9170e591a6e39e8bb3010a018c02f85eb0eb2348c00b817b0baa0de434d84ca9a470214041897f127e2c5c56b86f8976702044bf85ef1766348c6c18db313ce36bc4e38da9067e370c3aa8ba91b82049445980e30ef20c3c48b8db89b8b1a6413e4da99b5e271c6c18da900c6018402f89c3076637144e58bf50b8e17aa6e2cda913d60e4c6d789c71b66279c5d985ef174e0b8c48b891b0ef21dec459881f0142))) (q (q (ReplayFast.packedGroup 6 0x38460a98e0f89221642705c19f03da072c2c74e0783ae0f9a701c5310d9a1a943834dff8e322d8432b4def86220c340d280ee9bd70e0c52b4dd985d2370e1db832098bf14ec62f48f791ee1c4a5f2c03d17c936ce014802d0ad136be29d8aee97cf2f9c1804d5b85c60b8451c4d2d8b32159a665c21d120e33725d9c9af01252ce60e985949247332c6968d1a8f3724443cd490796d20bfa460c40f0995222e54685a314c51f163288c0d0c851de63898d2d0af116ae2d589ef0b1227ac21b8b3913cd16ae2c484370e821d722c4c5ab176610dc4f3877913be16242ec89d30a7215bc052809f0e2e377c3e28905120e240c20c842b137616bc48c8909124a273c24e84a51116212444a84410cc6154c2bf8579137e04bc2fd89ef0eb20ed470347c593be16243bc85d913a614e421b89e7014a028404f87171bbe241448184190856246449289cf1182222c44a855301861f1424e814d0882248a468c219071e0b9417f47c5886e279c31a8b868b5716243bc85d913a614e42b7843713ce2ecc4bd809512761f142d7812d0b561c5c6ef89051216240c212891911de249444588d1112a154c3288b450cae15fc2bc82bb160a02a42fe87bd80fe04243d088e30f7916ae2c484370ef217642b789d30a722ecc4f387c50b5611046ef809f014a10645ec849e98c70ed43ac4bd98c9a19d25b7c2e305fd245e2a88b770c8d1f164e987c5122e27ba491c0f50afd245e32685390ade25ec052809f012a020402f897f1276021438b8ddf1216240c20c842b084a23bc4928d3f139e234444a849d168a195c2bf8473045203d458280170826271c2ea817d10db0f5c19d47c58a7217ec38b8ddf120610644928d3f17b110de3e289df086e16243bc886d0bb2274c29c893f00c61d6c4f785fb0daa374c69f8411087922663ad89ee886f21b43ad8436911b10ac23e8b6f0aa110de2c4886d0ef217644e98539127e018c4f785fb0e42245c494892318c624244928419082210dc4468899116215642d4857d0c5a04bc4dd49178f8a277c36a8bfb0b1122e61708af090db27ac3e289df176621b436586d513de36cc3ac89cb076a0e0c45c89171232211c6ad4d8b85b61c3a45cc9eb0f8a277c43686d5117227ba436c5890f8a277c4f5886d0d62362c69f84191a17342c3214d8b93d61ac43e289df1bfe194269fc0a5013e11042258dae9a731ac4321486d93d634fc2c487c513be169c2d189bb139e14c42258db1123624244368d198906010c4df4c63814a027c49489231212249444c88b10af235442208c62955b1ac45564ce592122232556c42b118b1544556888c8f8b18d43e248318e0e209e69188e88f8b16243bc89e3104e20c433889bf139e1a8c3e285d913a614e463048c396ee190a3e2c6a313d61624396891b122e242448c88c30f8a21b445986430c8a1064215821d13a6270c6e18569137614c46a880c3008604d42bb84829063278c413883113d61a942c48729118a36cc4e583830e66245c48c88471ab60edc4e3834117ab26fc56bcc19137523164f586a513de17ec5a98d0e906316243bc80a5013e17644e985390eb627bc36785fb0e8a24a44918909124a226445885791aa2110468c4827903a16223bdc909118516264eb8bb30b12279c3bc8bd50b2a20c42d089bb0ef617644e9808100be24fc4bf808500c6209c5f08deb024603bc20b8d8a904f2ecc3bc89d70ef616244f38bd50b2a03d4418859d139e16844dd85d913a624fc4bf8ad7023e02ec4e38cbb1a72209c593820f118a270c17080d1064637642ac48c599ca1dea413c8bf118a24944778827111e154438883229bd716542d089bb13a6020402f893f12fe02140318be10996048c0778d8b98a632ec1f98647118a23bc447855901a2270c19f8d1d87420c3a5eac9d70b12279c418859d139e25fc0428441082a11bc31a89e30a6232ec351847d17aa190a418c58913ce1dec3ad89d7176616244f387790b1e20c408f877b0b1a17644e98d8b137627bc07a873d03d637ac1da832d1a3a37bc0998e01925237b648487c49bd7020402f893f12fe02140318deb1c020dc40be483193de2ecc4eb858913ce1dec2c684410b1e020c04089c707d20f0c39e88310e52197c6f78d6113be36566f6892a906327bc4e380f51b2a20c41914d95938e0b8417489c313960d0c6ca4831906221444978dee8ef71dec2c489e713ae017c03185990bd91dee3bc858913ce27ac7018bb313ae163c69f8e0b0b1a020402f893f12fe02140318e0f0226380456b877b02f9383e2c78081127e25fc0318123017615a400b858d08721224706c3450e51382e3bc8d3f0b12279c5d989d70b1e380c041808112fe02140318dc31376048c05f8e0b13de2f842ea86970eb236cc1f04e0b8b1e02fc4e3808500c638341da83cd1c16272a706c58f017e03d44f589c70e82020c040808500c60fa40f58e0b13960e0c17483f717920c8a705ccf306f2382634e85d49c0f0b6c1fd4df585c237d455c4e058e22154a701c9d70b12279c5d9805f00c617b42cc8b25023e30cc4f7877913ae2ecc2c6808100be24fc4bf808500c636cc0be8e0195ae105467f4dff9b4a1cb26fec483123637ee484886c9bf3165c55a4deb8106018449f897f1bd537de0c8862c9beb246c41583229be721444184df1921224a43a345898b12) (ReplayFast.packedGroup 6 0x14c402184829357288454c8ce31495269e04686268c4700ac01483108c3f188c047861e9347022c0438626933f0754092499b886a12724cbc4310939264e103830c809f027c027496392c6288a4c7c98b0bd6158a4c5c569034e158a4c3c11f066924fe00a893e93070e24358896312ff2ff4397497d80da05f24b9c575064925ae4f983411445258e10e8b2c927f038c49bc311061e0a841124933898e12fc2e284390ac524962d189198ce21ca2489c2e31223087417f49098b4a1ca408c8e0b166a0544245856892030edc1fa48ff85d20edc119832117920fd247ec23304b6346c02348fb8436191247cc2e11cdd006e4af801a91ef256c47b48f5929e23d2477c97311dd238e4b788e2917725dc45d48ad92d622b2453c957114d228e4a588a29143250c450489d92ce2272443c947110d22164a988849107258c4414093927e024a440c93f110121fe49e887e8073009c01c402f926a00ba421c01d1085013e013804e8097009c025404d804e0132023c097008d011604b80448093025c02440478062011a022c031008901260188048812724dc04940138026024a008c0110125003e00780928037267c00d48f79336006a47ac98f003523be4d9801a91c726bc00d48bb936e006a456c9ab0035229e4cb801a9147262c00d48a19306006a44ec9a70035221e4c3801a910b264c00d48839346006a440c97f003521fe4be801a8113022400d4087810e006a01fc03f003500f601e801a807300e400d402f805e006a421c9330035022e045801a807700ec00d405d90860172003c843000d2036421880c8fdb210c3f647bf90861efa3c6c8430f191ed642187b480ff22b403f4773915a1dca3cac8e30f291dd647187748ee3238c3b8487b91c621ea3c5c8e30f151f6e48087da8edb24043b647e992021fa23ddc9010f751ec648087b08f1324043c4454b9226152a43bc91310ed201648988048fcf244c3f347af92261eba401c91110051fbe48887ee90272424409440b9212102a42ac91911ed1f8648c87e08faf24643eb4201923208020cac919032902e648c80b890a724644514835923220d2408c92510211eae49287aa8f3324943cc4851924a22823eac8510fa9070e42881c28f5321443d447a190a21e8241cc85110711f2e42887ca8fbf22ec3ef47dd91761f723d3c8bb0f4d206645d88a6902f22ec44e44dd91de137215fc8ef057d0a4e47782928e2723fc389481591fa1c4a409c8f90e25204647a8712901f23ec389454b910a152a3f1c8870a95137644084dc8fc321fc26e47df91061372205c85308151f7642a840a85e7206417947db902e0bca15fc815057d1f6640982be8527204414947d7901e0a4a100c7e104011f563f1820083871f7c0e147ab8fba070a0cac7d503291ea63ed81948f4f1f640ca47a38fae065205cc7a901711e863d580b88f331e9c05c407f8f4601fa3cac7a100fd01763cc805c8f271e4c02e47758f2a0172003c775000d1dce3b980068ee31dc4003476d8eda001a62dc6b11a192c160198b04956700d45594c598d9a30ba58fc03f163d042e019810a81af008406b40d980420362110c02304410436019810c821300cc084423f806a08fa11ec0350479090601a824088ab00dc22a4459806e116222bc03708ad10be012842e808f007c0234045803e0112024c01f0091035601080d4983b00fc60e4537805a316a29ac02d18b114ce052853488e700fc239446d807e11b2238c03f08e111be01f846e887700b421d404f8072013a16fc0a50a6d0b76052853281db00a407640ef805203ba078c02901e1028e05182dc83df028c16f40a1814207ba025c039009507c605081f0809b00e40264b23850a2c8a091c03b0245049601d8124825300ec09441278076049a124c03d049104ae01d812a81e700a407941ed814207b2126c03d0499092e01e824a887b00b421e4439805a10e221fc02d087d08960158224844f00ac11348c189c223021d7c02d075d329e193832304521c44653866e9cdf0bac11086449cdb06a42f68e6b80de0eca734c4c50b99399e6cf87469ccb35343a34e63898a147a46ec8ef11b91a5634a85d2903f242440f48d9923223625cdcb9b0e3539860e883729cbf09cc1b8479b8f3601fa72ec29904f90e661cc87309cb70af415d8320879f0f3c30087489cb303341cc83008f2f017445687969caf313c4754e219c421c1a72acd0f10e2337a41fc83f00fd32ce659800690bb22b442e4e259c4a18c242dc90110b5394e15782ad0641394613b83709c9f1c4468d485992262162726c6a314e9392e29084410945392610483709c8f09f41b84e459b3e1c22721c0ff13f539065a18d1a9c7f0a541b84e3d8d961d6271dc2390ca538e62fa8e378dbe1d1271ac27906e138ce20c86469c631a9453a4e2f8bde1632716c6130eb138a62208e2896c32d8438b4e2b883238a6290849c9b3b1c1c465cd9d1195389e2a08a709c4b14842514e238e1238863978e1f973223a2362c07f0f361e12361c6c300de1b12430c91110c1233e48488cf0ca53876122833a978f01b403586c687cb074c0eb8b2487c70f9404683e2912b2f1c44a4df7923622d46fb87309c37368455d4d959b2a1d1a6f8cdf1119d3866164827c9c2f178c2f080709c2b17e431884f90af1384e036806f0755382e1a081191c16)) (q (ReplayFast.packedGroup 6 0x7ec7ef4909937e0d044848a150a8221527f5c54d0b6a3b327f2c34108fd3c7e29c8578870b0b8c7f283bd06fa0b6c1fa8849108e211440f883516c60c045b7838506c21d243a38bbb031608440dd85f50dba1b3c4d089d91e3e2aba7f2cfe51fd53fbe43184549fdb04642d08152923316a448c4d89823216846c44feb8b6a0b8c73a8601077a0df416d874707ea1b743678849108e207c41a838506022dbc1b0835f0156062c10888089fd31ce42e64ab58b3a2ad2618c5410afa18c407a8c309fcf21444584fe5925e1e047f1c3bd1fc30df47674fdf81ae1eb47798ad89fbb143416e4fdb9a1a174a7e1cfc30b993f660698d109faf11a44714fd58a5e18aa7e9c3bd1fa30df467c4fcf8a3218927e6c52d0d4e1c1a7e5c37b19d53f260ae85bc8b07115c2c14fc7808612027e2cfbf0ba53f0e0e885d29f83090c1994fbf833202f40764fbd906a211a782c04309063c142424eb5806e00c475a89948f3b0b8c180836106be032c0dd879c9f771e041fd4c9785c60e1c64b4f5385c63d4a7dcc09d0132025c31981391bda22d27dbc6bd11f53b2e1748eca9f6b136456e4fb3870633e27d8c9c3001e004c00888a29f5f04bc3164fa38bea3e8a438c8710e9125e6259887d00ba25e400345278a4e111c2414fad837a06cc09b4fab838217e45574b07960e0c027d4c011110d3e9e00888e29f4b20d41b04f2385c60e247914bd197a22532791c3991236245440f88331e453e7e7cf8fa38e92249c7d0cb991b6d3e7e4cc89d10b6a0b8c2fd8db71f3629bc5cc89fb0b423d727cec39917fa39627cdc5ff0c020b8c1c48db71236245440f883316c60c041b0835f0e8e03143ce4eb79d6e035a7ccc91f1f2f1e0c3164f95815215142be4f938a4e18c27c8c5990b4e27f27c7c021003e000409a4f8d947a27ec7bf8a6e9f1704640a84f898a8a02c42be4f878fa6059a7c2c2e31f07204c48d4f8181a60c127bfc5a11de93df61718f2b0602032c0b34f7b8a7e032c2a94f7995fe203a7bbc5070af130e63058c39182d2f6e2ff8bda9eeb1b545174f738d9e28c27b8c0cf02713dbe0f589f29edb110423e4f6b843610863cd8aaf08423d8c6354421819e031c643842119653da643b8aae9ecf17ec7994f6598f23d8e29e853f19653d86058810c9ebf1e6c6ea876d0842321a7aec829124e0c8c3a48f5b81ea2e327acc7f904ad3d5e06980cb190e1e4c56c8f558f1208b402382589ea70df479a4f518a722a1a7a7c3b714953d364488d1099df20446774f4b82ce0d827a4c59f08ca16427a3c097013609727a2c2b10576095a79fc71b120a2db479f4f4386f6055c1b04f418f36321c21685589e7f1e6c6ea8c8708421db479ec53f019631aa210c53d08421542754c3231cb63aa40854bdb97b618aa79dc42b0c953ce63678a809013059c40482689e6f16742524f3581a233e45ee830089530ef425487489e6714e42be4f3186fa3cbe0f183f69e4f03fc4f844a99252207c7958927106a0b8c1de837d1e4e0d841af8b6f060202ac0fb81670fa21f4c3b68775084a12a4359852f0fc13cb629c88129e570b8c1c38f2981a60c02793c92f0f02249c41a8929103e0b8c1de837d06c20d7c18083f50156059c1558e969e4b004c007803c9e470c040c583609e431a1426a868c9e3f1f3c402826906ca02ac0b34f1d8086121278dc6b30a5e1c1a78cc7af01ad3c5e10e8b0716dd3c5610e864a9d9b24bc3c08927106a24a440f82e3077a0df4766479d856e1e723d8c0ab0f613c4e28a88c0870b0b8c1c24f1186063c3e2a786469e1b1f2c46a4b7581a22dd463c4f0b8a7a14fc56c4f098bde03d45924f078a921db2782c40108b13c0e29886cf0e0d3c064ee89a515b93bfe10e8ef89dfb32c44808a090682292a77dc4770c553be65e98bd70c8e35bc1814ef78b363bd608c858e9de7151c42a4ef1846208b45584eef86fa0c02776c5210c553bae3cd88569dd314ac3154ee782320cd21c2c3851dcb086417f424184ba096c0fa82409dc7218442b4ee185b61c3276fc53114cd3b7629c8ea49db730842a84ed98f0618aa76bcdab1aa13b565a187449da72fcc67c8ed18f0224ba767c2db07e93b36180836119f20fdc0c480ab035e1ec60b380d70f621f42765c3cd06453b2636f88551d8f249c3a24ec58f5a035a761ca6d1d830b6c6544ebf81ae1dc43d94ebd85d23a92149c21b06fe0b5c13082929d77058c5694eb999661ee40844eb78f621e4a75ac53109053ace04e80990c61276e4ed8013001e004444148ff85b623fa758c2e310a93abe42888d718ba1a12756c57d036e21540b282e50eda1f42755c1b1016206240b242938d5e0a4a754c7bb1ba93a9e4d98ea590aa249a751c03709fe115c750c00710cd3a7e21685509d3b1db443c4e9b945a17c45154e9994e217c45374e978f9e2aba74acaaf10ee12ca749c5410af9244e1be89129d233a442fa85fb14f93a4654385f115213a3e174832084df09bc34f4e8d8c3618740094e8b8a1e14642514e899cfa10542c84e87876e0e0c1fa4e858a5e14a456e4e8394ae3a061db83609cff03fc2c04e7d807e00ec2c84e7b83aa04a2299c50f0a6539e66c589f09cef146423949b7936e39d61de87489ce7190c738c6ab153d39be36686829a1b07440be4b2d8d56190a4dbcc3f147126ce1e68748935f) (ReplayFast.packedGroup 6 0x18b2867c42b219b087448b50cb8eb623ba864c75b12ed431e35885310e5a247c3c1879ea18b07ac861c3930c66363439b50c1923e1e0c6ab50bf9dfa354285ec65701fa3bc285dcf7b043e085c06990b9885a109456950b785b6221a85ac14b0e4a0532859c1ed038a429c2e750b183b618b2857c5150ba542b60e783e0a15716646d950a99f720fda853c1cb03d942962fd89b6a1471af41ca8736a143087c322509f86864276074830ea1370dec18950998afe368c32b4baf975e120a84bc23301fe112c0218ca51136227c5d287cb1be6096c09b83ef064d14362868472a12b11442298ab0a1270e9c1d48070a1230edc191908f9be61c4a846c40d08e5422e4668652a1130dcc14b8378a10f0b84842c3931995420e1c188fea103395c38342b3856607ec133507f86e60ddc1638e5ca0fb0874660503fa07e190a83dc6cf0c8641e668b907797a623a280ed01d204541d61cb81e507f941ce191904d07821e6a838c74b1b3e345a837c33f16620ccc05d83d5024941b61eb8370a0d7134c2175069a03a190a833c2e510252b4610b8ad0a0cb0f7c092506385ca215282dc6b10daa418c3a3905b0ca223346a48b9911d61cbc1f58708a0b71ac4413905aa0bf0cfc199505d806e417a82dc6d520c61d14282905d006e1d1c82d81c10d6240643bb88671a16141420085fb08a9418e3588b52a0c316642c6505da0ba1ac4413505f8f22414282ec6d50d621c1c23b8d0aa0b71b5435882b9055e2fdc4658708a0b30e245b9c30116e6154a82bc61b0de21d6282ac1cd0245414e31b863911594146282904f83822aba826c32305720c92221c543088615fa062c0c505ce0c02825c393103e1dec18382ff019a031417286450c8e1aec35e841f15a5412621a8bfca08f0044009803aa08b150c6595043805200b42b650418b22146460e503f8832158a791c4191e4540f629d85bca07702ec0765039a06a0d7a81bc0d1160d40d60fb828704d140ce3e5889ea063245442885baa05f20e4490502d82c6057406b502b96fa2052814c2d507e9409e29c8a12a04b12242068438a04708746c150218e8a343c36a8a92a03f32e46038d0ea03b2bcc407501b91da1c1a80cc09d01361c3280bc21d1e8d405601b80330afd404e3cd90118f0a011a78ac42d0d663c52807c3bd1fc23b443a4500b97322e9a797cf2f155d400635b872c825f2fbc6728f33025e344277ecd8d0e59379677e8a3714161d841de82db201617bc2fd8a2b201e289c29890011bca1d1a800d001146d403e2ce858d0882119451786d51b2940364948d4917f1402e1de8749125623b450582db201614c4800870ca0170ef43a4892f0f02282c16d83fb03c60fd41bf8381201227cc49588ed125230244e089891292289c800870d0a5e3a143c88787008e096c117823112d62464517500983d60fea803c2331d1d401635a8708a00708b432950018d9e1b545188635145d3ffe20784e108713fe67df856a9dfb3bf47f6c72b0ebd3bf615b8a2113da26d44ba8aa50ec20df416d8ff9043a244c4108bd711da2e94423825d04ae240465883fd1dfa0fd402082b9149628240ed81e90c523fb43878a870d661ad43c88faa9ffb112c23e4ff994420b6c1be821d1226208440d8bd715e62e943fd884704ba095c4808cb107fa3bf41fa80410452292c50481db076a3fb419c8a8701ea3fe27fdc7890f253fe6799857d14f615042d38647152210647fbc5d90ac53fd61dc83bb15613fae0f580d69f731e0445e4fa385c620427cfc62b1f3b06d43194f9b8a5e136c3834f8d8a7615427c2c0c3160d3e062218fde9efb07a43164f23818615aa5fec5970ac51ec62cd8566870b17642b342b785c60e141c48bfd137a26143d88a131b6e246c48a881f10662d8c1de8fa306c20d7c3a48bbb0e8e06ec15b8aaf0f9e3df2766c4e10ba5353e2988a1097fb0e141c4876105c61ec41de8fa317fa3b346db891b122a2484415883316c61e041b0874917e62eec3a381bb0bde3e046a7809b12023fd2766cbfd1f4629c47668f230e922fcc7cf85ef1f192ff61c482e317fa3e8c7cd8fea9f0300cc01a8981133a0ca47bf898c9a9f0b8c48a883306be0adc1b0891b103e353c3ca8aaf0fa63e1429f8f6302ce08447c04bfd98ca2ff46db4f9b9f720b8c7ce8fa313323e6a7fac9b9138a3dfc4ea4ff197fa0c027dcc9d101a23ee23d8c38507120b8c2a68ff10bea18041de8ff51e4636dc48d8915103e20cc18087b106c13fd66db89211fe71e047d94ff18a9a0ef47d18feb9d9a1d227efc5430af1353e0108023060930c66db8d8d0c55242604e8e848f3b1fec43444a98d761af43c843858ec20b8c1c289bd130a0ef41be8909142612a42f785f50bfe17ec50a8f5313e216847bf858f141a03d47ae832317ae20d46f98f2b0f3a24bc3a344a9877a0b8c3a489290952285c29d8812895326144a289bd0b6a0b8c1be83bd0e92249c41a835f125e1e04494881f16de3cc414384a892131d841c28a1f069a24242f785f50bf6285c50a85d90b322c942e78567039a02fc7df80e702f924262a683850ec20ef44c2894505c61d244948927125a24bc40f8bef0f061e047e989f10b4e3fac50b8d4f141a0d04484804f142214c46188a151dee3b9c08c859107ca3f3a6a7c2e306fa0ef441a836102c605741af8d4f0602)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c4bb4e85965602344a7806700160de41b9827d06f643b41e18e8512ed43b64558943129e0b84006800b001243242d088e30e36243c3c089031592342419181db22cd3a1645589431656045c884895b129e0b84006800b001243242d088e30e3624145eb8f29121e1e044818ac912162bfc476859f12ae06b430e875903b21b2c37581db113a14c468483fd1c7644ac74250c99156250c595811700ca00a4013814d214e163a787c06700ca0034005800906e60ecc3ad90fe9a13253c006800b00120fdc649837b1a112eee2cd8568965722ac4a1800d00160024595910a879f253c1e188ab079d2cae4a790c912ee0f0c45583cf129e43244bb83c300ca07b4455894305c200a4013814d01ea0c8c414882b12521d243a385ef17a625dc4a782e1001a002c004858d110e110442a86cf115a18d444e821d1e1e2caa1e7c56f12860b8449e8935001a002c00485a111c61c6c79e890316c62b241e7874717763aa2864c8ab128643b4004800d0016253c17090c90b42166c471895b0e36446489b50c99156250c03281ed005a00a4013814d0ad203d4864895aa2d30dcc8b2c75b0765432687691192191455613b8378a1930024006800b129e0b84409891b15721c4c42a88ef1be6241419190c921fd43b68b2806503da43b41bd915522e245a28b9cffb008945c638a88ab1286253c17082f50052009c38d890315920c8c07a916f868e052a876d16500ca07b4455894305ea0034005800922da0ed4864875911c61b2c8b7834721d93a1638c890d0f06242c57f893d126a00741f782d91d0a3cfc31885050ca145be38c859f12ae14c488e516d929e0b848b69167064545b6415884922d744841fa51698eb625ba8b3c8ab12860bd4014802701ea05340a585a1068d459603281ed1156250c17a8067001a002c00488ef076645548b285a1190a238a8b2c8ab128600a4013814d01ea0e4c4a782e1001a002c0048887064620ac4248ecea2231bc48885155929e019c006800b00120ed41db888506e245543ac4c7d98fa211a8b1c7f3047d458616783e8a2bf09dc1ec8378a2bb09f41bb515b85c20f0408383229e530e447944c7b926a007418f81f518f5456630584470af1455e0ed814c99270edc64951558592024c376827ca16f1b3c3a34fb5929e15bc170800d0016002407a812b039a0c8c0e983b71a130dcc44241c7838e04aa63dc44319652e36212876c915700340058009171a238c0f5871b121e1e0445590b707f522ae004800b001a34244778b8d11c61c6c486878303d634c431988ab11ee451444185f1003636cc2cb853112ad22ae4a783bf127a24d41e0800d001600245c688e31a6207ac38d890d0f0618cc27d879511560f0c4828b6d18f631e429d860e9cb317c468d4d09801a002c0048b8d11c6253c38d890f0f0224343c1890517ae2e640f582e10726396417f8cf919460efc1e081eb127a24d400e8d310e6e18cc27d8fb4971b253c170800d001600245c688ef1e6a342447b4f35872603448a84d09929e34241e083bf0012002c0068b8d11de0e4c0f58db32156168c4af89571e6a22d488651538bf23e4a79ac0ff05c224f449a801d103e20ac5f780c505fe0c9422181f519663eac55784471cfd3426004800b001a2e34477839303d6253c1708f3507ee23dc42490ab10562bc44af4b8d801200340058d0900362e342ce8957219242ac4ad80d103d600340058009110e0b6c62b83fb179a21325c6c94f001200340058d09003642ac4ad90c905c23cd41c8838f0eb625dc06881eb22a603d407d80f722aa2e343165155929e0b8449e8935003a22d445888bd19ca207c4158b630f020c0c1908bbb07f607d416a8f5ea19343244a75153801200340058d09003642ac4ad80d103d6253c17081330f822b2419190c987864322684c94f05c20034005800918f623dc8a288830a8217c468490c898f7253c07f81eb01a204cc3e18b6d18f541761c7905c912303444488c7aa2a30c0440f914f92362ae28a6c6b10e6d35160688d44a297215c3c2804701a210ba8a4c0ab02c9451e38d8d1f0afd45160168029220920ee3ba883aa287100c25851419be60c9282cc53b20b144fe083857ca27b2b24192513b8b2a165c237505981a2416289cc719226f20444815119801a002c004853b0a72446289ac233175b2eb438c51338d9a2e42898c3b5225f17bc3ac4f3187763cc2896c3fb03220fd2895c2d51cb61c32894c4d71a29449e89283f7031e3442892c1931a21448e2cf858ea2430b6c4a3511f9a2e221a88ec90d0f06242c476870d07de18ca88dc1e30c59446600d86131105445e16a8e5b0e1144561c1872ea22717c46a851118de6024a887c389173544362988632a21723dc884c59b1b65441e10f838f05fd44162ec856aa2070f0c190510183ce18ca87fc71b11c543f62328966a1f7087467b50f981ea076c0a550f783d643d61fb8c4f989e2122879cf0b21e31f9411050ef96922132876c0650052009c875c15502a2045c0f64d45843a351418150e9843a2c9a873c2db04ad421635890849f1700a40138f8aa1cb0e4c18050e391da32a24bfc97f0601438648d872ea1bf0b6c48050dd843a0b6c660884907e9436e0aa8151038e07b286cd0d31145435e5f58d50a1ab00b401380691fbb12847ee84a4a1a707ac63d90d19842) (ReplayFast.packedGroup 6 0x2214221cc7b088623ba684c1c5129600a4015831298f700a40158c4587420c4a221c009001a002c0e2894b005200ac22181c5129600a4015909b0e612cbe2128550879f07144a5894f00520034005800900560f3c1db888506260dec1d088ef0e6207144a58009001a002c014802b08870c4c1bd8311123624845e287810e3625bc1a18887183222821e7c1c5129600a4006800b001200ac1e7882b1be62124487871b08850f3e006800b00120f3c4248bc521fe0f3c4a78321064603d40e2894b00520034005800900560c441a18887114208cc07f896700362cbc4ab8b97909a22ae3c188648cb72e5c423444392de0c44189834306f633e445043cf929e0c8c07a81c5129600a4013800d00160024015831306f60fdc0ed814d03d622821a3c53b0aa507164a7834712ee0f0c0e283cf20ba24bc3c090c8879f0f3c4af834712ee410c4a741c5879e257c1a389770bf6253c1e188ab12860b8449e89350052009c00e844318f61c6c4b785a70b52256c4ab8539038a20a4417882b16da2f5c40b8783109224a48938f3322b23ba4655874d01ea041c3c8814b155e076c62241c5929e0b84455894308860d1c4bb865b078601940148027064603d40a581db03da071482e892f0f02342282ec94f079e257c1a38bbf12ed31ee4a7834712ee0f3c63d895ea08720ac4948bbe98f7240c3c5cb63177d196e3c581c91156250c013802903a6196a3c5c3cf1156250c0328029004e00240f6812b0cb705340a584438e4a253c1a38977078643b21a3c3cf1156250c17a8029004e003400580090f1622141a384430cb60f6c63d4fb585b63c3e298870c8cb70bd4004800d00161e2c4428347088622ac4a18029004e42d47da865b1be6243c004800d00161e2c44282f5039a3c3a7dac2f500120034005878b110a0d1c22183cf1156250c014802718f704ac85a465b85ea0024006800b0f1622141a384431156250c0148027216a0d1c1e7895f05ea019c03291651f69110e033806503da07240e29168868f0024006800b0f1622141e7895f1156250c17a806700ca00a401388e30e36240c486890f15921e0c3c0834721920ed422188f70cb605340ed81ed038a18b489583728cb70d1c004800d0016110c47b904311c60f3c4af871b12062b2417a806700ca3ed439e83b288870024006800b0f16238c4a783cf12be1c6c4818ac9121e1e041a390c908861fec4828bd716da0b8449e8935003a14e4794865b064a3ccc2bf91191f5634440658d1518f6109c82e82fe8cb70f3c4af8009001a002c3c5888511c6253c38d89031592243c3c08347219224343c188ab128600a401380f5063e053432d90b0a193253c455894305c201940148027064603d4864814c8887253c455894305c200a401383bf1ca641341fd80f522ad0d1e4a783cf12be0034005800911c61c6c486878312061fec56488ab12860b8417a844312b6251c1a3916722da0efc1178320a2db253c17083cf12be1c6c4828bd71dca3ca44818ac922b624343c18b6d00120034005878b110a24f449a801d155e3cfc3c8822b22520c84192865b0c55459e29c8029004e17e470a90f91e653b961c78ee4a2c70f641b84cb5889a32d411f4cab871e32ac17f465b876a1c6c4858aff00ce003400580090bde17c42bb88830cb6259c3ac91110de61bac0bc827d06f1196e71e865aa233253c17083cf12be1c6c4828bd71e5214e44818ac922b6243c3fd8b6d127a24d400e83251e6615fc2f88fab0bf21f3c6ea8169167e149c68a84011566115a293c0cb0f41110e4a783cf12be0034005800911c61c6c4818ac922b61fec455894305c224f449a85a512ae43b41df84430a4e000c2a28105064a15f42bf85f90896458c6ea45278e3624343c1890b10de24145eb893d126a44643c38527155d44662a687af221a07a41f680d70601110e4a78009001a002c87683bf079e257c471871b12062b248ad890d0f061fec455894305ea24f449a8029004e0d1c2218fab155e111c8a990f90b01110e17a834700120034005878b110a43b41da854d079e257c471871b121a1e0c455894300ce019401480270f5e110c07a9119029607b40e283731efa44ae1d985f1228a220a221c009001a002c4a783cf12be238c38d89030ff62b241708935003a0c94221822b196615142be85f1110645143b15119929e0f3c4af871b120a2f5c004800d00161e2c44288ab12860b840328029004e03d4082814b01ae07b40e2830122170dec1b950ed929e0034005800911c61c6c487878112062b24455894305c20bd40328029004e0c8c07a8347029643260ed81ed039207146844b2b872207a487a478b929e0f3c4af88ab12860b8449e8935001a002c00483b706fa2cac47b90c90b4e169447189570e3643d4482890b1206243c0f481e317ae21bc564878116de0c04747832307ea02a41278e5301ae1eb43d9879b0f16149e0228526a1930024006800b165636cc47b4b2b879e257c595871b12de253c170800d0016002486585391d0b3e0c6db4b2b929e0df44828bd716de0edc4818ac91d1e243c3c083f5049e251a1e7c8ab1286253c006800b001243242d088e30e36243c3c083cf12a60edc1be8c9303b645b21e7cb2b079e0714455894321921684595811705ea00a4013916e879f22ac4a18b2b2212256c8648e8507b6)) (q (ReplayFast.packedGroup 6 0xcfc47187a912b614ec6ef47a980ce01940168029005636b212cc953079e01a40e2800d0016002432090b512960cfc3d488e305de08b438b8905121621545d2853b04b223dc78688a6a16b0034005800912260b8c78b881b102225bc29d90ab11ed1ea64a981c500d2019c032802d00520034005800900560cfc19e88e311421c5c481890f0f5223dc6d6c56b06261cf41d843cf80d20714006800b00122b9c4a5833f11c61c5c4828bd30c8a23ec3218213079e0034005800900d2071419f88e30e2e243c481833d114200b4014802b173623bc18987a911ee1cf42b547a9927a24d400e853b085a109440882f10eda1e4c0ae81e5019e1ea2573c37d05c6332a304c009001a002c44181c51b5a0ed41eb918712ee13d4304800b001200344518069038a42d41a090ab1142256c0688ae7124e2e3a573c53b15cd42d60058009001a238c38b890316c62e3a304c069038a24f449a800d00160074004833f18f6238c4778717120a240c5cc8b630e921d1c30486e70f36365c35e86bb190e0e5c3984dad80120194326916d02fe0034005888300d207146d688a3216a208c5eb8b7d120a1c7c4b78341215622844ad910b81a20d1a6d6c009001a002c03481c5067e31ec47188ef0e2e24145cc8daca16b00340058009110e01a40e282f5043a42d41a090ab1142256c068910b060d45e649e801d09b645d62128141190d42d6326800b216a092c1628378a2db0714005808d0242432287ec12106753c362cb8db2983f2fbc7b346238a8245ea23cc6df0e8d09666ff847904b1107e20f8646828324d400e82e705ca2b62034c029005601a44ab918522e901a6006800b001205044718f0d110e1c7c48588ed121e1e0448187fb22f2256c0e2862312ee43f44af853900d211042bf8c1f01ea259c19a846322d901a6006800b00120b6c016802700d2127c290870f1dc21a8435186cb115a0b740e2806700160244287850b0eb21a7c1eb827aa1fb0034005800905b600b4013806921fa127c25085210b3e3b8416e88a10d9640242878c62a1fb0714006800b00121104230846522da227419982291bfd188e006800b001205044718f0d110e1c7c48588ed15fe462c220862317f243f400d518b85b600b4013800d0016002424f85210e1e3b8435186d5115a18d44b34623a2f2256c29c800d001600240a088e30e3e242c57f89030ff607142208bf90afe259c07a8463066a461c31151898a42127a311c95300160024006862311460df40a088e31e2e251a8b6d16d0389461e0e283d507a6024a8c2c00d001600240a088e322f2256c38f890517a643a44a34c1f838a15fc6ff80f5183d45ee302857ca1b30714006800b001203d408c916911413c36014802b1e1a45d27abc425085a087449e8935003a03448a58f57051609727c5c21d127a24d400e83031dca03447ab4f0d801a002c004814111c61c7c4828bd3110e19d4574d0230c6a22b20a0c00b0012003431188a322f2256c0a0897715d2250c7c5917b0b52257c4ab842b0eb623bc1c98d1519ca246c8a64ae9828225dc0058009001a188c45181c522f2256c06881eb15d20cd407a81330f862db48bf90ca95d307141da83d71ea6254a0a0d17912b600a40138f0d12be14e486c894322f616a40a08957029610ac07a8ae91ecd4366786895f0bf645e44ad800d0016002431190d8a2430b544844f0d801a002c0048623114607148bc895b1f16228406881eb1e1a22d445e8ded0f0204cc07a8335076a44841fd4f0d801a00240058f8b114207ac8bc895b0c46228c068802d004e003400580090c5a18cc2f785210a62229c2ce84a5093a163c338844101ea22740998f0d17f145fe79a871118f145e6006800b001245fc8c2897722f22284855895f03d617ec3af9145110618b42a081c5116a22c45f78b630afa460407a83b5066946160068009001645fc8bc88a10c46228c86583931b66168c4ab914d03d6247c3c1910ca3070f141e38adca30318143a4517f801a002400588e322fe22848c0800b0012003431188a3038a0cd41da918311de0e4c87b5183876a0714006800b00124514441871f1a62243c2fa878112ee3f441eb8884a3030024006800b0c4645fc8c0801b114207ac38b890d0f0636cc2cb910d12ad460607a800b00120034451806700ca15bc38d8125120a240c0e981cd17321fec8be8883228a23bc1d983731b6e254a8bfc00b0012003431188a30052009c8bd859b12be1c6c48187fb0282052c07a917d1106451464288eea2fb15042f8857c82830714032814103da072419a517b80ca00a401390daa2f3019401480270b4e436a7c5c1c50b423e2a888c00b2222459a8bbc5390afd45d6188894aa2e31bb430b8758a2df04541a5516d87ba0f7c049516b8596092a8b4c1eb01a204ca8b3c2cd0495456616d83f50e5e455e5cc8846a2571c7c48588ed1a2d446638f890b11da3b02876c22906754326125833aa16b0714199833b216304641a54d098572342282ec1fd03ea0bfa567cacf0479342615683f4929f0bb429f88548887252c1e7c0290056426a0e2c00d001600241e788e3038a1c6c48787811a120dec8b541c580120034005894f076e22140e284431295410e38283fc879f0f3c0e2894b005200ac3928310994f20ac5f78ca6879f0024005800d038a252c4a783cf05d2) (ReplayFast.packedGroup 6 0x251c47186a112be23d44ab895292bf002401e803b06760cdc44383b5067a256e16d90091141255e004894711c6220456086a10e32243c3c0890d179a24145b68bd30752061c017887f108618d444e86450dae083c18980c301ca03ac45088f703d6328c36c813301f63d024a9c719121623b488f49478eb6251a4a5c2250625251e004803b007a2cc447a888115820ea435f86c10d4222ec1e18947044a0c324a3c009075200fc01c808b06862284443822505b60c4c075843d0e4a0b7424e9009114e438c42549438c1a0f1c3a6493d8bf618aa49ac42d084a2b4241fcb4508a212d43ee460985ae071425486088d7b15fc282857c838b191447d81c48c133bc4557825705161e42254c2311e8a194a1e7c0fd0afa06d409942d7843607161098ad280d314e42aa821d00521094181830705ce4494322876d05221e4a015c009007a00ec17082e311ea21b44424029842e0b94181402781fe04ca00ecc410aa9003629c800b81a212a2004c009001a002c0e28069003a250c19e88a3110e0d04471871f120a2f4c0138ae912cd00760f58069038a00744a5802918f6254c1e7800d0016002419f88e3110e1c7c4878781115100a600e894b005200ac84d800d00160024477800d0016002403481c5003a252c19f8c8311c50076004800d00160074013896705ae30245e290ff0012003400588f7110e34a445385a30ce24352221c1cd02490b5e45a8009001a002c00e88f705ae23bc8a28883088642ac6e6895e888704b417a834b00d10b5e35882d70733246c55b42d78d620034005800920fa221a00ec0d1001a002c004801d071e05045eb8847110e0b5c658401d81a224f400e8947043a110c447889315e62094181830707220e6432344a988562de4874444381a2251c10e8e0506062084579802712ce0034005800915d10e66216917482830e3c10f83068127112c033c5410be215e2032c46f0b2900b611480f50675009e032895f001a002c0048887005a009c1cc854d0a72110c25488e30e2e24144858903121a2f4c43787fb0f06024c45085af03d6019c45381410af238a43184141801a0024005888700ca257c1cc84a911c61c5c485886f088624145e980931142019c453854d0b5e193401680270be205042208675094112a6032895f001a002400581c500d20d044508399067e228c06881eb110e18243e1813301f203f429c88cd112e2d1410e893d126a007486989170aee10947788656873301944af800d001600244438069038a23dc1cc833f0682228c4508db3043a07ac2d18957089612a44779145110615042f88dbb0af112a6006800900160714034834111420cfc451893d126a0074825914e87330024006800b11ee01944af888700d2071449e801d11c61c5c4828903121a243c5e98b9917ae1fec3c187810952220c8a288ef107e04b419e88a3043a33741c986bb0d7a0c1c17f839905ce3ada41fc00d00160024471888700d2071418b893d126a00a401588a1069607ac31983131a622e9c27d837b0bf617f465883f705a6135641f83d089530034005800911c615042f88c6d114e36cc2d28d311141110e03481c5001a002c00487f9174a242c38f896f067e0d0445188a101a2182212cc0fd04b1070e0b083bb038509663038f32812700340058009110e01a40e28341067a238c451871721f608744828647164e2f5c049425185ae086c12b414180ca257c29c800d00160024443871712162bfc48187fb168a24145e9890d127a24d400e857f1bfe194407e80f904623bc455784250fba21dc32184d50cfa12d2033c44b08563f1a032c06712ee1b5403240938c12136c2128f5702823e2a032c06712ee01a40e2800d0016002404985ef00ca0cfc6b588e280cb110c12c80930c22461c03290a7001a002c004888700d2071401480271146351c10e8341023244240a688e312b6167c38b8957120a2f4c593409380ce25dc0e2806901260ed4196859508823652049c06712ee110c0e2800d00160024443864d00d224f449a801d01260244125833b01ea04644508d4703d60cfc63d88e311de1c5c4858903121a243c57f8b63179a1e0432986510e8e1d1409b823120a209446cb90750951024e326916d00ce25dc22181c5001a002c004888700d224f449a801d01260aa46d688a11a8e07ac19f8c7b11c623bc38b890b120624344878aff16c62f343c086530ca21d1c3a2822920a20cec6cb80f50d7a1aec09b879104a241d26d6c1c5001a046477a85950b3e11ba6a3c00b0012003445181c5110e22841a590ab12b6034430487c3119a43643d4d0ed0ca5182610e8bd317ae3374323830706060a441c8917880cf096422181c5001a002c00488870c9a019c1eb861322da1d6436591110676046445087a90c120dec83682c9012645c413e47a9801a002c004884910962f14476871f1a2e25bc35890ca888709640e2800d00160024443806912a60f3c221894b067e0cf447188a10e2e243c3c08609801a002c0048c19110d110e4a9891317ae241438f896f001a002400582e3079e42ac4ad8d47114e16740e2806906822284423882115fe110c67d897688870714309858d0b1e11041968e3d0ca10966304895304b20f3e1be844284b300340058009110e220c3048953079e42d44a586b5001a002c00488871106182412c8069038a))) (q (q (ReplayFast.packedGroup 6 0x17c4f3877d08321c5c4828bd30c861a8439f837b121e1e04031919d0b4a2f523bec8c513d61624052809f010a15ac2b1877d0c6a18ec6898b17093e2ff42394b17918a27ac2c4856b0ac61df431e863b110203744dd805f13ce021438b890d0f0602ec4e785b1162e17bc6824d13918a27ac2c4856b0ac61df431a805f0ce92d865b08c589a032d843284cd78bde3542664c17b06ed32ee6df8fb097132e241a34c998d561912621c59f0226019258bc63b0c6a44ea4e1c56b01ba16c2462c05f18fe279a44cc6b11a15213e3c08c18903b1a9446245ab9db223c221bced91259018629c8de680bf16ac21b806300be270c40e8061162e467442789d30ad61df4071863d0c762202427c81d00c2213c4f586b113be2c5c44c89ce962f16ac052809f00c6168c6e78b171a66105424f4b178e4216aa427c81d13ae01844ef85ab014a027c03187210eb627bc6b085fb1ac624a46a48bf9185e11044e785a31b9e127a030c81d13ae017c4e185ab00c218d431c89e30efa33244a5481d80be270c2d580610b3a16644e789d3103a277c31a863913c61df468086a312962bcc8d2837b123a35846738d1313dd20762d5859d139e16644e9805f1386207445f8b63113210dc35086b113d61cfc3ad83a113de272c6b08ddc903b16ac2cc89d30b3a273c65d805f138610dc321864716ce1a8410789eb0e7e1c943ad83a1062227bc4e580c3137e35846ee8e0119ad017e2d5805f1a0218d440e8cbb236920764eb89df00be18ec40e89cf08962c5c4f586b1109d2c5e3ad89ef1ac22fe42fd8d68909f33744df481d8b56168c621405f8b5610dc031805f109e2c5c4e7859d13ae207431a863b18871c846994b1780c610dc2d5805f109e274c4638b7d08562c5c4dd85a11a2a275a58bc063086e16ac02f884f13a610ac4638b490a623c744df484f8b4646742b5405f918e2d245be82f50b56017c3be863513be213c4e78b170b32169c4eb89bb089614c468c4b1780be0bd442789cf0186274c079842b0b4232642aa484f8b52168c07945ab886e020c0408085109e274c2b380c3235a18d458b89e301c63ec42d589bf2046087462151ad886e213c4e985630822159c20c8083010202148d6863d1102038c7d891b313de31d46b189290ef646d66df8646a3671d6c4f586b12363190c579891d157146b64ef8437109e274c2b1841913c61a8c36691b113de1d6c4f58b2d17a623a48d651b18d9a1a8c21b8c751a1e24ac47691ad9a2e26fa69fd15707ed3386312858e95af07ac6e4484f909e2b5c4e7842b0c862bcc48e889913be18d44f191a51ac227bc3ad8ce0913346848d289eb0daa226256bc84f00c615346e78437014a027c03084a5093a1c8c32f8441082a26fc4ef8d3f13de1d6c4f591b1108e233447486511b161b3429789e30c7a22041128ad715e6247439b8ab723592b5e05389bf12f6025449d864319ba10944e181c5126e0e5c06d8ad6a3632f4c5cc864519ba1cdc10791ac9a7f31d469f8aff1256358a6e7c411087934fe052809f094a127432f84411b9d31d60418081010a018c2f785fb13ae16342c785f518ea10544ed84cb0b9e18f405f8880909f153421b80830102021403186a10d621a8c4f589e30eb61cfc31a863d0c7627bc1bd89df110210f46b0884f17f22bfc4958ddd13961d142f785f515ea276a427c4411a7e275c2c685910bde047c08989c713760f0c0f5884f0e9946be0bd85d2a35b331c4e151ab9c0646a647491a79732337a8d2c5310856468e38390770c8546862158d0aa33f1e0c6a8519d882210e28cdc4111ad5336642a882915e116ae03086350b560dec031839319b227aa8ccc5411d4a46028cbc2eb0456440a5dbcb63176d4656061856485e71dc41794aef8a722bba8c9c15502a602ec095519181d2159a8c7c383147146361d08370a3171a8c34149738e2225ca8c3c33722d60cd2480c3b705d224047de835ea2f30c4418681a522f14616186917b873a0e7c0385179854a01c2472c77711c945d61ec86ef0eb142f659487fb158615e42c086e50a86151485e516d8686012a8a2c6a318ed447e82d8a42a22318540bb85cea21316642b14f078a8e3c1a87fc7d302c943b63bd8646a1d31aec3c750e3938e0044007801311e9436652d8dc31491435601280230c95432e4a782eb0ed942ee07180eb02fd42be85785cea16b034c7be8c211a2121ee259887b0fa542ae4dd80110026003c450509385c20c82828c52f1279413e0e98124a097069407650478d9a28c2803cf8b06420c8c11980ff14013f7e5058a2f144623fc5124f8b94fe401c5284537892a14da7b2c2d915b93d5e2008fde801300248494f258012411a786c0091e4902260048088934700244d140878012021a01dc0090075022e004808a807b002401e4e7d801239f201fc009007d3a260048e889c2f002470b4def801237ba571c00915c52c560048b1480e300240384ac180122b02570c00915c13ade17088109b6703440f5802902723d943c380489b5b06a40ce83749b2f42ec6884d6b89de10e26a3cb5d197134a63668de698f718143a24c418b4a03b25c5c5a502992ba60048ae896f313842644ae98b3239f2568c19b02f925de5c188e292df0a5413d49678da237524afc19d02fd255e1708b8a92a713ec8274947928e238c38c890f0f02) (ReplayFast.packedGroup 6 0x128c273843ca3f708745ba5085a10a28528fcc2cd1e1947de090858ea3eb3cd44fe4f0d80be3c328f9c05f0c3a3a34008800f21c600f401d833a9d5b405475651f18d62421a83dc6a320f50ade17a82b68def1abc85046f580be066403845e98dea024437b45e58bca01b42f44ead9f123ab28f7c7411bc947b63588e2285af008c16b4935804624d284ac03721290ade3a082b69de300d4778505985c64162780c9651e013a8e2038ea292a702744a9506b880641aa7b0c1b71ec1274e28989d292df08144b75055817e4152829c63520a547ae02f8011001e004c44e4443817e110a6bec373067607346be812497cb017c5f24f0d80223c328f4c7410ec1479e2fe81bd1e65479609991e38f96224a8f0c0c3061d273e07f81eb0bf6273c7b351df889611f45618868995f078c65751dd96da34528edc531210147662d091d786861ca28eac5310d9a367462c51d387ae0cca8e8c119067a0cda8e7c01501d947361bd8ece881337bc2048015230d472e2d08154a3930e244bf51c78706437a8e2c3890e5d470e1e1909292e725cc68d5141a28223528e0c8eb1b1546fe29881eb1b1636e44784c719b1631c447451bd8a722ab28ddc8ed1b1546e61c1911522ae437a8dbc205044946d61d0873e907720ec1cd444f889e19428d9c6c5008946b62d28566a20303d45ab50e1872641f487050bd97a6190a68fcd1f22f9410e1da8f93a25e18b27b2c0151ec93dde1fe8f6b8e0a18ca7b2c2031bdd399e464880121cd380617083249b7f10ac44c48e583ea1912374c8e50dd1369e35187089aff215444b4d63802e03b2681cd4b0e9933ae02181eb05b614c431888b5116e30246fd88ed04ba3c743208ca899773bf43164c8d878e2fca63bc28b05220ff263ac4d90c65310e2ff8f92986f1e1c0234c298bea1d125ecc6ab19ce19141bd8b87841e0c324f7c203044927ae35a8c8693cf0f0c4f1c2331be2194a4efc6cf1cce345a4ebc5f5187d274e209846e939f0f0c44f8bef0f0222d44948c2893970b8418049c785762aba4dfc1bd0af926ee29c8dde884f109c2a8497b86821ca249dc2d51ec9231635c82d90e111df622590bd10d1183659883e88b1303f4306857c89f714247bb4421808630da052c4fb0a121c1a04fc20f0c89020e1e18af08103131c2e64063874233aa02fc05f13ce1df44e98063139e02044ef863513c61a8c5ae8c7680c7020c04089df00c61df46e780a5013e129432f849c812b1a8c67b40838102277c31a805f1a06279a040c8c513d6162402f89e7012a1c5c486890f0f061e0404186a10e7e0dec04089bb026307ac04240818102017c4f3809513ae167c6d34085a08618c2041c05f13ce1df44e980810e2e24145e9809513ae31dc4e7859f1afd02064eb805f13ce19343be89d3118a27ac2c480830102021438b890512062f4c5648421139e0fcc5938c770b221a8407a873f026204644e38cbb118a27ac1d089cb11030ba43b44409862202ec6f741319376017c4f38d31012b17bc4eb805f13ce19343be89d3010a1c5c4828bd3012a273c59383f3026216321f9c41508dd04c64eb864d0efa017c04283f30b6618f431d8c431101025602f89e70efa274c38b890517a604c42048643084a108404a8213137d10863be805f0c9a018c6e780a5013e19d4252409592162bfc23a84210a12243c3c085ef13ae15bc46289eb0b1225ec04a8083010224ec04283f30c7a18ec44080a719661db443184550cae0aec6ea85f718ea276c34885cc884317bc4eb856f12f624ec32886530882141422a81f50b1a218c1f98cb30c7a18ec0538880881304c402f89e70efa274c38b890f0f02242c57f890516da17bc4eb897b012a24ec350828f0812194432984410a0a07d42ca858d0b3e0fcc4dd863d0c7631d4440811f138e08ec21044098d661424098864108ea017c4f3877d13a61c5c4878781121a1e0c4858aff120a2db42f789d70ade27bc32b84410b1a2f64431845508121542098c47500be279c3be89d30e2e24343c1890b15fe17bc4eb856f16be33dc21684250262195c32984410a0a11542c68bd910c504c602f89e719ee1a843be89d316be10942168475170e1c5c4878781121a1e0c5e6890b15fe17bc4eb856f12f6025449d89ef0ca2110428284550b1a219c59f859f0f1a26ec63a8dd5046e08c40038049018e07ac0984c75918a27ac2c4873f06f607040da83f693df0aec4f781c1036a23144f585890d421cfc1bd870107f127be28486cb118a27ac2c486a10e7e0dec2f7897b012a2abc5ec8c7513de1d641da870107e92f662cf89bb012a24ec37f86b522021e425c3c05f13ce1df44e9871712162bfc4828b6d17a617bc4eb856f0c9a25ec04a808501ea06fc2c785950882105423786510cae167c28482bb137637543dd8bd916be1094646810d014e2e1c31e888097b31df44e9805f13ce25ec04a893b03ea3dac4df49d780be279c3be89d313ae1c5c4828b6d17b22bbc4e74bd9810a19346b0877d00c6373c052809f17b2127a6b0c41508e534ce19b8335041645aa689c28b07e92f6602f8bd8962f1a84380873f06f60fd23bec05f13ce23144f5858901060204042877d0832104458b85671a2618f444080e31f621c644828bd32369346636686a30f89344e4f1805f13ce1df45eac4191a8d2c5e46289eb0b12)) (q (ReplayFast.packedGroup 6 0x15aa9a0cd150aa214ec53e533f85e2204299ec6eb0eb14cee08e8594a673166c8c853378b1a163c2358117241d45ce0f481eb22e54cd642083d0a66703a45dd5331a4760fea72bce5719514cbe08985949d77057475d532d875e127a995cdf9169a187430d920ea65318e431b88f4a64f4b845ab532582260302991c11106954c8681186a320f12d6e53085310e3e2d6c770530983a20de4730829704f94c168ab8fe0935f26bc50352db8cda186c3aa91f31e4b091c982466d9e4a005497b866d07ba0f7c976466da5ee1d6433692569e4b3c943ac92db1c3a4c242ca4f2587ba0f7c3a986391e4a4c7e31b808a9e4b3c94974531d8712471498dd02f06c14c661c883fca62f0e24673524b8b2e492a98ac3dd07be004a989c569131603b2988c56b027e158a987c20d1cb94c1e97b861d260d4c361ef811b06754aa637892a8a6170f7c08a8338a61311a401f52db82424b6a983d2f70c36003a982c33b24ae4b8287ec3df21f94bee1c983f69ee33dc497d53039df22412980cb3f0f2543468688552a5ff17bc97ecd3114114bee0eb851d059e4be6007801311753dc628e81d7059e00420f2c1e51ee14bde08f8594a5eb1fa43c952f38c3a04843368594a5e3033c4845239a4720dc2977c2db1c454bb6234846b001e00fa975c013001e004400d52e9a54e197c2ca410d81520432973c3811211313e62792ca8cb70e0c32d8fb2a5cb483c1ee91f90eb14b8e3768758a5c318e431b803a9bdf37bc96fc0ef00d6089296ec24707ba0cca96dc6f10de6483a0cbc14b032e07b296cc3d70eb12fb65f6862ea28f14e48a352d78122023c038817f098a028c36182a6a5ab173c2e68173097e01c2969c3f517ba0bfa968c34100954b3e1d18e5e9db710ac76d922ca59b0f749294d69993624223b2c6df1ad21d92965c2db20114b26025849ca58f285460c89fca58b0df478b8a14a5870ddc0e7817ea5831cfc95fc3a5257b0e8c03852bb9b16285295cc4ab15b94ade1e18a3ea56b10642b65073820241ca6b8c30d1ae20c4a58ccce70d562c62689c2911a254ace0bf8071039e0e8c958c27106e145b606e91ac80bf017c8b6517980be45e28c2c05f2309002602f80089e4b017c792401180be0042007c05f001d004e02f80129d1b017c7464e0b80be382a70bc05f1c2d2b8e02f8ae2963f017c58f4b1580be2c52025c05f0095013602f804c80e3017c0384ac180be2b02570c05f15c1257e1bb8371039e257a957c53922714ab629e853f15652b361198acca557087c322829105fd4aa6231866ea54f017c786800f0026004401f866ea54b017c2ed85d700e14a8e07481a38346159a950c2e3227105663c981591ba94a7e31c863711c54a7615183129f4f017c0098fa69767017c30b86191765234665988d10f214a6e35591a0a53347e419d529789de13c42b552958b1639ea949cb2919c54a461e18322a51f36145808322a2f7017c8bd528d85424a2e0d483b0a5130a941518314a50f455c88a528583c617f47cc52838c6e18e4443528180be19c424f849b0b52012a93fc58d0b2a167c091527d80be0e941d1836b00e22b8c25f85d09f53017c0098fa8a4f7387c38352798a2e49de2ea8b570b9a49d60ce9218a4e71c5c52352718b1e49be05d8122a4db0f641b882c90eb139860eb8e60a4d708cc10e8647117e23245648801104a0c8412b83eb05fd49a616d9009140e0d0c1fa837b225a27a44d88971046642741868a79041e095c3fc87f717a62ca456486450c8e195c19086b30d6a10048658792a4cf0054598833f017624da932c6d51a07340c5fb52638bae174a930c3c30e99497e02f800f0026251a802c2d92009497602f8011001e004c442427b84f61a7a92dc3b71bad09ee31e82c704f549660d3830e97f72bfc49586d517f5376e2fd8dda9b47112c62c8da30b011e8628984130991130e00c84c304f9056e3c88cb30192056c3d05257823e0cea92ac0170249494e3798758a433073490c52518d4a28c2927c1d7039e173a926c17306ed492e230858c86af0d5c2de4c3b8a7230ea924c2651d39491e1ef83dd1f6145261198239044114b6296842908f923e664387930f361fa447c9116a017402c48241bb8b8216ec0dd9148a48b0474043524383a60302087c10f010d490620c8898a47f3794512523d8a7214ec5158613145948ee0f18908a473097c3424f638b3a274a58dc855124e1d3a3d3c41910390e3666f891d11ba2c7458d891510a223b448d877b123e1aac44c8cd10c8a1c1c384842503ee0a1c29482ab12122abc40288771ec632cc59184b102c603247e4838d0c521e9a91bc6df13cd48d673a8a24a4670ba49135231944a0ba4511522f89c6132a916c5f10c5548ae35892298a72489e7c1872ca44b283c8f88a38a4470874507496392c62832910ca2507063f7a90fc1d307c148762ea85cd033a05f290dc06b0bd9486605f817ca42f288c4f98a25242b0edc7d9521394ca37862158de0a42328a45b38a26a41f017c0078f24a08f411c5174ad58a7a085c56a520d84ea0dc2905c4df0baa17340ce84e90bd9137e28584df05b948261d785d50b9a067427685ec9ef33de46c2520783d6434463c5205834a0eca901c3790412092a900c5390ef21c4c22984511be6375a5d1cba3122547fe02f80110026003c47751fd8942) (ReplayFast.packedGroup 6 0x46bc2e6939f27ca1d5c28e80130bde10ec04593db27cf19c437e53e58d3e0dbc2e94977801e25da9f1c1d727c539a6734800ea7c71d541f353e1a7c6493c9f083e696cb2d947d353e18d564f849278755272717342e78fff26f64e4a9f1cfdb0d564f84927809127be10447ff8089092a12242b3937b0176173c59a87550c4d4f861d7939b27be4f842e6851d1b9e01bc13d53e1875e25f42e953df859e09bc13d4977917617bc4bb53dd9a9611e29edc8e316ca22ea4bbc9770e914f660078515235d4f5e57a92ff0b994c5e52c8a9b15424c5c5194fc794ce286c5498a811f8e280a98ec2e326394f562ca858d0b4241527b9cf73146d4f4e36a8a549f1728fc7c58a14a7a3296451982e306c14f3e07180e1075a0a9c03853cd953e29b45438a99089614e43668dd29f8f112c7e34f8f9f1e25029e5c6a514ad34f61718d3ca79305341968154a5af28bc8d5ca27235628c25a8cde514b92c265a889508ebb02441f046aba5ae1d747ed934302f64bfc2e6836b0e7e493c20c8b090d564e7c1f446ab8b9a0ed41ec8abd002647fc45686ab0c86232457987811216247455b8fb10e2e2ecc84f90ab25963ea2584c3d71612104457489a2961317bc1da841916114bfe460840f01151d7696b924f076a1d7439f934306f64dec1c284950e423ffc2e685ef0eaa0f9c04886270b364bfc3a48929125e2f143c0871f19f2281297fd2ff15454dd69ba8aa4a78f488c51253c58ba24dec2b353bf8c224ea6009800f1cf91d7696b924f27520f9c9df80910c4e1d74696937b26854efe04888c1277e17429e1c40d08d94f0605f8124a77f4b5c046937b0ace4ea4390875ca7531d549d453bd944e282c67589f2a75b295c6a38a58a7534b5c9a181cf26f61734270840f272610e296bd2d7075e4ea49d653bb844e0a9a9dcc5d302f64ed673e89a2a75b4ed496b8fdb275a104421d86710c7d4eb69dc83af076a10649d685cca7730ebc9cd841907ae2af48718013001e47fc21d88ad0d56190c45f8af31652242c38b8fa70ce23ea48f593b784662b6a9dad2d7075e3f6c2e9817b273f104404452d7875e4e6c96b83e7075e4e6c55e939f12fb004c007897d08794ece6f28a4ea75b17bc584cb090e9224a44938bc517321c5c54d8cdf15414b5e04683af0ba64eb42e6875525ae125404890870c4e164490c819b0e7d4dee05e937aa75f164405f92e0a75b0ebc2e687550ebd4d56321906915e64ec49c04e739ce62a9296bc43b087e005c4be43b180da01bc1d850878912103421d4fdb8c7a3f6c96b924f00220f649a1836b0e7e23042e685ef07a60ed420c93550c724e849b990870e9224a49b4c77b26d1421e51b8a4b144239c484353a18e46264a9aacfdb26860dac39f92d7118217342f7924f00220f641da84190c724d549d08b6515494e8638c93a112062ed47394fdba5ae493c7ed80109b4729ac54e8a97150a281c6d18a48a70f28e45228a0d07064e1a6d1c0ff1b453f6e31e8fdb011a4eb424a8015275d4ec648e9114a75f159c9bd9342a75b023400c8015087201b40be93429847010c61153a787b20f6c0084fdb9fb64b5c1da8419075e18f42e681d700220f641e98639275217bc9d3874912521dec32193ab8d621a8c54e53a98e7e0dac2e953a794422a9454c8a9f149639cc11988bf16522b6a9d2ca75147a29cc91b8a129fb7006400a843d075e01b47ed85cca7471d243a386d526d94d569aa8aa2a74322fc5798b6312161d2438c8aa2a73f1d542e8539d8f024b2a9cdc1d7039e17429ccc3df07ba00429cbc08f01220f9a9c7d38f272b379452e905b14a94dee0cc817ca5af023c96b809126f60f9a9c7cde514b51d9e5438a990ece29b29bdd37b25ae023c00a86170b9a42bc25b817d03324e3c9c9c4950acd306e1718c1aa72332e454e538f803210e29c6cc591196380a9c5ca2f145628c462c8a26a713286452a8fe1145d4e1e16d86cd0d4a388a00ec01d0e2d4e160a88153033e03c29c1ca55145e3f44500538194a214e4527537f892a12242c6537ba5ae02440478019002a10f41d7806d02fa0f9c30b85d0a52729b45108a9f154a2a1c54c8a4b08962cb494988bea6d3191c596935f9462087450d535595362a545508479180e2cb2584caa3154a1c5c5848e72a5af4d7c31c90af06d61cfc0b9836f26aa106496b85ef0c2218f49bd843526d14df61198764a6f74de49b1d36314d54de63589375204224a49bbc77b0c854dd65368a9f153239cc83b8e02a6d301c41039368a6e72a5c50f8a49146a49ae170926aa6e34dc455285fb15094dc69b5936fa0b64db62fd8a7ea6d7288451b91f114954da604880a3054d34a66948a86a6cf2a6453f8a191526280466a93659da24b2a9b1caa5150a2a7454b936197f63162694ca6d153e34a454c535fa6aa0ebc2e9836b0e7e1d7a9aec5fb15054d6e65c8a80a6ab185c96bd355002a42bc1b7836b02e6173425b820725ad4d6696593578f0223229aad355096e4b029aac5d126a70dac39f513385c244ca9a8c829120a1c5c5238a0511722a0a9a7ca331a8e28c29a6c3a500e14d2e36a86cf20a622729a4cab306414d1e82d91fea49b45ec9265345839a02fc09543cb8d4641a21e4c3c907962aba97cc01125f12b565938f7b0ab22b542a84973912e20a44b95343a15e23042e94f859f0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3baa42c6d51bb9520e1198dd8a9031cc41c18ab9144951fea058e2d0a3611baa3ec38307262892a3dcecf141951e6199813d067551de1de8a4ca8eb1d24a3a93ea86733c349078338a8eb1b7ca0654738b1e51c628c846ea8df295c15b8a30a8db02fc01d546b969223c27a7cf4f14b9519e0ea9466a6bb4d745515469839a1652a33c1cd0ba13d467a88a7a9a7334e43a2546581ce159aa31c5fb14a1518653f8d1b1401517e5408d1b140551761ae883310d10a2e386828b0e0d0d964fd8c1914250ad64548a1884d30d941b082b504d1516e4548a14a8b336dc52854579476290c5228b61147d2d3e5a789489ffb28ec51f85311ff951562258ce2a8a7294451f83b71f15514651d8c6d14853ff651d8ffd1485513e5398a6f18da297a97ad2f5044151361db8a3ca8970ba4523544985d2215213fc76326d609fc7e1808f118218d433a5413820a4252612c63d12f909fe13f867492fb02ec01d427f8c6a09fa339c349126d09fe3b1936b282609fc3398495284210f41d78c2484ff1d843b1936b2826122430b88c10ba650c413f8385092a19e213fc43d12fa01bc37981ef0c7209fa69cc6d514aa26cc5214b5d97662d7469c54478dde09ba69ccd3923fd50b6a1685668dfb023437e544582ee021aa21c717288342f4482541f8eb250fc2e64d0b9a164d0ca0f8566a87f145c460543d878628e2a1dc591017639f2a1cc9e721c54c8e19d8333264600eaa1bc591286b047ca19c63d007550c62e6941f0ba550be1db8a46a85b173c9c980bd285718f404352319ab648c2a14ca8127d62fcaa13c335066600ec121920ea84b0f3451e5423843a2832a10d343070a507e0e8937aa83b11442bc541b848e0ceaa0cc6110c2a16444c3920f1f8239f20e3c155127e071c0a854178ae62152739ca9f154a39cca0acaab19bd504e2e68d0b075d50361de8a54a7db3ffc21c84ed0b994fae1de8a56a7cf087451a536b8bb214d26d2c00f02f9342e2e69393011e2302612c5d300da4fb213fc27f0cc20b425c5c73119be37aa244c41109111aae36a86cf152514de9c58da527e9122629b86ab09da4fac24483b50832409421e84390bb615842ec92a5092e124c3388273171618f461284c50b8a1724830837706f645ec685935987aa0f4c9a3d2f9268e47aa685d37326d636649d14c258d3e0b3c9f3851d184a022a5c5c3b507b20f6c73181ed001e483c8ff8fa917161ac43219359215514de35584ed27d614dc2448419204a10f421c85610bb24a9433893ab281a342c1eb9412a81b1d3c111863e9a174eac1da8977124e504c1e9940d2746342c55254139a164dca161c2c705860a9a8aec3d322b94fae20893ea93773f6c4dd8cb914e926ee7ed935b137632e454d541187b2185c009540f8bf62a029f8c63d27e150361ea858d0c22501e00893bea7d71aaca0385d908324faa731c6170dda398a9f5c6750c6a4faaa05c6130b1950263528a44a80f14d435545378ab614daa02c2e306cd500e5e492caa803488451a495b802e131c4ad53fd925a1e0c9fe53ff9aa2297a9fecde527f7354452653cba7f64f2c39653fb9b6e4fd666f8a30a7df0c4c186833d01dd4f960d381a906254f8e52880ff13ed3dc654e8a6b150a316454b4757867a0c42244c4890d561d5c2e293df27c51d5e3558f710bb21d7c35584890eae3dc421885610926125c24a93e509da409420c85d927de4fcc2ed863d0e464fd40e981cf27e14fe652d8a3527ef0df49e4502f871236dc817835ea7eb07b41f0815527be022409485c901814fce2ec8762a7e3030404353ef87be0f749f886ed27dd4fc673193ef913247fa640c00f24ba32047d3475789da10fc7ff84390bb6175400b8756a7cb122435584ed204a4f940eb85c50c224f7c009920f087a2cd421c53e58d5613b481293e5092a16329f2c4ed087e156c2c6539f811e0f9a244c6ab273e12249f0c5d90ebd12263aa8488a793296c5248a9711fe287a244c6ab0912005c207895a89134e7c9f286ab254a17642ad85610bb613b421c8497091216349f087630ce24f229f6cd3b02f94f261f081ed01464f2431f8d3b041608341038125054e2cc41d653eba7b64fa65c28977a75625da9f2c08f039e23042ea53e18d564e7c2ec85db0122023446085d502fa34ec3388762a7b72264550539f8d564dde2768dce9fb7231c5798b7d12161c5c53b8d1515053dc61d78535002e256e4ad85d49d9b0ba49574b65a6ee246a4bbcbd317321cb49c8495b833a1d5e0e7817c8e9f45ec18946aba7c21aac39f83a3074a0dac76680708d574fa43ab924f27c2256c9cf93d90d563f6c1da874f0862022c45d88ef12ee19c49ed49779176022c2f78b648e9f493c9ec85ef076a3ffc9f286cb0a3a3dc400988a712ee18d48f5874f125235246178ae925d54fa63aa895aa73f256c2f7875727c21aac7ed83b508320b3c1ec82c707a618d49cf93e502f612fc7ff8377092a0dec8bd856701c201c41d1937326d636643a4495b8eae493c9f086ab1fb6020457a85cf0b9a0224045836b1ffe1cfc8ff895b117618d49edd05b23d5256e7ed86ab27c22bd404080890116493c2e7836b0e7e47fc01f803b092a164c96a806b00720ed41eb939b11922bcc3c0890b0e36238c391888703da464c4ad539b8d6240fa3abd3e10d563f6c1da83af2736) (ReplayFast.packedGroup 6 0x4dc41b88243053a0b42a6fc63b29bd53869f980f0a9bf1764952863d211205eca5a54dd807e00ec2c953fda7fa4082a6dca9914422a7c5258a5d276e2c04a4154d9925224b441587831aa2533aa6bca1314ea4c8451454d58ce24672a69ca6b143e33ac50354d1a6f22d429afd35f122d533e5268a1114ca520c51d4d0f858a343aa66cbdf14c1532e0f18aae96170e8c58554c9a0fa246aa63c41101e2122413f84ed087a53162e390892549530e138837881e310440785475a8ea28d2a60c6110c2a004aa5fc51d0df551d65358a79143e3514503400d94ce286c5408a3114ea003450153b986960cd29bed4750e894af635186cf23494ac6514821d142549ae39f843325791df63be8a66a36345a45004f03946229d48b48a029a3303fc7004d0f85820a9a095cd0f02551df653a8a93150214e4636412b987e2912078c27f0efa122420c93b91e060dec0788af50b9a4f5ca5d863907464fb41d793ab092a159c825820b256103c678193b926fa09fc3be84890bde3c4c8d785d31f8605cc1b691b107461d6c3908723214e4ed431c820b0bd20ccc0788611002207bc16840f1874601c420c812b1a3210ec078849702a24d9c93586ab274a48dc29c874512521dec5f78d491026190c7998653063a51e63518a449a3310641c284352096464c02094671a322a64532903f0a622ed443484849a3351e45368a8708963462a3cc6ab0e8a24a43bd8cb8a8cf2a4c54f8a6715021aac906cbfb185d46c613f8f0327723c4c2e98173235e0dec3be8489236218e4105920d1cd610f2906d3ab06f6106490684950ace412c958d47916cb2d949b9520d9cd610e28d8cf13235e10644568aab11dd3c0e9dc937d04fe1df4244873f1e064f5c95894ba9e07106478991af1f863c0c30b91b1241a00428d8c8ad114623bc35291b09e07519c78991af083222b447788bb0d4a52d4321867117a6229c4748f02a8cf08341b853b984fe12249dc8af50b9a519ca5f86970eb152fe31e94c0a77352fc9be827f0c7a530c1d283a300e21d6c39084e12771530e13f863d297e0dec20c94c3297a23bc3588b64a98709fc31e94c30912361c13f54bf84fe122439f94bf1cbe4b52a5fc48904fe38d43be94bf297a228c01e803b11de0cec47a91f1110d52fe244827f1c6a52fca61d1af298318d4a5a54bf8b960dca6c3c5cb1b0d52f630c817b22be4f629bed37d0ce92d965b2914ca97717342e784e102e601c2a5cc3c314894df631a937ca8cf09fc96a942787461cfa822caaf0a8a41124abca9b1462286c522821d12ad4df613f934302f64df2722cd0f0d9e39129bec4190c724df29f3c2e120462832935ca21146e49ac5255367953240fc9b35133944244cc5254ddb9bb6299a9cdc81d14e54df64718d4711594dd69f38a1ea527221c45686cb2641498e170901ca3cb31344ac503f8786290a7e3c0ff23c938fe1c98ce6915322a450d4b2d84f20de23bec27f09122cb43be84ed0ac24a946d1d17b1c7e1d3a3bed4670e4209fc5969467236a10642b3919101c61df43388639110e229c47788a10d6214c461186428efb2cb42b380e3232209fca33848929723ffc21c93ed24c6368c7e3877d13453f1e308846f284e41542c8477da8ce106413f8b2d236a4644244856729724fb42f78fff1b4618f4071937517524a4c106837106f648dc3be8aab143e2a5c9be8a488efb27844d48a67152625a45018a1b0efa3f1a6d1c5ef0ace038c8c891b528fe185ca138da3114e23bc44e88a1003623d42258e7f112e2f4c9cd4da3a36a18f410683711b464eac1bd903f15e624748a654b981d610d48bd807106e209c4139863e965b14d45968495087551be18981490619421e5b088ac965b09fc24483af235e46d420c843d0876421c03694670ce251bca5a940b165951be31e946f06f652de9d5864315e62f4c48e88e9229a287c54b8a9d29171b3468b546f86e20814a434b2d91ee23bc00d86b111863452555cb2d1556339aa33c27f236a1d8a91bca7f142a2a0491b8a3ea85b29cc40e8a92a84f2ea419f9467284d5066a2b8a4684ff122420c827f16d6522c9b5873f0e421c8c1bd946f1c26409421e8439070a342c3389431285a1454a0c8fdf1bca52565078a5524d628e2a0cd4190c4e18f40ea9186a8df522c9b5827f0e7e00242708723286252529bccde528de283c51286cf26414dd6a338124934f02444d3536fa862159a9b1d37526c64dbc9bc54b58112022c0439346a9672a5c50f8a4929631b544f354af848e0ccaa56cef9124d52ae41587810ed23f8450654a994ba2a6451088ff14954f369e68a7aa94f282c6a98a22a94b50c49a188c1011e4deaa4dca45152623fc50d548b8ebe2dae13f949b16d619c47ff8439291610eaa4dc75b04fd48969128a24a91713b4a1887210acd2dae13f948b293610649208b6b14b5528e50c8913145d528650c8983145d526e33b84952482296c54b8a1f29361584a4b949f9492520ca4ec3b710562124934549b9a16159c31e80e311dd526635891b8a92f0cfca4ac3112927081c49b5491876e290aa45c4190a6a10f421d83af210e1254a05948b2922226453c54919132287c5428a35043a523e29c8916a91b284c4c18a2896d7287c51a821d16d6244aa45c3b100de50c41898207129552261c188ff1479521e189830d0686)) (q (ReplayFast.packedGroup 6 0x2a0a8f6c2d50db247b2b00ca5514ae1b34afe55ff86b24abaafecd17141d57ee6448a30abf30ed47674f6f85b63dbaafbca93148a520c50d55f583d6280aaf9c5d92b0d4116684904495970edc56555f1a31657be3668a7eabdb28e4528958f13ed578eaf18a72abd7293c9c08552abd32f1c39f475d811e1d72af3c3dd0eb157961ef87588983023c00b84c102fa17526d3d0471b4d578e366918a9edf55347b783faabc30a840cd8070abbf12fc2e6411d891e577c08e920e90130fd41fb82ab035e2022aefc63b0076123aaeeca3d144631e44fa55db85ce4abaaecc3b721c5575e52792af14a156a621295a8abab0b5479f55d39dc2286aae8c33d0249526e1d884ca9bd737aca4d55cf811e023437c55cd94aa29345288b6114ad572e2ea863d288949e628d927897c302fc5f085d509c6173aae4c5af2591571e230940aab8b337c54955c388a657062288b04a4b70ba492d55bf8392074c0a955bd8df21d6267fc5d70bb6165c247940b2432117467f5393a726561aad5d5ab152956ee5808ce2ab730f6ca708086ab6f138c2ea55b5949e124c7478a3cab67282c1198a2eab63173c2b581cf26f5561eac385ce87130ba41c48ccaab5f17f455955ad83d20fdaad5d483148d56a61779556aa8f2774aa389ccab4f337c54255a5820e4252ad1c017099556862fe8f7cab3f15ac49b831104464a92acec4612b3734ec93f55998cae0c744085591ab222a02acbc5391f4556565398a6f185e297a6d2cda5002633fa822cbd705c60df4798885520ba4112ac9c42b1bbd56465018a452b1f07ac013558d86fa0b8c7c2558b8c7a0222ac4cab71449561e9bd856a9c1305ec7048cc8a9cf01aca73558587b64e9c009800f11ed560e089803aab03039c8d6557f95fe23b436c8653055a1c2241fc83f15b13e7e36c86ff1f3e2abaabed56f0c7622eaabdc7ef0f36456c11e5579819624d274ece9d096155de5e98b6d17ae42f43228c791ef624d43888f28aaeb191449a86429d8f14e476355718ace55c42b155739f7e159aab8cfbf268555be1398cc89d8f3ac4763556d82f6022aab5cf7d126955a625f92beaacf37746168a38a49b2b0439f469582e61a54926556585ba1272ab1cef523a23b9c308861517c94c960bd9324a5134a24952427faab203a4a7f827f2549558617d8646aabf253c55941a1833e0684187555da0b629e2775ceeb085d556e05780d6aab316948c8427fa51209faaabcc87267f3c2c99f8ad8aaab191c5b48d78aaa70b1c1b9555181863442aa7c26d06e13c465e98bd71e2221527c3c01501dd3d2e1d1827306ed0bf63a38929124e1dec6728d49106a191c2ac85510ca602bc388853d1f0e07d43b882fd01a61f4c7a5554d86fa0fd2aa5ca5105c628aaaa4c5fb14c1551e04e809713aa112c241532581ba4c9256ac77b19ca2b52aa2c42b17a62db456a55438116132a7c3c7110a7e43cc0fa81f70ca61d0c373836706be1e540c68f86aa830114242553f974e2932921d4e12486003a926d24d00e154f681f8746aa7705eca708ba106f254e630a8277001d54de372953588a61942a99ced11ce954c60f1862ea5ab4a9496a552f808e0972a96c2f1212954ae04c809b07f53ea60078fa8aa3f13e4328534daa3e4b3c9a6552980121cfaa8fc37306e205cca8f5527921a1e0c4828bd303d631d431984d70c85549604e80990c65548e35d8790aa4308c43738652aa3f09cc038551d806e00d432b551b95c64b52a8cc4bf09e5357e20c8d5f04fd3cbe3c8883b1e5d46de14a91b68d7710b435d8642aa2f07a431955158a02450a5eccbd317322f62a89c0d307220c1aa88c5630ad616947df550f843a3262a86c11f08ba00faa85c0e30ad5542676f8706aa0f237449555058d9a5402a81c0f9212954061c192eea9ff169455354fd822200ea676c0a50a0a23ac6a48ceca9f7001c3f1448f8b2a123c2c74ff9a9de4a947fc54e781d6539aa7ac1bf29e953e61c98b06a9ef379452a54f5836a04da80dc531203553ce3a487450daa40faa78c6ab0e8d53be95285cea9db132c8d753d9a7b22bd2a35d46b157953ae535844b1509503e1ea83d3002111e65b18bb526da11e4a0754e986f20b440bc8010a9cf4a942b5537782f64ddc57a54e58b9e17340b984bb00e1538e2208d84a9c305ec57a908906e6175495281a909c617b2a6fd2a5188315ac62085629f4f003c7d340658026483c03254d587a6003aa63c5630ad603a42d8546b8982022a9e0c4c10025486e037921aa6ef1754271917b087f0dcc1bb82c704f903c607884ed04fe535421f4489a8d63c7221fc27f298e03c4276848908321d8499e87630bb210fc9bf89baa6e3004c0bc85d4a6c73c3c53651758ef622d213fc27f26ee03c2693ca1d1a4e28ca687cd0f049539ce1de8f4e96d7285453f8d53147d2d962988a5e92ef45eca434493942608cc51e427f84fe124c5b584310ced124ea7094c701e213b4812906104fe122439185d9254a15842ed855b0832368c8ce8497092610c4844817903da05544bb93c1275618fc138837106f60cd45b2497782f205ec8ba8e630c7a0ce47d491ff1f6247c447a427f92ee104413f4977a9c2531c07884ed204a41842ec92a50ac2122420c8da329be17a49b190891ce625dc249843102f617240bc8927296a147c8108271268e) (ReplayFast.packedGroup 6 0x55fc42490ef9ad2362a75ec6d50bf641c21f1ca21204e283436a8ebd1bb90d661ac8a87296228fa1acc6b50d660d64119948311fe0edc414882d105e20ac1c08bd315fe1e0c4248bff17ee54744d58d532a561e442838f9e86b3292c51e894d138a263436a83bd1bba17ec29c8d031ba624a4496822d08a22fbc40987831ece02cc7be8ad284ff0d6454b8a550d6209fc51790ef238909fe1ac8a970cea0f8c3af8a550d6219dc50c9501222a1b2c49087590f021c8c1da92cb04fe28021f1c35907c628bc54b8a551b6e43be48d881f294538c653991bd152d0f8e1ac8a7307c629fc29c8a970d6219d452a872d12361dec6728553018638c45498c99041e3e2c9198a429f170cfc3ab84089c632a5c3588a550e5a24843c08a192c4a471c5214cff91d61c32618cb6b16023e2a4d7ce31293d0e2616d8a07135e43bc65843598cea0e241ac8599164a41843af949b26fe492c22e85630ad2309467f43598cea0d649c78c3114b6287c51a937517260b8c4898ae705b60df4969882117ae4eac1da8ba5108e45c43ac825719621c8c3778229140e4c2c8ff4c3186b219d433b83890b461ac46189231244a488488a838312361dec6af8569018625fa618c359071219dc9c786b12c9a19d418b86b10b4611d42a691152c92246c48e877b1a9223b4abf8bff1772357c321951d0ad2491c1718cdd042e204c2a185450ee6001c3fa885f047a10bc32b84d70ae230c2923ca0b1a2e1b2c823875907be4fdc92354fb842e53ea9fbd37b173d44f62258bfb17f10e261ac913d0712526c24780f528021da45c9d3f714b51da6a009231244a1ac488a891b0ef620ac66e876914190e261ac913d24620e2452d8a1f149228d411990d91726244a1c4d2250d62592c5278a2914260e2451e513da27a0d64b27901297470b8c5d1564f8cea526c247859d023e04842c6846108ba483ca6e872307ba3f02809c67708ea593c52d89b113d229e450f8a85146a4dd429c82e312260b6c1be882110362f5c9698ba515fe1fec42383bb077209745a28cb12025593ea4686b12c96593650790e11449592e35891151236247448f877b0f062ffc5dc86430d761094b24957f2b41592651582e3210956866a4951d17de14e440982f105c60bbc50589c119662d1416b95a1155d5236a468a4eac8b10ac83456158b9e17344e993d48dfb023c37e560189e21b229d0cd0f27be0cea89ec359271d2c866a4961516d51306043808b011236921acd64506b2153433a85b50cee11d42d183e3227a1b0c07894e729fe158c2b4804b0bae038c590837b09824e84ab244c189820b746b0849c96434eac9e48733123624744158d4911da2374b0095f71132361473786cd1e36100c27f906b164212c289ec63d2c92106407884350862125c35086c9054a0a8c0e38d750036221c450888511ea190c07f82e9046644f445f56498c7a168ca7f85630ad2012c2eb80e30c76559601f808b2ac9591e35586cd153d591633a833f06b21d7c1f196250d8634ec07894e72c8618fc10582071662417c18883df01d20492b21c4c1082e4c5493a8ba8a937526c33a538d94ea4e3452f5641a912293a9c6d38d14dd37ae6f58a56975f2ebc32853dd96622ea411483b527ba2b6ab1fc129018158f66a48c2f14dd58c619f962086b30f8c1ac549b8e42586a1f1c6750cee1674247858d24ea118422e8723053618f4a4d93a0853725f449b424d885629b208ec6770cea16742c6845d08c2123cb12863d24ea0474126897d0d2e1a741f182d103de0a6c14e8312a93f54045095391a0b629721acd63114b629e45428539143e527c54e86cd275627a44d8897105b6345c47588e911e61dec40988d90f024e4466882f10d0a10940e28359225958ee542853914d6223622585311119527eb188a5b0cea287cb12949eac6358c49d5963b12a2272452b8a51149e4e044c886cd071a1cb42fe891b123e2fbc3c1857d036218b2b1dc6752c624eac5c5891b123a247c490877b105635243c1878117fe58e4a4495f72afe0e0c35d86cd07f22daab1cc33f2a0a58bc50a8a812bde5402a82ca752a0a284ab1bca611b7e29bab18c6752c6225444e48a51141e293c9c089910d62589451c963585b6428c3bd8bb9042658ca851c2db109223ac48d8c9b1a2e362c8a690a30db20e5c48456338e5a2264914891b123a248421282ed17de3524abf878119662d1464d8aaeac6358c47d5d4890d620e0c88a91ed1236247c490877b10561e0c3c08bff0d76514c1fcc77b0c8610946a4951d0a72204c17482f105de271450681c519660b6c7be81e91f560fe2a44d489142558c6b128674ac5f36c448d877b19ca2ee4688962d841e334ab15cbc92905071e07483430b4e071ab14c5992c35589e77c88cca04f409c50a561bac36163ab12c33f0c7a525cb11d1870c7625f2b10cf7f0811587e2fd8d36ac3b005c0915425a84a293ab0dc58d13a649d236fca870dbe2a02b0cca670dbe29b2b0bca750dbe29eab0ac82b1a9230bca67415b85d214e4407871320d22bfc21684250ca2194c71d845304762c140ad8aaea4eb173493a85d4ac272c049db5611aaee1f0c8b45445810251142e7560f96522112b06c0d32af1582e43e87ed8fda0882b04c7092c0f235c4735605906e0d827edcfdb2ae94c6e1748383222a0edc98d56039e5a))) (q (q (ReplayFast.packedGroup 6 0x3fc23a8829105e20ac5b68bcd10923a7c09b926907ee449c908c04906fe3fea8faca970b4216a4b1d4fab94b628d41be82e314f22d9e06881eb06022f5c42383fd0ed30b6c50f40c5818a1da419f834316ce29546d88a01148636de490878124292d9e0628769067e2d9c1a1805f04fe36dc904920b1e6e3eac6df8a4c9f570d0c19f8db112421e046df89f9242a28ea6dbcb671f5627dc6db8a3896cf59045394769818a09fc39487690b4216a45b3962f2c6d2d9e062827f0e5216a42d08a73271a5894b204769818a09fc3b48b6714aa36c450086b1070607ac48f87830c6614c45328d592bc229fc35685cf0186486c945830e96cf1da4062827f16ce1ac44fb91a1149a35646db8a391c63593caf085d52436138c94592590bd936de9c08a510d6226444e4895101fe07ac8d08db1113248a448d842505da0bac6f68cb32c6604dc3c382db00912d9e0628db112361dec5b3965124364a2c5c38bb896cf1da46d8891b19ca03145b387112c9657842a980c306220a8494585ce96cf1da46d889210f02246c3bd80c5102614e45dc89fd041e48542048a3e8ed3293c1c186b10e5e551449040c5818a47d413f8e312412482c3b491f51c622d9ca4647699efe16842c780f50ed12d9e5b3859d094a4b446db921722ae36c26dbd2311b6e3cd44fb4db7a4620e0c6db891b0d62204c4bf854f113147d6a508a549c63523471883412462489435892292c9138c67188949144a28ac6d883831236247c8f688990ef61e0c21684252b422ee2718c3930e62246c672917f13ee0b8c8fa40c59c6209fc6ac961b0b4203145b3cb67123636fca9f4b678ef63394908917f16ce27e2062ce310ade16d45278959133228a41c186b115720b8cb2c891b13f61dec40f8813018a2ee4321840529f538c613f965b14aa29cc5178a7f05c63cd47188a012cae2992b2dc27f291a520448f8783123635245f78ce50ef6596c388965d144a2ee417d8552acbb1c441c182e305de0bc44a489891382484451587290b5234548f68b4513e610940f58cb30c5a17f4557565ba902246c4098539145658dcb2b91f4acb309fc23f56578b521ca2b2ac59d20aa163a8a7c813229d3ac673a8eb1124d594e13290f2abc35934187831107625782b28c27f0e5216842ce96152c9f173ca4b964d817a0664077539f867e1ca42ce939e860b0b8ca408383244e246c3bd881f0c92153c182564b8e222bf657e830ea73f0c3c0d380ef002e4bdc08f898708de2cc4165939ea3eb520448d88130a7247d2b0fca4b1476587c51f427f8cea09fc08e85d90e42159c2e78563033203c456094a4abe329445378f5313f9047633a827f0eb604729c4d38917ba528a393c7270939570e5158a1526422a02acac6a31461552668b8a0aaa8f0cfc20455458f020d92a31c11f230d2c8656188e70e19123e3558b21125204ac6ee9462823b123c08e8b512a3337945078a39296253daa80ca3714da28846a28a08a93728dc5368a7b14124fde215853101a207ac5f1435999ca37ec5f787830aaa0d6424251df8daa2feca4d93f71d8e1ad4359842b0a62477c528895d13aa26746ee9545124d526e515961f144d4fde5fd91a51d8f293453095491d8d2fee5378bfb2b29123e18b811d0cea09fc33b8475247e123c2ce811f24ea16342098513007e18f4a4d523fa9ee460e9d9923f1bca2d444a889c914a24e044c88a0f278e1b542fd82db1ba6114422993f723060dec39f86a12bfa41dc66e518385b617ec36a948f216a10b4a808ccb25a61ad48c1550185ce0b943a2876d12521e4c35a8cc0a7ef17ec571948f21a642d4141842d0f261e243dd804704ba1fe43fb8b6d16c61fec7bd894302123d9a815d02b0aa143e65088ae7144d0f3651b8a6d14423d4486743599ece18c4061804121f104769fb835914aa29cc54c8a4314320ba41e69501023a491c5495501953229fc76e93a2a7ef0d6454c867514aa28649fb962526da2a4c35586a320e1483617a920d150e29b47a8888d14f5483636a949f14a24834526549f8daa3774494877b1bf62fbc6a495472a3a5654328865317fe527caa48a611476570c799549f9bf61dec2158b271ffa190c14781f505d243cc40953ddac8e0bd4a3386a3293e4f7407a8f8b0d46377449489270ef62fbc6a488d921aa5474aca8653163a451447282610c8a552453090f30af9527e53691a514f53e2e5288a4f2c3e293275ed5192a510d6633a827f0cee3af47c58359091e167493a858d0826144ca4dc4cb00da177490c85ce9f173af433a827f1f164fde33a833f0cee58c42479275040e105c14d4f8bac8e0cfc9c7922127ee2a1c5108a7b153e48cc351820f1a2e3e2c47580c319ca34429fbc6770b520cfc6ee8929124e24ac5f78d4911b223b43288653088208a459880f527ee526c5098f671429526e07a82db1a2e1c34350852101e2127409d830f0e7a002427984a72bc63d9caf853f794ea3d9c5405221a71e10241079220a71f294452e8a0f14ae17ec16d86a31c8948869108a21143637743518cf0a443488491952478d46277a919ca9f0d46345c83b8644a4430ef46ee892b125e23b43c08d1725961a8c5014ebd8cea0474b12835986b2297450794b114710d661f1835924421b5475e89e7147d488616d8975136a292ca54948306fe0e04416882b11da) (ReplayFast.packedGroup 6 0x29dc5418a3315464d7429c8eb085fb1b8c129c23b0ca5056e7c19480818b09fc062815b06b2123c74b961b0b421c94b1296150e7a094c52789f705fa2932129c0c52c6e056c13f848f06b23a5cb0d96252c2a2b8c39e8f8b0b4239cc7fe961b0e4a16841298a6514020bf6215853103d63b22129c6d51bba24b43c1892b11da24a46a48dfb10561dec14185b517fe594c5fc951d203210ac2988b271aa21124242870d0c02094c17e4ffd94e627ec5b286d503d618cc5f58ddc9f1703140ad848f04fe0d6474b961b0e4a168431e963714f629b42158531141207ac7c580810b9a173c45d80bf1ec53e2e39e8ec9a3c22f8a74bc59d0b1e1ca493a805f09be0ebc252448f84fe0d64247961b0b42593c52789f7144a4fdc5264e4181a210ac5f1448f8b3a163c394927509be0ebc79b92d102860d121acc48f1c823a5c7c58a5514e629fca06936d14ca3b242988539274610ac1a1892906b224b27c5c15b2c6e123c7208e972c4a3e2c36a82f51bba24a46fd8d49230658ac906842b1aa63ff28c1c6d51476279ca4f4ec9ac6e123c7208e970e2a3b248c14e97a3be47bc52a4e4184fe3a5c8eb8e97091e58dc38a8ec923062954528938113ee28e436a85fb1c8249828c1ce7319b64e8c5398a7f26da290c494853917de5182764d62502b5336e36a8ddd125224ac497882b1a9223b43c0939f1d9225744ea899d147e597c1748e3b1e360dfc1c08cdb10253b2636a96509d2f11d42479637018a3794a7b8a0f2962460a247d6372c8209fc247847523ae58dc504815b091e3d4453d8a872c4a20e60f589ed12ea29747a78a4b062a03fc414882f10562db45e688491d3e04dc89383f725964842247d63716a1056eb1b827f271e056c23f834329a1056e9c7812d2c6e09fc0ad83410e5216a424786ab1d2e20e46edca7313bf2a4cb1d8a64907320e4355961713be2a04b1d8a6093bf585c1de85391bb61a8c4ef93dc9d2f58dca7b938f02b60d0413f87290b5258dc096848f1bca20e65288a5726c22932247ca87153226d44f68a9f14da1b342258c590a624f345d78d490bf217f4475936305b60b548d9415bac6e056ca6d86ab091e29544b289a513ba29cc53f940d26da2a4c5218ddd0a720ba44948927125a2fbc41a87831ece15e48288f7d020e04142e7815706c20d9c1bf826304ca1e4c780844d0ed9123e13f9637271e20e4a6d8343091d20e6b1b85b5246220e476485b52c6e47bc41cd231150e29ec54c8a5d12ea26d44f68f511e9e292c51b837d24023e8c38985f90bfa22244228839224e3a5a7b1c58f1ec616528c4c419008211048c4564fac6e37929c7c15b2c9e4e3c2e7964d292e5952b2bc4170c7d5956b2a9614a71f593c0ad938f067e173c2e6964d082e18fc1038310a71f58dc9c786ab2cc63774494882b273e3774494892b246e2fbc29c9656acc729449c089f71472295c2fd8e4119a9595eb2b936d2cc35184521565791da4064b2b565f99f627f2b2bcd4917f200dc3bd8bff17de14e4229845110260ba417782f113ea291465985890d4655fc557539f94de27ec18a8a3ca71f2a1c52e8a091ea2292c174908f06293b2652a8a5127023b221d5d2210e7e066c1d5522189ca1b1a0adc0c52c6e09fcb27815b06864e7c23f9221271d4e7e1a1873d15c61ca4186830f044604fc8c35221a4421aac6ee8929274a4e7c53f8a430a720ba4409539f86864884247d657091d48861a196572c81056eb2780c50e7a2b8cb1b827f02b64e7ca6d86ab2442597652a965b9472279c5075221a9b61aac7398ddd125e1e049d292212cb328049658a18a44337744968783124e23644948d4910560bd4141922103d618cc298965397f211042c6859d299d48863bd89f51282260450182e913ce1a8c58e88132ca619120adc73d0bbe1c540ad965b271e1aacb2c9220acb70cfc1878d3b01dd59667398ddd1252249c4158d4911b2594453f895d13aa26745408a3f13fa194c5fc86a323160ba411c832301f603dc11d90bd09fe100c55856519bba24b43c189291a922fbc29c85fb1ece24f4759862d0af2095429481eb140227d4ae0d5c10ca5488653789fb14ea17ec56b8cd482b72b8c1418a8714f62a6452e8975136a27b45048a9f1ea2591c351815b14960cfc910415b82b617f4491550d8b3a163ca86858cac83590453d564fac6e5342b20ca8715323d444468a6cac2f29cc53d961717f558f69d28a7aac771a8c8d256378eb60312af8d5f114553f467e88bc9117158be3e681669c87390c53754aba22a246ca5589208f6f15143db562b8daa58f2764ca570bf63b22af0c3b7062a568641588492596287a74bcd3d1e9a0fd40658e9691230df417188909d2f059c16a8e96aa8b20aca418a14aa7f036c18754fb85c6204aa50ca3f271b0e0c47f8a14a3af16a48eb525989461294846851b1f671d743ac4fab876e27d25b3d44d14de28f44fd8fb30ed72f2418ac2e90ed503160628a5b152e29e418a8b67146a0cfc1a18a49143e281c1db8e31ac564b2a5b3ca5b06fa2d9c503834127912d9e1be82e316cd0c560628a7914b609fc39491f5140e3eac18a92591c62292218ac0c504fe1ca453c91f5140e3eac0f58d592ca229ac90d853108564a2c3198be3116a030c3bd8315041e2c9a92cc3b705d22a5c0f589e912e22a14b1d853915e2)) (q (ReplayFast.packedGroup 6 0x7ac2528cdb8a4218ca60fc383084a32cc8f68aae934733942a943e3948a248c5014359818a17bc0db835914e629fc52a8a2f0a720f8c4d38a991c0e39d4494892717de3d9c07a8ba92892290a1f1ca7314aa03142f78a7f2826404a1acc0c50bde06dc1ac8a51144a4e0452783e31346269c52e8e070daa2ea407a8ed51ecd268e06285ef0c2e186492e83dd175203d42be875b112e296c5cc962517150f8e5288a4f139225449c080c50bde28e41f18a5d0daa0f0c3a6892917de35247b3857908a657021f1ca39018a17bc30b861924ba0aa4507875b07c50fe6351840a87c7293c52889c912a24e044c88a5b21461dec6728bef177257ac7998579042602a4ad24359836e0d641f180c507f2269c7038de520be082c125483981ea307c49443e3836e0d641fc80c50bde0f8c5438a3f29e6551449443e3836e03141ac83f9246a39cc2f78d3707c6527c41c83430c7a18ec49b80db134520e629c8cdb10722822a4fd4db23c2491c4f38a44a46b14e42f78a3724623a9491a43f98eb60fe2a44c6a30d9a14e46e98d1708a223ac478877b10261e0c668864505e23df416b5461960a2b6a1fcc0c50c32185c2f783f928c22a1451a91ff0a720f7482f8ba9045203d42be889b15fe2b6cb128a9ca8c303142f786170c320fe4a308a2b2c4a1ac4b1c5461818a17bca09c539174e246c48f8ce517de204c3c18bab1a2a344480a8f5705e20bbc7be862d15b207ac362c7ad01a90fe61fc8a8513d226c48ff8a490a720aa450f82db290620b4417882b174a2bfc40b8849168a23f464d86c4a82336346a843f9a9421ac46d883831132246c48f892123da009421687830f020fe2101c20304950d6606281b714520d644d38e0714f60ef42f79265282208a482f541194f60ef42f7923f892649921acc3592841102e68b88cb1aa50d6635895052c4a5222182d18b19a212c20dbc30514ee296420582f506b217bc5d982a914b20df41718a830a722a544d689e512da0bd4b01881510221de441b8b7d102e22fc2298f33279a2abc1dd81b727a13ac60b881aa860b102c1828a7f14e614e452a85ef247e3ac454c523f94fe295453985391d0a404e3ad8a969ab7003c0099410860b102c2f782f5060a404c528938128b229746ad8317149e296c52885ef1a6e48fa6adc6d5139225446ad8a3907864984494882b17de456c19083230af208ec11c9412a8b31d6c52d501385ea37942059459060a404ca3054818eb62a12a31c6cd2c754f2651d88ff1421404e17a93c90eb6404a8fac00f0026004445350138682404c8fa8728a7930df43ad93c8a8c3102c18294590eb62a144488a06a8b317bca2c8a7b077a39d449787811fc2284aa2cc30528431d6c53c5411802223da75fcd790602085c75f53f78d9a29d25eec37d14260d945ee891298cb0df41718c65122627c2182c5ef060a294452790b5072627244c886b10e62246c3bd8ce526ab3decaba43058bde4fdc17182f51d0a14e429f89d528b2267448f86b1060a4d543c1956aa7ef0bd4a4653f189d60b729eec54308a21de29e6ce9f21421e449dfc0d30aa5428635a90a08817031452c82f50815428e35890a2a6f31d049bc52e582424b92446c5391119060e00a8182a73f0054a3153098bb24c229c7c615277d45ce04c91729e4b0f7479252ab83ae4aaa9b6c63b27e14d8e29d85c08a4f0b9c29353498646041c082934891f3435447c4f2faa563cba034cbab00d14ace0f4910c838b43540e248fd98da23f2740c7111d01065e9bd81969b2f00946cb4d0b9a16158a34ac69500e1490e0bd92429db714e476d4e0b8b52382a817c0392ac92ede171902e83074acc0c1460b8c162eda61cc45318714d862ec9510a1e7008c8795309a8423fda8b9c01f22e54ba690792e8a557023498451f38c3647ca6d1c06f1b4549de2b094a4a4bf004492f52118c2649da8e4c2e32391149e29f8526a14b0d34852520d8bb656028f7c33d2ac547863269646a3bf52f457a495b92b602028ebc1d7282139ce1a68e72a287134ca8a44c38122130a5bcc4d32285103e2078b78a3071e446438aaf046e2b62742c2e31d0943d66438f3f15b217f4a0e50458c520fea7fec289051e328c314870e9fb70eec0f190f49f171c5c4828bd71912243c3c08f3112162bfc5e982e306fa2c1c06980cb133a27544ae8ec9089f4aacaba82170d663cfc64386d7089e2b627a6c09901360ff274bc71b121e1e044858aff120a0df44cc89d112b229cc53a8d8515b6114c822440b818a29dc5418a3305c60df474b840b01a63d32795c5fd223508de36c82370ca5102e33d85b506fa0b8c53b8a830a722a544f289ad12da102c06583011042206c4118bd715e62bfc3fd8b7d108e2d142aa8f311e56191435a8ec91e813cae10f86412afe3d02205c37d0a72102c410881b10462f5c5798aff0ff62df44239575168a3a7c79886b5190e1e6c764c6d91a12194a205c37d05c614e41808b6f043e085cabc840b0d663f6a205c37d190e1e4443a8ad908a2102c4248f31096a234c32b86511a121f7636b8aae896b205c3ee85790bf212d2205c45117de35242058b4509693a5e0628a77150614e451982e315363e8c40d88bf06fa0c0479580cb107f27944d686a32ae91b8e06585391d3e4aac10b957900ba321c43e883e891f0f14373874c86b3) (ReplayFast.packedGroup 6 0x2b6402382e71aa901a624795150d0e25944d28a990bf642d450c82db00d20f3c45a88eb1286414465486dd0db6532a1e7c21d0ef62c9a034ca1905b6087454c85fb216a27744d289650a7201a442488b520a2250c36e86db2996191445f88c711921fec5be8bcd1002209412e9545008e03441e781411e8155164ee89a512ca1e143c3879b0f22078c1c782b4a9971ad437f95311e01250e49488eb05b617ec4a1874d0e1a345c1e294bd8d6a2422034c2db043a14e43bd8ce51812207c5f78f1500d209742bc80cb01a2011c3c388d10802191a4e3c74d07de1c32343c48f0a7254541cc8715023a303463986870bf61b5485a8d37138e1d9e45a8eb320091a1e3b384750d0d31ce5d58b7717fd271e3bd8c0917fe271c61bd0171379271e6a48bf704522fbc7b380f5105614e42fd86d51ba611442298c0d2a8a271ca5e8a0d13e20d0419b49c785b6271a343c539181a0d342da897513da288416d89c7109222d44758687186e17e42fe8c730db22abca6586b30d6a1bfcaaed5170f21532e16d853919ba362c45f88c70c5220445be83fd05f23442639c2db20f21c34350862907fa0fec1bd83b50e7e38d4abe8ae2986f0b6c4e388b5043a14e460690b5186e1b6436b8c7319ba3c5485086ff0f22532c3184c73917e23243fd88010af2193c12b4c37a16a0b6c4e388eb043a14e460690791e361c346e986b50a5211443c88c870f0e30dc3fc8897119a12a412e8f33155e03f40234c3790aa418c63949c7843a14e4606877b19ca302440f8f1500d24f3412e80d1186d1d9e29c8c0d12ea27b45368d37263217e42fe886b10d22f4c5b68b29279a1d9c4e38c2ea633112c6f04bfb97a62db49e64687925223ac29c8c0d23c2406434385fb19aa42d44b490048d0f23ac8f090191e36236c29c8c0d12ea2a7c3518686891f54545378a7312b227444cc8a7b0bf61b545fd847514264ac416d90790d6a54dc42488eb12521c344a1848f121207a498c55378daa41e435a86b305b61dec6048d490c8e12a45fc953720061004217885710be1e6c56c805d078e0b9c1c892d2a0f341e466e554585c20f0c9a455158eb60e627e3c1eb1e5624240678fc71a21544607f85390ef637b45f78d490c86009c68d86bd0ca6109406395aea97b33946f6881f1b654a166c587070d9a286a637c2d50e11303601b8033006a42621ccc715023a0e645178a2b145228d482d8a37181a523c92194f71f6130364a48989138228c49fa9047250a0e321ccc75f0e2a04741a685b507322a1454b8a7912e226c44f485392a0a2a749d594bd0d9a236c4758f1b0d0f1c2438382d905aa14a463785fd216a374c3cb805d08a2202c43e84b10d0e099c15980030ca63034aba4c6f8a521b3429c8aaf1212201443b80d3216a4efc637914311121a1c59482b315b55416921948f23fe53de1ed8f82a97b1dec54e9023143d523ea47817b22bd3e0e0bc8b2d293d0e6680986b11f060e62a4fc08d0c324dc4adc4f838d621dec66e8a1517de33943bd8539277e3dec80a8f82a6e3131c9b8548f8c76562a921c61722e213143768abd0baa486cb00923586de1a7a901c6510ca64534229957b10ad453e1ec9584a29b30bc3288f1b08a210ba809c6b11572246c83e8a12a00b14e46e98453116a23ac4949051091e250c3cd9005190d3e0e1c986b1229a55d449087811e993a9e1708f82998b480c19d4c1f903e3afa562c2e1229d21c64388ab6911b02340bc85cf0baa138c736921b0bda0ddc0d39243111a132c00c827c911b131c13c80868b8b557453d435985d23a9a08ec359023a1d82286c1eb062a331401341b78b8a2b8c39c9446823b0d640db8a3314ee307c5508a83158a17bc08e9235293e0cf4809804b06b216bc08e81b714662a545418a77111a29a4286808123fa11cc28985cc8a1b012c39e850d062659342ea84c51d711436107948f0c7610648fe850d0949404e50e8a9514ee2a6c36694630d4629a468b89bb11e210643c19012a93f0d6453b8a83036e28cc2f7923514b2527ca5e94f729424dec2e754f795c61cf418682232c4552f631e8936a93f2a0c2fe85f914ee14e454a89ad13ca25b42da8a9b0d9a1a8c4dd8425143a522468b880f11d60bc46a48ef115b5522635186cd15e62374abf8f69060948d629c91ed94b2291c17487131be656ac50e4ac586b206dc5198a7714b22a544d689e512da2a0c69b8a6923da291c91a8ac50eaa185c5d986751c4a0cf42d7804b1d7318ec6b091fc9c4b0cd47e0863b05352b160db8359152a29645198a77183e2a84541896d13ca26b48f68a47246a34dc5348539023a522419e8a050b5e012c0f58e2505e20bbc29c8eb90c5a345445a841917de2b142504e25902a1de43c184411c4952265238a77293e5222a52c63d0449528631e9444a93f296417782f1135a25b453b8eb92c96002439e95de9d7314e44448b6d0ff622cc79985791e5618b422881eb1d71522629c88150ef2205c3c184411e6603d419b833505960f7c7868eed1cc548d653b8a8313ca26b454d9489143947b629c82e9102a203c9ee877916fa205c3c18af315fe114c74f8f331efa041c0828b052306194c35a86d90c8a085484a4c1f836e0d6453b8a5915062a544d689e512da504c5d385f90bfa246c67296031a2a0bc41778c1ea0270cf450285af0096)))) (q (q (q (ReplayFast.packedGroup 6 0x2912159c7090e0e0b6427b84b110fa20341598b2303fe0ca29cdcae30b8e1cf41368376a71f290ca318a3aa6b32a645369463153d40fe511916913e938deabc903f2af238dca5c5229948a545450651439aa228ea5f1c58d0b1e104c364d0550ba9171603485c50c7a18ec30694b52a7605ec5898ba10c2a4d64007916104ee33248bd839d097e1b2434f45c580d22f8c8a185c4a3f716344e985cc97c73fb45f142a5854a0eca5f1c069228628d4a5991a9140e03440f58be314d618ec31e859d296a54349c783d32a7546a67bf811906823b9c308940f230d450e44e817b1f8e2e841bb95391c11227631e863b1cfa00f444388bb113a022c01d8089010e4d2c392833728712f8e215853117c53f1e39e92bf097e46ba681cbe5066d31ce01d803d066d30362d08f7f023218441f98590971b46dc1b84ae5876a340a36fca2123f6282221ecae51a2101a638a811d0b6a01a417a843d14de29fc36f8b8d15021d6c9d595ef150a569c418891b123a226429785290ef623b446e84251772345c4628e6f163a12c40fb960a971b523c3ad92432af6527c97546df8ebe10f453f956f15021b7c5438715023a01a491b86a307420cfc186820f0c8a22fc46b957d163a0ed412f918c96773394409855105da0bac5c645df8962450c59d443daa0a177c3ad93ab087a29cc53a8a7914262bae3668967a352345a21ed50500d2177c3ad93ab0b6a14e4575843d03e630344b289a513ba2a4c5218a19152e4e6c66f84252452247448f82ed11da1e0c3b68d171e561b4c4b34c0da75631cc1a18c0d1f8d31ceab2853918e60dec186830f041e030c5dc8b770aa531ceab295630e6e030c48d83110ef6027a21ecaeb0a72541403485df0eb64eac2da843d06863f1c6068965134a27745218a97285a0e541cb842d084a321c91482ed05d62b62606d5650a72303463995230d9a337c40e8831123a247c212809d0a525224ac0c7831e55548e29c8c0d1406278450d8a45072a0e5c6de840b214617e42fe86d90ef6548c5575565953a56045244fc79f8e2a4c50c8a971402337c16d94b7a2ae32c27e3d3ab296e109429c8c0d1f8e1cdc48d891d123e24845f78d4911da1e0c3c08b452a221b3480c8f2b29115446afa88a89f8f2a743668fc6887b2bac29c95050e2a047403485df0eb64eac49b80c32ac60dec186820f0d2a46dc112897706e201bc90d81792c9a0f64a35801308e60b74a888039087a16a424e5563aac614e4ab2855311123394594891b0e6e2a749db8a1eab031b342058a1e95d71c5408e80690bbe0cfc8e9820b00d21c5408e85df07ae2ea407a833f23a624dc12580c3059a4b642f78aeaaa230c3c06185531112223c5948af317723dc27e3c539181a31cc4f48a49140e07ac247951105aa0b6445a8fc70c6533c61b696570ba530f6176876c8bbf1d7c61e95050e2a047403483a12b02177c8da8cf10d42569654c8a4b1442478420545df802a177c5718223290d33c661e80690e2a04741d09505002a46d43508bc7290e083c102918d076a33c4ad25581987a01a438a811d07420cfc4c94c3d987a1d7a185c30b06ed30f6a828715023a01a41d08d3b0c7e10544bb817902e6521c8db8225231a01bc1da95852b020fa404882dd187a24dc0618d1111122d8c59495a515322a7c52593b7144156962fd9578987b561429c834300be1c9439193670946587cb2086ab13ce30f45085581aa0a1c5408e80691a760e844bb8173290e46dc8c683b52b0a083ca4b80c32b01561653d8a75248e284aac0cd111112223c579957d1b062a7aabecb6329e155e6355874c92ef10fc1bb806f00d646dc4bb4b1382f6382458985d4977b14e45de55058e2a0474ab7948f0c761d6ca8292432af6527c436800f0d62356c8f5887f108600bc29c9578aaf7523c00893a71f0555e6b1a8886aadf1c5408e80690c7618f4306875e8d2b46dc11282a1199118361d086952ade4b3c01e8089010e00ec306469595c646d435f86948b8b171453954b3a9662a92589c4bf22f51b263649601162555ae30c95b8aacb1ab452455638d5a2a5aaa2cd171421545e29c8dbca6ef4ddc0bd8e7b087e0c24060551585b63912a89c2e11025532e2fc85fd0eee21f45bc8682a387523c8b88f8323d521b6786920f10da438a828c38f12114016844827c9aab3ed450f4ad5872630624e3c3bf05aa0fea4a1c53112761c3210cc785190e011c10c825c8d0f11443284601933227444ac8a5f16ca32a449d81e30bfa18c22c4ca3d0926470a247c7091aca0ff2034d51500d227044c48949145e28ac5148a370a723dd42fd8dd3091e22d47be9004891f11442298539129227045f78d491ece2fdc07a8229160a288c19b8a0b12d6548480185892a050f3e2fd85391ba61144229877b19ca2fbc6a490a11e2a4f349df8f672a42400c3c98aaf02061db21ccc1e70c5901a6247951500d225744ea899d14fe2a1c36a83990a62469435986b5079e22d4475870d0d0e18042ff951712751a1e49488eb116a271c31843cf88562b521ccc06914fe545454386d5091e0e6438a811d079e212447589292b86285416d870d0c761a1c1da90450e991a1e967934d15c612fc31e91af00350f3e53f8a870daa26744ea895d0ef6302440f8d492142285410e82db1e2a400c323825d084a544c3c88c870f0e) (ReplayFast.packedGroup 6 0x33c466692d70b420b844ef91f11425277e79a89de88cf01a41978613018a1d6c6069243061620349d5872128161b24a8a8ccd13a6119c1a189930baa0daca3f4ccd8c26502c2c7844108ce03d4a3f83b51f0633345178df5152d3e0e53c8df51451333666692d723420b849478a66999b29aca318a9c981b01a41978613018a1d6c446830b2c2a01941ec948f1c5a4eac36582c91bb636b42f684e3199a110432888cd1a9223aca8491a7234a29e2446c08f15f60f6c7c195ce861701a41978613018a1d6c96c8c0d0d960c2c91f888d2a32490c28b93ab25ae1734736942d072641b412f8b18aa33184c96c91f907e6474c392940a911b023c44655158c26502c364858f08ce560aa82ca2f146e416c51a54d994960b84a8054c192d226a44f08adca8eb00fc01d8594a34b46945354d0382320d046818ee6a7fb35344db52958c7a00fc0bd8b130c2a4a5400780c106124f56aa98376a537105c20a8ccca3532994b0c8a1113ce28ea185d1a9067e1024a4b91b72c9a0c2a91fca79140e51d451a8a1f14d638c6388800a9c23044c2c84cf194f229ac2159372999b4f542ea4be386f65552593ca0722d228d24efc9f92536280a44ec58d0b1e2f8c2308cf08d9316342c789d30d910cbe197889d13be2c9c52e8f4f1532292c5108e3114112c9e44e89df009601a419780c50c2a18442f78d392a3224a4495892d125e1dec4158dfb11da1e0c3c08e110daa48fcb2d83bd24ca33342208b27299e16742c89229024649bc00a8723126d2c9e78d85311e1e10ac593828b090a18c41279172a453128c25084e705b93846a06965893bf227419780690b42277c52e8b511532292c51094a929b6520c16d823306f618f44168ba515fe195c12b863b0882083ca1d831293bf4ff403485a1113a0cbc06285ef2a320d0c39482f51a7224bc3c0892711b224a46a4882b0ef6384436a965b247e0ef45fc9265006e277cafb86a3163a491c914864511ca0984879835893bf18f44ef523fa84a48fa708d40d1432290c52a82db1d960fec07a81db1c21277e4ef8bf8a7fb01a42d0832f27fa2d441a194b4a7fb227419780c50bde536469c52df8c8a191c35084191d793f9646c86a3163a191413090f310a9383e64f8a2893bf11042c881130c7600ea44ec32f018a17bc034889d27fa16744ef82a91c1e3f9419f8409273e525c10392de9fcb2d443559021125624b449788ed0f061e046f289511322283c4fb82db1a2e4b2c0f583990e1a31dc1e389089c1f167408c834108fe383c7f253fd913a01a419780c50c2a18442f794c10b42161c9fe8bdd97ba2cc2a60c04f113a0cbc06285ef00d23f949fe833f296b19dc39453fda7fa2a6453d8a21141229b451b91e1008607ac0688fb5245f23cc3e58138a3df29347da8a0e9fcb47bc08c8341273e4e125eecbe517512276197962516a25304391832f00d23f942ce80c52c4a277ca5a889d14522f74527489d80d23f942ce832f018a277ca5a9625009617bc91786d51bca27dc0f5889d002e47f422086511f2e234aa60c069273e2272a5ac59d02320d042c88337273e1174121803c9fcb0cbc06285ef00d2589433b8fe51bca52ce5268a0f19d627da917d40d140228bc7a98a54865f0cbc3af4cf1a0aa17162ea922f0b9d122654e8a352642287a197c5c500d234ec19785a10b3a33c43558ddb29662034b1e89e70912518c50854b38b8a01a469d832f0b3a33c43558ddb0b4252d4a5985ef0c22161c9d2876504520ceca0783d3298218faa59c6ab2966376aa5ad58529ae0ed41d094972c9a0dcaa59c6ab00d212243519463294e284447593210ef6289c322820f2c6112265338a0314363b7c21584891f69529e35194632a894d66afa8edf0c6133c69ac8a7a901b0ca451e43f9abea3b7c319432f8b8a01a4406832f19e217bc30a81230b2211041fc92338d5638dc494892b1d13352447686511c8352245494cf18b1e2f8c82a81230baa173c047922e865f20342e285e900d239044ef83d31d12162c1978a9914422a7c8f09321246628dc1079546865f01a44ef85ef00960cbc6788723280d50b6518907914353a26744820b0675501e250841123f933c61e9833304520b148c6837106f61aac6788765145e48e69908a1899e31aac54995f50ca6583c454432f8d5601a44ef83d30c2217bc33b83f30e5216449cd832f274a1d1449388d924721cfc1d181ef05a2083467852398d421cec91c53a594ce280c6758a1aa71f367c7da4e418b1a105473e820b041a3904230940f29d20dc414e81ee9c83163c33b91fb0e521cf4196837093bf184430a940692ef28c453395f514063b7c720480d8b8a01a44068a7b23524e92406c5c500d246a44ef880d12ee0fe654c8a4b14422a7c8f083f892ef17bc8d494a7285a0e849c7830d12ee08942e382a32369529e1a1942ca9132864a1cc6a31a2d50b63558d7b1c6e249c732894f125e1e041e1952b125623b4494881f0ef61a8caa48d170c8a190c1708f29130a24d2732ca9313ce286a406c58d08ba39f4732880d271f0e844c94e65868620364068a371532288454f91e126412036355880d1af7288c52293211419277e33b93590e521aac1a18329078620342f78e37125220ac6a489df294e19446bd8c9e901b0f0c2c780f5101a327cad98326901b1aac7324329a71e)) (q (ReplayFast.packedGroup 6 0x294451c8a0f149a340c4fb5097a22a5622666cccd1942425a666cb6b199a2a0284bca3b08162842465c8cb1f692f261918bc925f5340e6818711212d4506a518a549f07466c0784def8d8603c25cfc617173d340e225823301fe45046714ce79bde24da5dec4c724391bee01f803d011219bc31a86fa879b01a407983cd0c320f6c99e863912ef05e41ed949a879b03cc03483cd062e0f5c31c8bbd002e05ec4bb83730c2e21b43ad92dd291e0cfc6814bbd81e60f3418b806926e23e0c30b886d0e464b721e6c0f300d20f342f786130c2e2ef4338863927b2005c0bd800f0d2a4f54a47837b0eb61c8c68183110186036ca0594d319ce4e929ecc0f3079a01a45de86710c2e4a3c9ec540b9426297c67589faa6d74eaca0a914526d6284410e8a26a7b3004c6ad91f51f5214c431a88ad27371a8c8a29377a0ee362a5dec0f3079a185c30985ef00d218e49b8801702f6003c9ea86f307b2523c1bd8c0b21121d6c1628d030cde110423692c726ee2ef453a8a7906ca2f6442352c7868624625dec17b025203040618bbd19ce2a1450f8a49140e0b6c65888951cfd2ef65de8a8099cf339c48d892119ca1e0468892c6a6e303cc1e6861700d24b5e947929b8ea24a9a947c63701110f360348977079a18e47c141a1834207b27c1c0690ce225dc0798e6d0c6e414ca8088f70116229c3ad801b085647fc29c881c9e7358ec456497780d203cc736801502f62bd400785d5098a12dc3ad89769cdb0f6492943cd879a18e40344389943e0e2453545358e5a2ab44908a11273a27e21e6c0690c6e18d4829803f007a00e447b808b0cde1b2cb1d88a7253614d424f84e905b903ce03483cd0c7218d4079817903ae526a681ce6b1cda53b2198c4650b3a501c2c887290286012a079c069079a03cc3388661251e0cc4681861129aa495a681c0f3066201a431a8671251e05ec31c83cd134e40141da866124ce1c8c19b811126e2561479c858501a2502c518458593f24af4501433180d203cc338928f02f618d431c83cd0b0a269c9ea837b00d219c4947865f0c6a0f342f783310742340c1da95850e42164407a811325ae56149cd8f831ee54e6e6bd874d274a24a4a058de99056327a681c0690ce24a3c605825f02f6422432f8635079a17bc68191af094e1c842c881131bd229ec96bd4d9146d37a66f48f7325de3e0e9d292d705c254ea6f4cd7b274a0f0c3a395070d19340e5718e6c8b0b0fa48024331a7563e0a079c0690c6a18e431b83cd0bde0cc422086670a3200fc953862702f611942c5858527aa0304394837b01860c240d2875f273603cc8d78d03094e37a412f8c0b076a4f6451b8a9f144252fe35190dca7b304ac49493d9297e3dca9ecc12b125237ec921892711b21a0ca5f95949bd34f647b994bf11d624a40958a9f14da37a451054bf8ef6207c6fd830127ce490a9ecd4d727b22a7cb1d8a6ca7b304ac49489271bf623643469242866301a431a86390c6e0f34a5f80910c22143c28e808b02f64f64802853507d21a543af873d066152fea5f8be52a8a19baa5fd4bf254e19bc04482c5181552fea5f82c918160222a4dc08d200936666cc8744a6e33d449b85243a48629d27c1cf8329361cba802d00506f1526e48d89150ef62d8c0958a7b153e50b68a28a6c91732a1c51b8a4b117228229b5cc9928593e0e5528f8314914d7e3678a669f070f0c7c14cf382f633cc57a444d889a2b62735c06d1cd50f36034936b012218dc31c8635011605ec57a85d509c60f344bbd21b0bda09f40d48cc8879b4dac03486390c6e022c0bd85d50a26145c26f84a715ea14d427186350122023ca7283b515c64afc664829507d24bdc19886710cc21c8c93383370222526c79c9585079a3dcc0688a03248e27c21e6c9770d4654e2198c3b50cde0cc419580c1061a4a04ac280c3079a3ce6ac2935f0a723ce4ae1535fab0a154c444888f16c62bcca8c842b0c861a8c9af554784e20dda679d5b719e5551616786faaa771b3c6bd55398d06541c3a3552388c64a02931ca49143e498c51a551994c23354533551580260044a3a55018c6e18e4a3a54e580d24dac31b8639011605eca708af521122b8aa16cf3b14cd502e5148a271ee658ea9b8ca7b14da28dc510800b14114dae3af80690c6e18e431a93710bba4dac16e8cf3251e00fc940537180d218d431c863715ea17349eb928f007e137c94052ef8d9e29d296bc6cf2a014a6e57a85cd27ae00fc01c84df093d4a3e31c863720a622ec47b92bd114d490e6f08a66a34b332c7d451a191d6246c68b8cdf1435330e9d58cc30e6d44ce68b8a1a9f072a9450f924715393d8e25d84f29e6b28d483c8a1e9d4b0b847524e8992363a2448e4df5945e38fc5494cf18676110c1bc4ccda34e2332616caf504ea09b4a72808892cf2a7c8998a3688cf1aac616430b85c24542062c08d011e4dc2034c069065e184c062830b0b3a502c2c7844108c21d6c905888d241e0f64a478e2d0d9647e4936920927560dec2338ccd14322a5c4b38a92999b19444668b990e6e5592606ca4925de28324efc72902861292233cd0323a6012c3918f36861701a41978613018a1d6c185888d181a490c69d846713be4764091929b16ae3d8ca3a851b0baa081c716836b2c9a0c4a4efc069065e184c062830b0eb63034921880d2756) (ReplayFast.packedGroup 6 0x474c1059166871314dc3ad83eb111a296c5428a6b152e112c026882f2c4a0e241be8a3487d71d6c1f58537809a14dc31e875b11f220bc4bf8725067e089c1d68b9f0bde185c30c893326de4a942eb863b233a2c4c2b4800f018602ec9d086a1277a2f268e48ab72992283a5cfc04d067e18f41138725105e2e4c31d93ec972737ac3ad804d11f20eb42b48fbf0baa1a5c348869d0eb20a9c1ee80a292ff14dc417804d0c7a1d6c47c86770e5225fc2f787552c4a2e4c7ff855b0ba6110c8c34b93875a089c31d8b13230e0ccc07a80bb0ad64a9468786a10e5a246c48f878327f62fbc40f94a32c92160422590f892ff01343ad853711f220bc33b87290c7a25fcb128ff900de0b7c31d84711cc62c4c8c3927502361a5caf3920e9627221c4518983110925fe9f6855b010120be417804c91f30c5c1eb948f0c7a45c468142b38a620aca29bc04d0a6e20be2d38341296914de3ad82cd0a6e4eac55b891b123a41f44768a111432380c50d42cd809a0cfc69d882f04160b3244ec6170c32004a166c24b059a45ac8c3899f0eb120be19f8b3120ca0cca026c75b105e01349c3888da91e18f46b788f923fd0fae5358a971ee22a746a486cd11d63552026c82f0eb601343098599164a4184446844116260fac44e924b08ba4c9490793ab29ba0f6413a8e2d06e21b2c1bd8e890e6d0fae417804d0c262c943ad888d162616643648aa720c20fac5dd80c312fd2c4ea47863d11f2483a4bfd3ab12fe290c517830b87260c2a4bfc97f23562bae1c98ab705c23fc24bfca3b14462914298839317910fae20693ec8567362c50c404d809a20bc3ad82b3291e18f46b783eb173e0e4c47c886d0d620b848d243eb8eb620bc02682b30c7a35bca478aa70c762c4c43691eb001e1ac497590ab1f5200bc43f884301fe08cc2058aeb064e1b6419283c10e220bac1768cca8567168c1a685b527560fac55382b3172628ba159c8ff0566286c8f88a3085671b342058a0b05660e4c170897e91ff35ec3668a4487d734ec36185a311fe4c4c0788e0c8567190c5e988e915e6247445f8ac911ae2ca43668e3f1556361456d8e6f0e123c6c58e9019145625241f5845108a62c1415948ffa75623fc4b289a514022a4c5218a1903d60b6c8d3884711d20ad44e38c9b20ea1c3c4cdc395121123fe47f804b0b46266c31f84150822265c25085630a421c8c2eb9285230a23ac1078ce38ef62ee24cdc04b03e6081c67189f1142a286c0f580ff234e1f0c46688e90266361494280c3088214844cd874e99c708cc20586d90d9a25a44d489e114062a0407f8aeb064a0c9c38882ed0782332e84a909895d720ac85148ff941a2bac52248f98c2e13142ea863b2ad901363ad882f009a2a9c47f863d173e0e4c2d3812d199a23e48e18a190d620ed486e48f985c20e4c84286b111f2332c50848f98a62112c3588ce3194226144de86d70db223e48614b9f8c762e7a6fac00f002600e20d1c1ed033e068a6b7c08f293d338e1708ce3043a589a47fcaa70b4e4eac29b839311fe2a4c6b78a4291ff2a9c29b88ff05c20e4c9d59085199628448ea8a1a9adf0b84555897f9ade25fa47cc6b10a62078c0f48dd50f120114241886b10d237ec5e98ac911d6428487488f8973f523cab588a31f6205ec5cf4d03a93e21b260fc531116618ca5e4c6cd1c4125ce10b87b691ff28ec4b98a3e809b20bc3ad804d11fe333460f8a0114fe28bc8e181eb01fe0b841da8bc8983f1d6c60f92d500de0b7c60f8d0313e228545088a0b03d603fc35882e1179232841da8e3c9a0718f4a47863b2ad611c473192eb2156340c8fa4ccd9476288c50685310d6241f48e04c1fa91e185c30c886d25d642ac8fa8d031f512e4e50c94c91be90136026882f0eb623fca47863d0c7655ac5898b9323d52c4e30b8b1301152e4e43692eb27b247d247fc75b275623fc5008a1914fe299452181eb05b6010c07f8ca916b204da47fd3ab11fe1b3466648ff940629145408a671a06286a417c82f0a9a1d6c0968aa7280223fc5c9482f905e09fc3ad8c1f164a58a407a92751e6e296c5248a0705d20edcad083229e6f137c02592411e6d307e3ad8c1f2513296c5248a072bc22a1260fcc1f26e14966aec925c9f2f573c69d921d287e4c4a6f5d4ef254a55ca60fc5a3105e09fc3ad804b1bd6496426f85cd0bae0b743ae9170905f1d6c4178c1f154e4fe260fcaa7025a1534a0088ffa46248941c18f97076e4e2447f86b1157225144c2931b2956246c058877b1026307c20286429f2f260c5064e7f81ba15a260fc383238a25fc98d891b0316307a553c5a7232203a41a192890b4e0d0c55380f10e5125cea0491d5148920be3ad85ef0c2625cc52d8a49140e2a140f583151f2e20ba4b9c6b12792294452a8a3913ee283c119872d12362e645f789731cfd4f261c193c9140227d447f89f0a79307ac7cc9114a6e353943589371222a0e0c48d891d279220ac476853128a6362c73c83151419535652d8a49076e535290ac76b242937ae9d58deb270f4eacab28a969bd737ac9c394e59402286453f8a5514861dac8e353878d9a4e1c2058a0f13e236dc88a54d99b5618c2a6aca5b1492281c51a8fd11509425e84b90e5a462246c490881f0f02439490b4b21889614c459054159ffe466c34f53d99f52071c68190aaa6e3))) (q (q (ReplayFast.packedGroup 6 0xe7422f8177001e068c37992cd24a60ed45f2866f0916053444c876b94922a1450f8a5b0ed6281a22fc5a30ce218e422f493f9f5627da286c01b009a19c43ad93ab0502249430b86190ea24a9c19c84310a1a175e31c80888a1b168c338892527560ce493b85670b8e10642868c111132287c54e8a5b146a157e4898b692045143620c93ab018203d473d92c70a1a292452d83b7172514369e5891b0ef6207c415850d12c628e2286d23106460edc260d3c70c910ce62d185630ad2175c06182dd094a017c9688147212e5352140c01b0b460134338863905020ce473684c10de24aa496c8248898333cc22fc45f086200e401f922888bf158c2eb902f05ba117c24d43398502013431c801b0b4619c430b86190eaa1d44953928f02f653149a185628037013400d8613164a41842358469067218d41ced27509961714036921886730134309906108d211ac2cc8639050233cc73e401b809a18d400d42818c6a013200dc01b05020ce47ff8cca86730a040268b9f00360a04391804d0c723ffc30b93c3059a46bc3a88637007a19ba166c5d723390a06026863905020b347fb85692756030c19c8aa701ba0e745248a6b143e28d49ba85311b160b8477c88e8873b3334575863711450ce616685691fee006c140804d0c720d14071863720a622844538ab711dd0b36392801a85831d3c1ce829506ed006e00d804d05023ffc16685a70ab6157c9a181570582173431c85ef0eb64eaca698937199a4c6ca5942c180360134166855b0b4e18e416093d6859b1ca43ad8dee8583013431c8fff0ab646bc5ac401b85820b3400d828106723fdc2b1898b0ad24eac2eb80c30a1a2e2c4908781009a0a045e49217127e1302681c7590bb7073c31b85c4898318e431b84c086730b04166801b05020ce42b585cd2b62030c25387590eb61b2c9d585db0a1b29245428a5b0a1a281a2edc5db148a2a0452b850d1405176e8d3918b0f8623749d895ec8673006c02682c10672023416685d90aba176a3b5c76b2595176eacf85da99e31b2c4bfc7071a2e353a2edc6c3014618e44bf4339809a0a0429b95870bb6175c19c45378de23eca19ccda50de6494c16587210cde18dc23642c1859a17bc00d828105823fdc9d594d31716247448f892111da1e0c3c0853705b632a451d91c714990b0602682cd0c72006c160893f0672022431b804c8583013430b86190c7217bc1138b59002e003c236804d0de60a043ad8721075a1b0c33782c505820a9c952856b01864eaca6993a521ca445471f8a2480370b3400d804d0c7233c449f8b5899e30a0473d86190c2e33c40bd800f01824f541ec80e121124592678c04d0c722d6694783398c32185c2f790ab1f5233ac8fa401b85020b34678804d0c720ce449f863720a64a0c994959f114e006c45082db018614c402180ff0d461c3c5ac81348673013431c82810eb61c846818338859b0a042d382cd1316186402790a723250ce63ad8e6d06720f6c3a9931f254d0ce69d583389a07005c0bd95b902522bd42ae80c099e30b340268ff70ac6175c6789185127e18dc31c820f18b623ba678c56901863fdc9d58281262653841da8cf1143e2a745038a3525964d5c8114cf1999a2bac4f98a2714622ade0f591a7183d0b3614085a7154e3fdc9d5804f059a56fc19cc7590d9612248d0877b0e6e23a45cc8ab727e90b360d191928503013431a82cd05023ffc19c8ccba33a175c392936e973f18dc9f643399ffe013431c83170c6e46749f685d70c2e18648d7808910d90a0619f834106721c940268639044e3fdc2b185692626175c7df80bb0502185c30c800f07130f74a0d4281802e1714048828101461b0c9e74339867e0d041eb87251fee158c98994c529c10b3602682cd07120ce47ff9277173e156c9a185cd08861d5419a4b9f8e520e146f74339809a0b341c48b9f0c2e18643aa94af06712e7e0268639259a1d6c36180a312fe539c49f964318e525fe1d68ff911f30a049dd4737aa121c1caa490231a9d0e261eb8639066a4b742219004859b01342d38aa70e521d6c9d586c301e2158c4c585690bae030c06e82cd071217bc4bf93cb123e1e0c5e486659aa2289a29bcd5114210e2696683890eb20f7c1f5d21d278218e4aa14389a59a1bc4332930b1b490b3602683d7298a19743ac404d8eb6013416686131efe1664592811f02420e24925950d27324b94907863d1c5a417c16493ab0d963e5c989906d1e6a10641bd873726d2246a1c4c2cd0c2641842cc804d2c520f5c20a947e859b01343ad83890b460b3447c962507d61c8c9688537083222348b883b511322e4e50f8a5b146a0b6c589c21d06fa0b8c969488da11a48a229bc04d07d64b44391834107120b34b12863d044e168c9898b930942005c73b43eb8eb601341c482cd2c4a18f447c85a30e520fac30b86190eaa068c19c8537111a03c4350924112fd22362b4931301760cd229bc5370862125c04480dd02a914de2b185690bae037431d902e859b01341c4875b275614dc1a0833f059a1064218888d113225fe50f8a5b15ce28d2446c3d70c7e08341058cf0905f110c19d45378eb61b0c02683890b461ca4078856307d6185c30c87550672531429b82cd9a760e242d182cd262514de2d187290d8603c42b18fc1254a2a9c11383ad1a1e0cca1f5c27f25b2) (ReplayFast.packedGroup 6 0x6c35086c3178e380caac918d07422ec422182c50676388667b820f1ae138363668adb0e120a248a44e0387b2186430b80d71bde380c26592bf235e19740444e03886a13949b085d29bdf005c21894df26c22c2a6d2c63d11c535bea7b8fa69a07073c3ac42ad82ee17520f7c53105163c3c5d68f1b0ca20ab464384490f35035e6b7848b01ae07bc2ec94a11a0535be0f780d725aa122c6aac5d90d82509a681c5d92be602049f649d38eaa0cea166c33b0452195a06bc01b0c260b342f781ef01ae25b44d689e514d22ecc54a8a830552112c2988d0308fa10644e987629a0714c4225886910de2ca43fd8ac3116e31b47c085810dae18c42a281b103d6195c58287bc93a744147fb863b0b620374ac540d780361d8c2ec85330036184c16685ef03de143406b94c71ffe50c49b785b10e2e24144818bd315922f7c96f820f0eae533a499c33d0669035e0f7850d0c32185c30985ef059a006c06b89d30b6224ca4e9c1ef00360b342f786130c2e186428680d7098e3ffc2ec910501ba18f468140d78bb24dbc2d8854d025a343c5ef8995139a29845138a4d23ea1c5c1be82e30552240c4868fdb160e1fec3c18f7d1f2a035c3d6879b0dae114c561450d8ea21d542ec934d1b0e1afc34f85d306da1cfa159c3c115650a069e88fbd19f107be245828103de0b3400d85d90b9e17344e9850d23f616542cd9055039a0acc5d7c5d90b9a173c0b98b1525b20f5c8c6943f1f7e4412286ca69152a2a6c36685310bb227944d68a830a1a112c62c86a90d4e2ebc4698d4916921e0c475847d1e1e3ed420c82d522e6531c882863122a63efc2fe812d236523fe327847c8cc7354c50f428180364fcc47f82cd03de17344e985cf00360a048fd85950b36073490790550a2e1d8c96c82b39ffe57ca140c01b0ec6006c0f785cd059a0acc7ff8280856707bc00d88ff0b9e17341668af502e605e458a8d5506d60f5c39f919b0d42531c38b9419121623b457f87370cc61b341594d55a7820dc495f84b723d64bac8fa8011210d2c561b68b150e7d353e1ec875891ff006c3b1809103de1734460808d0b9e0b3400d91051fee561c0cc80bd07b230b48c680ed0b3605241ec808d01221c5c48588ed15fe0acc3ac86cb23f2474c47f87370d46198a159ca6515261a8c1594d0f97be2992685cf2b0f35340e442958d1145270e30b8173034a174c9ea889d0995198e5498a8114ce515450d465d802209d49d3837083df17bc00d89c303de186430982cd0036198c20c93430cba2d6669d8ad12bd23432331c1ef0c260b3400d8281a98e2d6438b95cd12162bfcac6938a83df006c2f789c300360b343318d030502104431f82750416467403786170ea207bca744281859a340c154801b0cc6184c2f794c70ad6158c06185b12622052419a828127561434a0c871712162bfc7b8938b05c253e2140c5630b624c4419a828116b1340e30c8617113a004431f4b5995361a8c2864281a98e1c5ca2b890512162f5c57f938b05c20c041bd82810e7d198e30c86170c26475c1ec93a7176647ac975800f210e47d232ed3ab288614365348a831536475454a42cd8c6a0b321f5c613012211ac29b92f707d50b365e4850d059a184c2e68fff2b0e4444a80450d859a1974309850d0de233cca80450d8c2639b400d8afb0ec64a9c2ec850c8cbb006c9f982cd0c2617342e78fff0cba2d64331946927252d663098b588cbb184c2e785cd003639b457a817927821972166c63517920b32477c6370eb20f8429b82cb08da19ba1d5c08f1a050b3616688ef003617347ff94c707561d8a666c637199718e404343ab8b9a3ffc2e795f30756023c037863709951cde39b871b17cb2a6c50e932114651cde482890b17a623b439b4bc98bb2122a2edc08f0bb52e7e8c58a9c96b356c43ac48ef803617bc4e188ef00362e7c5ac8762973f186430b929a96b3006c16693090b62185c31b846d11de18e42f786f3011219bc06e8247220a10646b5873f06f64eb45ac8a691536287452385310d46362c6b290de96b34eb438f890d121e1e0c3c08d511476437c50848ef803617bc47789c38bb2270a575c6a51df9270e9d589c314d242fc55049c38e2e24145cc872d17be29aa477c01b0c2e186431c82cd138649745d9889d001e22b47c194c70ad61a8c45180c3286200ac7c291c909960dec47784e50e7d2ade3519080938718e4166801b0c6e3e0c68589c301110b3631a82cc92c7038c160465d8ec618e432e95430eb213949a942cd859a006c33c445f9952289a166c45f173e117c30b86191e2618e431b82cd235e022494d450d95ea143227ec2490cdd117e22f8e6d0036122c2ec85cf0b9a2bd4a638179278213f4286c63928d513f631c92a725263ec222fc48b08be3fda245c01b0ec5117e00d85b10ec6176430b86190c7215ac06e92d685031a84140433994ce446450d428188be0a0419c82d9009a086c4758095195229a222fca9b17be299a140c281004a008c5af896c85030a0419cca1d17be2842140c2db009a22d44758eb30c5618b468b8ca909fa14bc0f181e9132a2b72026c77b178a191438c821d1465006e026801b0502184c6fc4281809a18d4140804d00362494338850d06721bc429b92a906561d6219cc50d003601342d186710eb64eac14089250672106421892770b8a)) (q (ReplayFast.packedGroup 6 0x2f5c57f878106964c8c19a822901ea110c2e986910e7e0dec8a0951d0ca60a04a218647098204c410e8c9713e1130638b890d179a3e3c3c18eb3120a20d45e994430c8e04c410e82e30a1a27c2140c4c10e020a02098c90f0f0224343c1813113e5143614786b30dae321c3c988030f361e2481a8049026e3eb40d7835c850332c44fb417d82fa28cc52c8a83140a291c1db8fd082fb510c350873f06f63f7c0be9494807b122c06b826d08620784a15803c82fb1c5c482890317ae2b245b79453043a283418a89f0807b0a042ec85cd0b9e09b406b8435086210640f0801b02fa01ac0b9920d033637ac39f86a10d1e165c092803d288628cc6318bc882fb01c46aa817c8503006c0f0826d0832035c218850d1142562c14048a18c32185ca478b5c8a1b006c30980d703c209b421886190c2e143458a899f007a10c4578403d8c7a221401e88e31142228c19d837d076a43da578caf11b492f2685e935095e348c438b89031592562c97590ab24b22bc48714b1581ae078421886350c2e184c2d2920d158203c4446863d00712b463288a96852f1b2c88e426d979209b213ac08f098a4872136c27503c2035c55f80810b9e0a5caac94e72a162ff42b580c315a209b4a15958684db006c0bc826d1f4d2b46046948f02f90a5e06b827515a10a0630c8617176647fc92e8fb10d62443a13ac48b0c26078406b801b0bb23fdc88285a50a1a50c431a827483c3078414b82810036035c21a876324ee17640f341e189160a0414b81e10bb2173caf98baf0bb2542c66695f28503006c3b1801b052e2f9c52c8a33162a49dc0f080d70bb2173c2e691ad02ae50fc502837d18c60a025f3c01b0ec62c540f085d901ae0a5c93b85cf02ae46b420c801b283e0ed438d93ad120a243c41a87811a7a3dbc5054bcf8a26104c2e24b1597922c525d7d5cf1a052c5606b81e115a3173c00d93610ec5125603684bb010e05f214bc48b052e035c24a843522f6078400d85d9236a5564a5d82a3175e35c2555c3d92a9d125624a848a91af30b48b144958036078414b80d729fe17641d091b5175e173491082a31ae10a5e0f0801b052e1d8c00d8a3315361a8c4f2896d01ae17642e793610b9a2bd46f7817308324f5c460943f162a4afc27a924b25b20dc45418639148e0ed454a82e10c861b3445f87c5159211449a442979792078400d876301ae2bd42e78173188210646f792bf0e7e1c64350944084db4bac855886d03d61c6c5e7802683c3006c14b81e10832235c0f08f1301ae10d42188419092a006c14b8a9b155649dc3b181e7aa52346436341e1892a006c14b8bb305522a6c4d6896d0bde035ca7f8a0504da4a942ec82831542337c48f87830c5618b40f381e1121109b624a80d729fe0a5c00d86132a1615ac94f826d286209d626f8ad084db006c54d8a950d9a15ac061861301ae53fca85899f140a539c3518bb307b22f9c55086c3234e23a4383852104da0de41b885cb09e645ea136c26d04ea01c47b188e297cf006c5d983d90c262a0c8c6825f058a0cec0f58a47004e1f0c46c8684892b006c14b8be70832125446bc5d927b512565f38f1301ae10d4218841900360a5c5198a9b0d46184c54189ad12da16d45558a5905c6125454a864320d21b343e288bf17a615142a1845311ae23a473786851e364924258449580360a5c54d8be70832035c21884351e262aac3b1801b17661bcc52c92772686055c51980d7261246b42438495140a19bc1be8281048e50ba555c6190c2e46bc471865d06f64afc5558aa097cf006c9f9801b052e28cc54d86a317ce343498b891b0ef6408c50e4d0d80362a6c52c82e30bde035c98491050b4a030ca188a05094e0df40f583011042208c5eb88dd0f06211c34186310e060ff25f3c2970916006c5d983d91466184c54180d71fee44149b085a50186174c5858a05244207ac39f837b2096302c05d82c50676291c1708be7004d0a5e3a88296938713fc5bc42979792186430b86130bde035c23a854d13860a5c44e800f00224bac92e88ad108600bc3518717120a240c4868bd311b21fec3c1864308323d5c14e842f10ae21842b59431094e1a2c3418e6f04ca1b443db84570af125ce4b98fa2852f035c00d82971a1a542c0718435268605c403887631a3354a4004929c9a1b006c3b189c30c32035c68684312686022431c8b589a1b006c06b82971386184c2b594312ab2137c2eb8ad19cc6104c73b429d89ae18aa14bc9c301ae2b448b68d0d083210d49a1817100e24fa4309844300360a5c1ee93b8852f1c649a7890512064eb45e98ac926b6190c35094790e7e0dec14e82970eaa3c5c16882291a3227c2686c01b002e185c2b59431099613943b18e130e7d2b464e186191cf610649a18d0d15a22f1c39f93e89cf7035c00d856b188206945e3873f0ec5398e33a8e038096127a6f7c06d086a31024e1c6190c2e184c06b8def113a003c00892eb10da22b43518717120a24345e98bcd0c8610644e195590ad642ac061958e9387106430c8617001e035c69191ff220a310403689c28baf18dc2eb45658b4a15926f7c01b0ec6380c1ec861301ae46d439f837b257e0e8c1d2843529be37bc882801522da302c061897d058a0cec38c8905121a2f4c5eb8bcd2b22398c51589f32b1e288a731d3e70601380e1ec861301ae) (q (ReplayFast.packedGroup 6 0x11365a2946085030f6430b801b07422ec41408c451a760c3439f817301de05240a393f109390e2638b890b15fe23b44828bd314ea29cc351809519721b3456d914d1a2e1c24472885f05b21fb2121c717121a1e0c75989030ff6242c57f88ed120a2f4c687877d17fe090c29c8f1f1e663df46688b4508a21a8c3668adb1a2e1c244728b0505b22b3a0f3c01b03ce184c001844d14b22a6c3518a77150614e44f289ad0bde171c52383890bae03d450e80a70afa225c5f78bd3116a334432286431efa14322e3c53913ca26b41748815102241a440b8783117e0a742128f331efa191408282d71439079e001844d0036184c2f787171206243c3fd8781107e29d45408a570a723ccc07a863907122914805945f153a175c06d80c10b8e079c0378a1b044a426c86f483f8006113430985ef0e2e24343c18eb3107e2dbc7be899d0e2e24145e9935b012a33442128a150bae029c16b4bc997a60ba41db894f10aa0c8465682d711ca43ca5b7c003089a20fc38b85ef121a1e0c7598b5d8e2e240c3fd8f3301ea14e480a890516da2eac4868783121623b45e98f7d162a1c5c4828bd3012a32e46688855084a0bc417482d70712283258ac2a9012a1a8c65c8cd1084a283c16b8d8b0436040c484483f803617bc3098a6f149e26644ac8717121a1e0c48187fb159224145e9864d0d4632e414e8f5717be10bc42b885f162a122c41f83dd14792c5643089030ff6241446c857d0b021edc22b82650da213fc344483f9332256407a848b283628f2245c2e9076e041419088e5000d11361ec8763176205ec2eb40038036184c226848b153628cc08e83d9069a2a54366801b14ee17bc3098a83216a14e415485b51ba6000c21dc6cd0a72374c228845313ca25b444b88cd1e662b6c07a8229160a0cec52340038d462a5436689e512da2f4c46c883f0dee3344001805d0f2e21f4405826708752c2e3c891290c552bc65378a291d2e293a245c01b0bde184c2da848b08ea1134371c2a913861c5c48687831d66242c57f88ed120a2f4c48186e3145228c44c48949208e56545128a2f1456369c3298f1b0d0e3df416c88e52aad1b8e38b890d0f063acc48187fb12162bfc4828bd716da2f4c5788a7512d226a45408a9314ae57ec7ec837d05c61b8c5834af18e2e24343c18eb312062b244858aff11da24145e984c10e2e24145eb8b6d17a6240c04a8cb915e22674528960d05c63bba578c7fb0a7240546cb49c38552251e38b890d0f063acc48187fb12162bfc476890517a622845148a31131225248239595145e28ac6d386531e361a1c5618f7d08a63ccc16c893b11ca321c0818ad891431c5c48687831d66240c3fd890516da2f4c4508a7512d226a45408a931fb214e478f8f332142114c74f8451190e530408188a3a0c62b62450c717121a1e0c75989031592242c57f88ed120a2f4c2608717121a1e0c4858aff120a2f4c3518cb90dee334486a84250d1e29fcaf78d85156e3df42948c8710c21152347c095042e1c5c4828bd30d46435466886f719720d3448187fb11b22db429c90151e3e3cccb068fd9126a321c081880310ea3d0413386d1087513064cc8a6f14e61a8c66e80951a8e1b3410b9202889b006c30984c1089a2a6c5198a5914ee0b8c5418539203a2872226c4c10036184c2f78717121a1e0c75989030ff62414346844d145648f4799885501ea0e24918444d8e2e243c3c089030ff624145eb8b6d05521a3c4b489a91502295cafd85391fb23c7c1be82e3042e087c74f8c870f223cc45838aaf01961132347c717120a2f4c48180952046488c8138fa28983006c30985ef07b2130454d8a33150629dc50e9023043a0b6c45f88c90ff62004412825704523ccc07a85d7067605ec52393d506f635e2346c717120a2f4c53a8a292046284a260c01b0bde184c38b890d0f06240c3fd890511b20f64379876305021a3431c928f181646bc12f82c5094e19bc220868f0c56130478f8a808d1f24343c1890511b229d4260862a8d1b0f643b185ef0e2e24343c18905050218ac2eb868d002a005c0bd866126464f541bd89568d1b23641ec85d7181646bc12f84a70981143621282d689831a2c37f868c8917006c30985ef09161c5c4dd890d0f063acc3158edf16ca1a8c5ef8a270e2e242c437890516da2f7c75a8cf71b2e2982245ca69153629dc6a89175228910ee34489c30c850a0657185c7161509b6208843a848729bc52f8c5914e507865e785d482fb0f6c3ac413187b2530a06bc3dd04860cea01ecc371381006e06b826d086a00f409881e10036122c00a85d9288a0a02098c26d007a078406b8431086a04c4245401b807a035c136843503c2006c30c817d0ec60a0607180d70bb254a4004916d01423ac4560417d8c32185c01e80d704da10d4218841903c2006c0988b5d03c2035c13684312b1504c62ec95290c7a251a01ec48b026200f400a80d704da10640f0801b0bb2173ca2291df22da02f47348635070a1bbc2cb95e702f904c600d876303c2185c01e8619001e523c309826d01ae006c2ec916d0c6a04c42ec841902f904c600d81e104da00f430b8619001e523c20c81311466296450e8d2716d2244a098c03d0c2e186400783dd0036184c0f0826d0c6a035c2ec916d291e0aa42f780150862106433d84750e2e2414485890f17a6) (ReplayFast.packedGroup 6 0x4abc21684250f061e0417882ef1efa32b456947699766186430b861325d6006c6ad85ef0e36240c3fd890d0f063df44828bd3113a003c0088635115a21fc01790e31e66041404a8cd119723d5c16b8fa8805b00cc3de4003800600b400d85cb8c6a01a2227c71712061fec78f853912162bfc5a282151e6509b629c9136805b00b43b141b794de1fb4527402d8006006c3098769005a18f431d80890b9606dc1ee85ef291e047438b890d0f063acc4878781179a240c3fd890b15fe24145eb8bd3014e0aa430b8983006e09b453f895d14a23df42278a2b1c4a285433a833d0b5e27f40258ceb1d722982227c2e319123cc4227426d8006006c3098769005a18f431d8089291e047438b890b15fe240c3fd890d179a172c1ee81b7130617bc3c18eb3174a24145b680a70c2e186479980f5066a0cec33a82291efa2a84448833d0b5e02840258eb90a6609b475e8ac10e7605c406f81aa954314e401b8a55141e114474f82db05ae095a4c1c6130bde006c78f8a7f0cae08a419d80f5022202fc4fe85d322d20ebc26f86911d7a28aa2e5c01b0c26000ca47811d0e2e240c3fd890d0f06243c3c08ac9120a20d45eb8b6d158e514c01b801b0bde184c1548003291e04747598211014e1bbc29c8bab1e6603d47be8983036e172c229845124b62b9c0f183bb07f60b6c50645cb8bde290cb3083b705d2036c06081570b9605c4560873f0d3e0dec12f835c93073ccc01b92311306114c228925b1541260e5218a2f076e041c4c18dc2958f006c2f786130006523c08e871712061fec5648f1f28a5224601b8717121a1e0c759890f0f02240c3fd890b11da3ccc07a80d71122114c563831705522b9c7988ace95cf34c43de4acf83c60eec31883fb0e0a1c0caa44ac7814e18ec04448918e2e240c3fd8f33006e0c5c4878781121623b41548a2f06fa0b8c4488f31160e3e543de8ac3943214a42838ee095433ccc9188a2306fa40dc1808f311f2a1ef24c1c03706fa32ac7f0905d196a3cfa108d38112a229545288a390af215f40828107212a0bac957402d8006523c309801b0ed2047415486170bde29bc5398a4f0fda0f7431d8d610e2e24144858903121e2f5c57f87fb0f0200b4225821114be389433a833d0b5e012c8fe402d8b0200b432b421193a22564514837d05c632241808f311f2a42541088a128fdb26644e88959147a5134174871f12062b243fd8e8f064608e40828107212a2b0c2bc86d70a86496a3bec37f12111da631a80028917240c3fd85790a8616044868783159224145e9864309160a7442f8bdf085d151621282d71931111e5278b6714f10f8e5638f1e83cf2a0c9628a2a80c329dc5278a2914260df478b400380c2006c00183cd00d2184c2f781e71502295c29c84470a8a0a0496383e28a8b295c51885451435111e3098a8100360f3452b89e1135225a403482a90bde299c50d82db0a8a28c41408a45076e0ba42238ca90bbf1d6c9d5454593061d6c54e41e78006006c0348613079a01842ef82810bde079c96385450ed2285451f89fd076e4b2c423875b1732569a3b4c2a90ed227d40f5875b14923e645c547698d4614e41db82e912463cb440789f11282260442488eb05260b6c64d912d0ed115169c08a51147236f44fb44a1851a20ea0f3c281055212842a28a6103ce28523bcd0771951111e47588f310562fbc3c0832306423e0478f8c9b020a08ac2238ab08a8b1a8c2a28a3b141a451429893768a8b1a8c29c82e90a8a1c4c409880f12aa26545088781116a23ac14982db19363df43b4c9091b1512862508a4c8bbf1bcc2f785df0ce21da43bc824707ba19bc3ad844127564b7419d834101ea20fc3be87ec907f28ac50a898315091fb629c857a8efb225c44f8b990f9644545934779a4621df41db8779145628541be94be8ef314e43bc477d9446157c5064779876e1de438984411be631243374769944a1a8c911864515e6247466f94588bbf1d6c2ef8a27149a28444c18a6a8bbf4eac250914515e62f4c48e88e9222a1da465445458a721a8cb2244a1941e079e298939a80c3006c00183cd00d2184c2f78a75149e018414086a303cd0a0619f92dc83cf079c52f92c716ce50820f3c5311426362c8cf88f080c328a43518ae71425000e0f384a1000617bc54a801b0c262a0c53b853915361b346e98441023a0f6421d8b9917a6018453486a319be190c3228aa108320a02286c5390e2e240c3fd857d01ea242c57f83dd066a0cec19e822915b634c450042b38a8a1c4415993488943184c0f3801b0bde1c5c482890b121a2f4c4768aff0f063acc2508a7f12ba29bc54095ef26b6518c7be8d85156e3c6c35184250a521c2422a82d92601128600d85ef03ce184c38b890d0f063acc48187fb12162bfc4828b6d00060bd4154861704860e2429c8bab1e3e3ccc80a844101ea12845498f7d168a3a7c10a8a4507ba0cd419e86750b5e012c914421588a2041c0829183212a1ad410a8cf68503083c14044a183ce006c309871712061fec2f7800305ea0e2479980f51e3e11044828b6d175614e41548243121a1e0c759890b15fe2f4c2da8cd10d46025465c820f08321094286844d07ba0cd419e86750b5e012c250444da02a2364226885505e20ba41778007148621f42ef8e6e889b29542268a388a1b079c00182810ec5))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e43bb8dd510fa113c74f8759076a10ea25ac3b70c31113e5b68bab0a7215bc51c8e9f2bae253c17590cb212a109425a42118552006c2b785c7036e047400186ef2bce14e438b89030ff640544828b6d175624343c18ac917a615e47be821108a2114c92d8e9f1e562abc3c886b511f62832226c5390e2e240c3fd9015121e1e04564890b11da24145b689dd14aa290c74f83b705d20c8c08386190af22b0c21dcbab11222aba1e8c5c7003615bc0db85390286047438b89030ff640544858aff10de24145b682a9011a024400185b507a22d1421d89e114ae3a7c98c844d089e17f4557850d2bce34ec8fc83dd0ae30cccae8833a8a1b24145b68bab148a0edc4c1444f93c214e448187fb202a24145b68bab121a1e0c154808d012215f47be844f01ea2914af383dd2531113629c856f0e2e242c57f89030ff62d1480a890516da2eac5e982a915ce1b8a21dc1b70a72006c2b785c70286047438b890b15fe240c3fd85b500060f445a29015120a23b45e982a90d9a2b6c80c843b05ea11342fe807f0fd61fd404a86a311ca44ac706823c889b1c5c48588ed0d9a406457f8d8508a22b6c4828b6d1756240c3fd8ac917a614e42be850d056651e43218cd1089910ee2b78717121623b4366901915fe316429c89030ff62d1480a890516da2eac15486e30bfa1ddc557887d0ae22fec51243d18a721c5c48187fb202a241446c8bd3055227745498a5519723e8c3518855145e0ba452195e70a1a1b2ca654143836e171c04680910006050c6a791f905922c2c54a948f15361b344f289ad069a0aa43a0843b0bfa17e403f879b1082287416d8895108e233447493b70e1a0f4482248959466287416d86cd13ca26b44b6834d0a721d045b68bd7277e225452383d123a641b41a5837b257e04b41fa84cf109230246a48c2f0431225616d86cd05c24edc7728d49121233fa21dc3d9161628cca478a9b0d9a27944d6896d069a14e415487411ba610ec85a845317ae287416d8b1500fe21045938a4707a241b419d837b01ea22541fa4b2785c24edc77288d312123b6258ac2db03c62c54523906d06760dec07a83fd112b22547994b15ac26456a585c3a111392a8668b8ee10d522422121cfcd1285050e0db83d9291e14e42b785c700360aa404680910b6a1c5c482890b12062f4c5b688ed15fe1fec5d5901515421b2c8fc82c9231a302c12189c3168a19442208ae7159e474c19d8125028a050c33a9229294d2b9e29c89e1146217f49e68aae959f1c5c4858aff120a2f4c5b68bab0a72240c3fd901513862d142fe85390e2e240c3fd9015120a2db45d5890b11da2f4c80c807f155e1fac56793cd14452b3e38b890b11da406457f8539120a2db45d593b71c762b1e38b890f0f02242c476890516da2f4c04a93cd1ffa08824e1c9dd152633444e14aa187b2274e001875893872a4c51785fd0bf21bdc7ec8adc848715bc154824308ea270a46bc33b06660cf45f0812491431c7c485890315fe2b24343925a8ae31b3438b89051216236457f8d850d0e15c464e885504ca54b20dbc01b14ee171c0db8a4f00060aa453987170c26240c3778ac92bce5134ada449389be4cb20dbc2a9003626644e881b70bf217f403f88410b8e29cc53b80030925227646b8aab15c5124e00d948f14ea1b341a682a90e821c5c485890f15fe1e043298d4f0592284c24993b720da0f448e6461394e629d43668a771332274438b8389012a1a8c48589032642085ca2188ed15fe2b2490141b78c26171c00d8a77000629cc527856f055206dcaf386ef1d2e0e22309c5c70036523c15485b50c250ace228845305662c142be461394ee15bc121838908ea22822e3c00324a639b4309853907ba0ed415485c70bfa17e44e9896d135a279452c8a47155e0ba44088889108a22724c1c5391305274e1da82a90c31260e482890f16da1e0444ece9f1123449c3de46198bf217f429c871b120a240c4878b6d0ff61e045d59015224e54ac30c8aae903b0dfc1fa828506b91ef6a95893b0f220dfc1fa46198e36243c3c0890b11da24145b68e9f0f223ff435a8cf68c2f0dfc3c845c78c26000c92983dd1cda185c52c8a470c6a2a6c35185c68c2f185c4e2863516ba291230bc71b120a24345b6878317563acc31a871b12061fec799890d0f063df429c9015121623b44828bd31d9a2c5452b46138006494c1ee83b51cda006c53b8a4f147a0ba438d8613120a240c56494170645184e174899912b21c64482890315920c8c309848b0aea2152309c6a30c6a29d210ac78905b654ba001c01b0bde184c30b86190006356c44e92eb001e004401c8539007e08540348635115a22448ff8cdf237a207448f91f508321e0c33887bc91231d6c10a47bd9dda127a3b4c2e3216a1c6c1be8905120624344878fdb206e2db45eb87fb0f061e041808f331e3e032c22987bd02120ee43dc8cab161508560018bb30ed2185c30c91eb0c2e186410a920f1e1a274a10ac6170c32438c44e86190c2e003c008801b1ab61c5c43f88430c264bac2f789030ff63ccc78f890d0f0600bc7be810508a611440838ab30e2e242c57f890516da14e474f82150db2194a3b4c00317661da444e86190c2e003c0088f0d0c6a22b418b886d24ba006c6ad861325d621fc421802f241e17bc19d8717076a02546a3890d121e) (ReplayFast.packedGroup 6 0x4b1c5f78ca513ed0036046937b0de6494c3ad83dd0c7223bc0278723032e24dc223923f26d600320a1c763032a225400181431506006c046809111ae579c1ee86ef0de647e413f9257243a0ca426f88c10826227246bc143032a2a0c46b8003112a006c046863513862c2c629858d09be0ebc2cf8e629617065444a8a5911ae2a8631a8441143a2a5452395bb2b55270e0ca800302862a0c44a88d70c6a006c3778e2d12b60244b0d846f0b662d5c089943291af065444a800302862a0c52c8a9b148e0edc174801b14ee26b404680910d46235c54a86cd28c6102c53487f5073a2d5c2c784410b3e361450288cd11aa3d4c5e98df3064208e47f247f5802e1fd246bca9b003629dc04888d714d218dc8a2839d118e2d5c5a484411bc1235e048846516ae18dc1ce4895832a000c0a18a83003629dc4f289ad011a0244a4783d916162a6c3ac8a3323f2225419d80f5023228148b487c30d4655da44ac01b032a29dc0018b0b1466050c5418a4705c2225444787c710423ca47368a47003629dc54a948f15361b340488cf313ca26b44b6808d0d46518c9908a691b661fd493f8a050b8a0224220859f02ae19746c287c50b1e0dec46a80f51af2149c49a4895800639b40ca8a47152a523c54d8aff276e28720cac1950ec50ca6048839d01ae02220cac8d70006024419481950dde579c44a89c31c5a0ed44ad8b15003618f4550869127be137c1d78b5d164f000c13f871712062b244488717121e1e044868bcd12062b244858aff120a2f5c5b6952b164e2d9c2cf89f5189e28325b3c58f094a03d40898041191e27d25aec01b07e6586c2d9811316ad2c9e17494831d1e0c8c07a8b4716ae163c220846f0ca2167c36b8c65069227c4505893701f6030c95685529123290c174832301ea2d5c448858e91af000c19481950dde579c44a89c31c5a006c38b890b15fe18f4550869127be137c1d78b2716ae163408988d6964f28e452a84410cae08cc5074b1580362b0e5398a4f147a0ba45668a129387000c194819502861bbc44a8a512bce28fc4e18a7e8d231a447f44aa1811a2ef404449c3876e0ba45668a14912b18d40ca467f9bc2289a30cca4f1bc229320cac091011a000c1948619032a0f74af391f924ae487446084df0cfe1c5c485889515fe2a4caf386cb00361944220898396ae163408c88d79cc616ca44ac091011a000c1948619032a0f74af391f924ae487425386cb112a241244ecb570b1a046470185b2912b23648c54195865219fc0ca8a571526291417483b7159a286a0cac71b0652186433f8194912311bc2cf8a01189e28620cac90b15fe241446c8003112a0aa404685b51122235c71683b5032a1b3444e4195921e1e044818ac9120a2f4c4b289dd134a290c4c182e9129e02546a38cd10da221541908cad03ea10942a78f0b0eda321c0ac81e90702065246bc003112a22444858aff120a236404685b50d96235c44e898392062b2448288d917a625944d28a4305d2253c04a8ab71a8e33448c5832103ea14a42128e9c91af242c57f890511b2524444ecd850882314c253918a9123242c57f890517a602340488a55112236142208b5717c249fa44ac01b14e6293ca268a3d05d21c7c485890315fe2b246c283230882440233fc61906520244001801b24a60ed41ee8637073a17145ab844108ca19fc38b890b10de490c38b890517a62244487878112062b24485886f02ae225417a8eb5228a20d45e98a3b05d21a8c04a8cd106c20e044e68d47084a2f2244ac71b120a2f4c41a88911a7a45145134891a28a293233fc157149e29d451e8b6505d21c7c482890b106a23b41b38a131dc219fc6c546198652050c04680910006006c5378a8114a2186453f871712162bfc56d822911220f747c588d71455224654086e38e2e242c57f88908c332944540801b14de26744ea895d0122494c1da83dd147e18dc174871b120a240c48786a3012a351c5e9883515921e04656842d084a3a3c2e288e502ae4cfc1b08381190d0ca63b183d90006523c0a1808d01222c2c19492d90d9647e444e91d306760dec38d890b121e23b43c090b1055225744ce8a8128b628540f481e315410ca637186190e36242c4768aff112a0f6471686cb0122000ca478cf31cda0234328844124fe0ca46a994a71435225600181431cda1c6c4858aff291e2a04448d5ef16d51b8e30c8003161639b41ec948f028602340488a7f145e38b438d86cb23f224144858903121a2f4c5eb88ed15922f34371833b01ea04648d846e395260aa452182e11e521b8a420ca651f6a28623fac45d24fd1b8e17089a513ba259404a8cb90dee2adc78d8935190e14a483989088c33006c0018b0b1cda0f64a478143011a02445378a7314ea28a4716871b0d9a33cc8fc890b15fe19442208b5701ea186408c834b23a51866366871b12162bfc3288441121a1e0c4818ac911da26644e88959011a28f493f82e10646297c1e084492566090a2e3c717120a2db45d59125190e1436148828d19ed0f462fe913e8287050c3b142118a721c5c48187fb202a24145b68bab17a627745498a2f13861a3a0dbd4491209050e00d856f0b8e050c08e8717121a1e0ca9285b50552006c2b785c7036e050c001811d07a21bbcaf3867b089a14e438b89030ff640544828b6d121e1e0448682110bfa)) (q (ReplayFast.packedGroup 6 0x242c476890511b227444cc8a750d7a351c1dc918b156e3c6c20185290a623baa2baca5709f71a8cafe41e780361c6c487878112162e94476890516da065c02680030c9a13d43788759076a54ac2ba86bd03ce176c27d8a1b12d22a0416d8ecf189e14e48938e9f07f60dec1bf8a030f26321c0f1833d0f121e6c186820f04ba3d144a1804689f7176c38d890f0f0254ac4828bd31206242c3be895d26b6285404a8cd1084a0b6c149821309f522560618c6a8efb1c6c4828b6d121e1e048938bab2a562f4c48180951a8e33449578cad2b51079e38d890f0f0254ac27a890517ae2db40f3896913522a0451895fb224e085c1718f3119565754aa641e783ce1c6c487878112061fec29c90151f46282c24582db03c60fea35ec71b121e1e0448588ed12b2266453a86a3012a32b450982db2256362c1fd912d0da648ea2bac71b121e1e04a9589030ff624145b68bd3149e4e044a8899114a2295c9d680951d3e449c2459145084a32b402e85fd10ce115c78f44a18e36243c3c089030ff624145b6890b1ab64bac786800f0026004492e84a10a722eac80a887f115a221c04a8d470ae23a7c16d8293042610941da84fba25a555a209c0d518d50eae3cd8ad9020a1af20cbc01b009a000c29b864d001a065c4b689ad13ca3e9c53b8a831536291c52c81ad0a720ba43518815101e2df45798e9f228a0ba429c881311b6205440b8b7d0e261e046f983b706460eac08286850d06098c1328ea308760abe2fc8f1e832f006c02680030a6e00341578413035a065c4d489e11502295c5228539076e0ba438d89051216240c4878b6d11da2b243fd87811d3e0c8489383ab076e26a44b48a1b2ba63b3c117877c87570ba41db85391cb613ec21d4197801a000c29b8413035a065c17a85b507561b2c38d890b11da241446c86a3012a351c55b90190bb61c2468b852905120b546ea87770fd221f41108b7903ee1a221d5c00d000614dc1d5841289171c6c4878781012a32b44828bd30d464354668952b12061fec48588ed16da14e4893876b0f221b4c27d8aae8827438c9758ecd24b90abe4ac899914de293c53a944d147a0ba438c86a31206204456483230ae615d424541978036000c29b800d24621c6c482890317ae2d3c0cb84130d9612840d68895055e295c1be8956855f1c6c4878781121623b44828bd717a63ca41578cab113922565158a25112a288a44ec90b11da176c3b548958a7206da3b5c6a3156e448438442af8bb60abc34aca57076e29122edc0370066451c4ce42af8d462adc37b8709055e2422250d2eb24ba565c7d84413801a000c3ac85db07c10ca6513842b269d065e918871b120a2f5c5a78903159226645378a4f14ea513451e8a29062a2cac191809506fa25cc0828ec5160d0136001800d009a0c5c96c83d70de221b40bc8bb106f240141048e1d22de474a0a4c53103d627e2026c04d032e104c00d800d076a1dac19482f507b60ed41a6872b029225b44d689e51f4e2a0c54d8a1d09ea1a8c68b88eb11e61dec672878119a219148938cad0d29052617a83b5069a1cac38b89051216243c5e98b6d11da1e0480c84a109ea118c0a4896913522a0450d8f1b224e44ac35a869482930e8404a8ab71972083c2908419188a0c34ae4814702921272194c04d17ca013400181971af6006c00683b50ed6570c29c8717189a2414485890317a62db44768ac90ff6225419483d1202a22747ec82e112ae286cae98321071e08bc48446959e5e20ec16983f4809b065c1da88a315361b4c351804d07424a7c31c8695188a0c3406d8348809b287416d8a47135a25b4519804d21ba2124475838f072243ba451c8a305ea065c00d800d076a1dac38b890f0f0224145b68bd3069a1cac25088c112d227845408a1b0a72449c7678e9f10761ad446bccad0c8923061d08095041e3114186834901b6111a250c3db076a0d349d392eb001e004c7d488430a72449c43f88ad1d9e3a7c25080949147000c0cb801b001a0ed43b58717121e1e044818ac9120a2db45e983b5112a13d444e8a8112ae291450d8a31224e456c1c782e11e2a396ca60489d8e2e241446c86a3088e2bd40bd873d0baa0ddc253825f0d1522561ed93a7001e004c7d88fa9204622b23b5c34d0e5629dc4ac89d114ea1a8c04a87191216243c4768781195a4ac417a8a1305b63b3c6c5912d0a5e20ea209c19707b6003400d84130d961bc433cc00f0285104e0018679001a065c1ed92a70c6e104c00a817b049217545e7866e888f18dc209c6390115065e00187590de233cc365801b001a065c0bc85cf1762171457183ff050626ecae194d717ca14e4012871718d62414485890316da23b43fd90191f3640541948f7b01a6228c6434329ab2a55220cbc6f10d963e9c0098011115a1a8c8958fa8832b29dc53a8b65156d050e6ad801300223ce48fa400d8036050c03486350286000c006801b00d22ad404683cd24a618dc3ad83dd076a02441ce85c516ae163c0ab937b088216843928639126e48fc5c5891b122a24846fd88330f02186460d9216801b006c0a180690c6a024400d814300d21bcc001925305960f3431b875b27560f741da839d0b8a055c00686710cde11040ca81970ed62e2c98d89211fe627d20cbd2c717264c7498d8a22832b4e045288a5b1472489c5c592311236) (ReplayFast.packedGroup 6 0x15c625091ea89f7000c0be804d0756003438b890516da243c3c089030bb61d6427d84c1000649f41da8bab0ff614e4395834d001a438c9d3800f00263a7c0f383d110fe204489382e112763ec41fa925f10761cfc1418ae289f705f431a91eb0983131455e951b0e7209cc34f43ab801a000c00d83ab0dda453c6ad84a1818a05e459680871f8e38221d5c003001a006c0be87591ab6131455e85d50e7248d21c4ca4505d2295a182c793190e1db41d581052099065e31c893682d325dc0bc80190b8901363b18169003600340cb804d023a000c96c95cf07ae17e451986cb15364c8450e42af8df24b620b4c197062e013400d800d000616d40b482af14de2a04af78a7f14a21c5c7c589051216240c4878bd311b223b457f878115b60c1427a8388891744b499843899502184c4ce89d512ba4d6c3518095084a345c47290f309410c1637c95e525d50abe0cb801b0006013418b816904fe0abc006830509ea0e242608a5709f61c5c4858aff120a2db42ed8539011e34ec74f8571076a122c32987170a7224145b68e9f13c2243c3c08241087608c450d448b93c21c5c27a86d9091515c63ac8c8b0ae113ee4f08717120a2db45d5890f0f02242c57f8bd30bb628c41be87691d922b9a260c5b5062e13d438b890516da2eac487878112162bfc47688d91206176c29c86cd15b6406434384fb0943204417882ef1fea12821c4c01b009a05a457882f50711128617882ef1966001c3f8887d193a098c1aa8ecf04790c1637c875907be4e6498a925d1ab6003c6fa803f115a14e45b092a1114e3ec49148c73067a16ba157c003001a0abc27a801b14e629542da8717120a240c3fd83048917243c3c0890516da10ec487878103c63744250430591b22f4c5498539134a27744b288551972451417882ef084a32cc003876d10c621f422b83051e3e1b4c2fe8dd4855f1be4af291ea82d3065c026800d0006006c96c83d70d96573c2fc95c3003601340cb800d07ae000c96c95cf0bf20abc365871712162bfc34388ed20321be427a816914ea28c42458717120a2db47ec8539135225a44858aff17a6428474f95db230505a600d804d032e00341eb800325b2573c2fc82af0d961c5c4858aff11da406448187fb0df213d41a685b515b608a419d80f523ca130429c848b1e6605a438b890b15fe547456d88ed203224145e995951a2e55fc472857482d31c5c4858aff2a3a23b43098687203224145b6890f1fb208443539183190e1f340b444c180361c5c4818ac9121624145e98a2915fe23b426086a32afd0abe00192d90d96006c5398a93145e122c15745f9874246345d8817302f615c49f782090a4f0a5413e42af8e3624145b68fd9121623b44d289650c261daa0cbc04d032e291c1578a9a88270e3c1fa42af952a1b34351840b143906de37c817d1f4d05a67ec81690a4d065e026801b032e29d45408a4515261c6c48187fb036e079e22982ae836f006c53a871b12162bfc54981b71c761a1c129853912061fec1e8890513c226a44b48aaf129e32ca0dbc01b14ea14e438d89030ff60f444828a9313c226a400186cb0db22abc3d781e70eb20ed4209864f0afe0c7442a4197809a006c2da8197036e294451f95ef076e30c20dbc5f90a721c5c2ed89051216240c5e98b6d11b22bfc3fd8bab036e1b343438b450d1e28e442a82f105de1db443c83048d1f1c5c48588ed0d9a406429c89030ff62bfc5a28adb120a2db45d583d104762abc3f386a3012a2fec70641b78e2e14e452a81b7148517e64ac89d1133229cc5278a3d0d9a228403e85f90fd9065e02681970dc5184e16c86a90e11104e38f890516da243c3c091270a72240c5648321064e0bb407f8412832f065c026801b05ea184c1c445758aea2aba309c539012a083c44a8c448aeb1f9c563448b8e360906ac0890c842340645d587090e0e44a449d41e785c24aba0cbc01b0e36242c57f804d032e006c38d89030ff622742da91e5121623b44828b6d17a61cac006800303ce13d412082110e36242c476890517a61a8c8a2870905aa2b3c4a34211857a1b3410842418e36243c3c0952b120a2db48938bd3069a0254668848b195a01e42fe868f1e5d079e37c817d0a72438c8f58fb107a21bdc3668fd90ed5065e5398a3d05fa184a026c197009a079c5418a9b003629dc52c89e5135a25b418b80030c9a00342ba8a33143a22a47d384f50de2318c12086bd8d461b4c1318d172c0e2c72120c2db0d7a14e43be8aaf1baa1e243f988ef1092212c3bd8ce518120a4c8a282410f22011c0678d1091df44b43de48a985b61a8c1ef87590d96345c47488f311b21e0458e88c1140a4b2c1a88cb08efb3a7c5bb8cd08d7b078c1fd9581109915d652c855f14391286486878312061fec2fe8f33036218c20f3c01b032e0134001800d0b6a1c6c482890b17ae23b40f384a1035a0f7c3ac86cb0aea1af43be88a9114628c450d8c4f1406230608a893291531c6c48787812a56240c3fd889d035a241446c8d47156e462c58e852916f2098c7b4477d8e36240c3fd889d07be1d6436581ad121e1e0448588ed120a2db41dc877d12d22a0450d95d322561ad448481e9224a22a2451c91314351df638d87590d96242c476877d287228523bec71b120a23643be489d806e00cc8bb899c8efb57fc58e46bd8e36))) (q (q (ReplayFast.packedGroup 6 0x415c0be83b5140a415493785d50b9e12dc57182c114660b848b487c115920c8a1bac0f5003629dc1ed8afb02f2045c36585d50b9e2ec450284a70e7a28cc1ba916904be1f0c46c8688836f031454d801b14ee0e7454a81b728c61184534439d88d611a47d3827582f217120cac08f08d60fac25b921080c301843b1413f811e11ac1f584b718a5047693c875d1c59018608e804d0006003400d813f0dda13145d08abf22e2130490881570e720ed4182844108c21a7c12f8717120a242c41a886f0c320184a02867e827f006c08e804d0006023c13a813f032a0ca4289850b075e260a194cd3b24390656001813f04ea0474026801b25b2145c28d85110b9a2d5c2c685dd023216cc6e78e62827f04740268003011e003409f927907c238b209fc275023a023c0268003027e567400d85b30d9104fe08e804d027e167cae3413f8006013413a801b101a1c5c485890310de2bfc5648195073a0ed42238b570b1a03d40a2813f193e34741944447803611049218d8524250e7608e804d000609d400d871712162bfc71686cb0a2e146c6ed85cd16ae16346a98ae3027e368c39b835d8d46286a0caca7514e61b340ca4275823a0134006846b04ea4c1c9934275809a000c08e846b16ae03d482b83b50036023c29b817d02464154937871915ea17544828903121a2b8c2ee873d094e23645648bcd05820ddc781825f04ea40fc64f95950d1509d67078a3c82fb11ac5ab8113088d05a600d85b32c3504763b1804d000600340be835d03a605a408e827516ae1c644858aff0882113c1ce86510941113e0268003001a05f41ae81d30b1e05a408e895b04ea2d5c23783ab07be1c6448681ad179a3e3c31e9475089e073c1da936d018631ac4818ac90936121c2468b268943240c5648003001a01340be835d07be05a408e895b04ea0ed4448449b8e22272451c8a550dae4ab4190444f809a000c006817d06ba0f7c0b4811d04ea0ed458a435d809a38b40018169001a05f41ae812116ae10ec001800d009a09d40be835d089b04841f98b5686bb05a4001804d1c5a003408e817d06ba484426382ac86bb05a4001804d1c5a00340be835d08771174156c63d0d2e0ab4a3a43ab822e448a1cecd0114a90d7613a81690e2e006c0268e2d0d96000c220890b15fe0d744818ac910de003408e8de1299d0d763288a7284eb18d40b44253862e4b6a0b4c04d000600340be8169046b074c0e781e116ad05a6006804d1c5a000c37c8169046a00340268e2d0c6e1be211ac39d0cce2d5a0bec00f2a290476a8d82730746332431d811d1c6a51d20b4c04d001a000c67981692a2904761ed93a7002651d2026c01b009a05f411a86350239090636c8252846b1d8c001800d009a05f411a8305003612d4030824114a228ac7c58a7e8483006c2ed8003001a0c1427a83ab0006003427a86ed0eb20ed41828717120a2db44878781089a2eac41a8bd70b6a0d744e08539120a2db474f8bab121e1e04486878312162bfc3768759076a13d489382410d6a09d40538d151e5610948c142418a7224145b68e9f121e1e04485957f048210ea1aec2e31fb20df46448f312a9a32aca958b0705aa032c79f8aaf03ee1f3c0b3835c889b2eac29c89dd145e3a7c8938f3108990eae38b890516da2eac29c89030ff6242c57f8bd30bb6272452a8a251d3e42847ec8c872bae418c17390f515b21b6434343058dda13140478691157e175434f873d26f625bc1894235803608d40268003001a0c1431a8a7f0e2e242c57f92eb07be1d64365817d04fe194c328822908820cec08a92750b5e137c1d7849b16b62852182c235009a05f438b8903159218d4a294235809a05f411a83050ea60eaa226c93b2a990eae0268003046a05f4182863b075600349078f0d06750eae34b95ca860b000c006863504fe006c3ac895b27320f7c239800f23d61c5c485886f243a356c6fa8493263247d211ac04d09421bac006801b02fa13ec2ed871712061fec4858aff0d9619ec2da82351486438c0f38653060a08c450643058a721c5c4828b6d1d3e06b44e28bab0bb6243c3c08aaf0f36171c50682db22560ff435a81e90f2108d638b890516da2eac1d582e90a72240c3fd83d1121e1e0456483b71b8654ac227844d046a0c121d5c5390e2e240c3fd83d11592242c57f890d120a272452a81e70d0e194c1d58ab305da375a27dc01b0e2e242c57f86eb0d9625644e88999149e28f4539865108a62282250c9d3094205f4026800d07c242b490f8717120a2db4aa8936c896b18d402644a1809a274c0be83b5003618d4561444f8e2e240c3fd81e7120a2db45d58ac9121a0eac74788a10476193c25a8f1e87570edc1df8aaf1baa21dc227430596da2eac4ee8a55148652445b69127106a14e474f8305084a3452182c2e9064604143b883050fa6059c40e417d809a003400183ab018a35bc262863d0baa05ec31d88e2818b13047d380c507b613ec0be43ab8ec601340068003094213041d592eb07b615c2260c6ed098115c68b8875925d6031427dc179165a021c34c8c0a89430c5c1eb9171259e4d344368ae3097e05e42e843ab809a13ec37686cb0756003431a8717120a242c4818aff0ff612841ed857523d51286001800d0c6a15c425085758d0e2db45d5853921c6003c009801103ce0f4443f955f0ca5) (ReplayFast.packedGroup 6 0x4bfc9da808727ae4f12450c04303d637b44158dfb026e465c2418f1d1e0a03dc2008ea08107393c041489d8bf630ea44acf510006126a448d18f14911f9e1bb8371039e458224dc7e7093629ba41fcf4f1ce650f2418ce8f27c60c9a40ec42b14d520361e18a408fdb03ac2b347e78936389a3e7cd5713f91ebe7398e8e8ed7478c09c4769a11248141b9475da2f610d49994737987e0f0c6f489288dc717d452046c98bea354234bc84516c6212441589b71e124a42091c5910b1a075409146218c4249ba344cbf914a919fe9ea83e88c031d6c2cc86011c2e442469684190cce039c06e80f500e210cc73e863d0cfe29b454c8a9f0a62478435191a28cff19fc355882d10562bfc4948e370bde418422086512a7919fe35586c90d2e14c447588e71bf62d8c71b85ef1eda4182300c75b0b3218042c8858d01ea044c2f7867f0d121aac71b8929125620ac47686c90d2f1a5c65e46c9944e28ec1e18c9e8d2f565435194792972327a344ca6d0d122a62348c0f11fed1a262988a9f23c21a8c38388eb11e21dec6a487830c863bec328460180de1d6c2cc8441204a18047fb86890d1e29b454c8a9f0a62478432886a31b391a2631e86888d1f1aac348868f0e8d1a46494892b1a9223b43288a65152614c435187068d1f0f0ca5c8a41147651e42fa85311c8a0fbc5f64689882a39f233fc63b0c7a39f233cc3850bb23f12333c59920822c92310c08f03aa30748304123a4de048c2b380170bc210e230cc569262602ec00b8b2528e21642300c5a71cfd17e635989ea8bdb248c5254289843a338a127c6450e122394144824f25e9176e29d92068b93124402745c797ae2154831830705ce16be56c8391190d15d606189368ae3427c074873d001210d42b64537a36e0c3229ad62d0aa9145e6cf8ddc8a1729eca12958489f7075425b44c5950a312c54744c188ba116c25bc6210006189a25aca9515b62a6a250c553093714ec29c8a7c892b0b4c1dc9008891b02b40c98ad2875f28245488541075d121e07583430b4e4a8c0aa446f84662c446a9446d950e3a4469b444f8a762a42226c88f16da21bc4598485087745cc319432f94f60934197843b15210cbe31a832e888f22dc4478a7b0ab2154431980c31ea2076c8e5443b944229b429d85310aa2377c76d888f16da2a8c543886f1166378478e8d51088228242f785a10b190f8638882ed05d615fc1e89094875b292c50480ff07c20eb452e8315105621249658a20875b28240f583a101e6176439f83ad07d61c9451083852596030c4248ded02650fae187918501d60a8c03843ad81e60e842ec873f141215bc27284ef0d7e17342b1856b0bde168c1d68d2887c30ed47a7918d17620e8407981730bb21cfc56082990d8e46dc277830d0e4a158a1d7c56f1d2236f21d6c0c3075a04cc819917c875b2a4407980e30c7218dc45d439d87260b6c63e83f48653000c52943059472471451142af8a823962156c1b303620c8a126c24d14f508d60018760832b1dec8a2417d8dde579a0bbc2e9159505c66a0831082d31a9466885450c8504fe476804d8a42362a00dc013001e00444564003809a006c03486350005003653c8a4f147a46e45094003809a000c00d800d011e01a431b85c502ee332a08ec9af14f103169f29486801b006c02683cd00d20034001811d0ea603140ca92e8818b0474062804d003601a400680030ea604fc33892a72412482ca91413f818a01349d5801b079a05a453c8b65027e20c20b4c01b009a01a400680c5000618dc90593ab079a04741f08753076a05a431c817124364a2c0be851f011612dc2e485ed034e252c06081112be248fc29c853482fb003c2e2817d243905c6361801b079a173c2e6937b02fa022c25b817100e2525c1d680a311f105f60078495099505a600d804d079a03140b48069001a000c31b811d07c20ed423681e10a264dec90e85cd24ea005490d928b129605f4026801b00d219ac19b417da7560d0491f85350a7220fa0b4d38114b62ab4526413fa75629bc53c8a7514be2e2c368891d123e2e6444c88ed0f06307c21481e90c010476026801b079a01a400680030eb21b2c3788b1f0cf2003c0088df50ce2124c90e40c58eb60132030cdb7174d01363b18061018a296400d8a77009a0034001811d027e45c437684c517422afc18283b52422055c39c8a330882118434f837d05c629a412f945d1bc104fe08e80c500c2013400680031f4e04fc31a83df1c5a04845ab843b089904fe7d3813f16ae48440e984c7055a38b209fcaa114b10476062801b009a000c0be808f023a04fc13f823516ae314c08c81690096124a11ac13f011e144c194417d80c2013400680031f4e08d471686f902fa04849798b571c3a4c347eb417d80c2000c026800d1f4e08d471686f90d962a6c0628a47035a006c53b89ad12da58ec53483ab08ca28145ab921103d603d482a84a70b9e462c57188db11be23841418ded0f061e040998633138e4bc2062c061009a0034001817d0ec60f5c96c801b14ee27944d680c515360abc28b851b0b9a17545ab8ae301ea0464502964d1b461a8cb088a32855f4b647d382af06eb4bcc87e417d8ec60184026800d000605f20dbc8cb1aa505f60628a9b003629dc35181b716ae0dd40be8a9528c6566c534417d9f4e03d4523801b14ee)) (q (ReplayFast.packedGroup 6 0xfac85d86bf09ca13bc2e691091fee17bc4d385a307d2264c639906f0c6e08a423c8a9f15322a1c8ea8a6c88f31aacabc8479125222c46a486530baf28046828a6484e30ddc39285630ace13bc37a40ef818a46d4350875b088a0e84037806b0d820a641f5918d06ee00e4025833f0e461c940bc90551fee0fa48ce80910bae22349148b25088217bc91995a4818b1d6c22283a10d76257c0628e170bc61784139829504e2012c186899f091a0cfc3928659011e398420a863705ba418424e8e9126ce4e940778a8714da1a1e35191d481df1a3c91b844b235103160628205052a1a1c077894a8d771764079468780d6069c4a5444587420d0c18780db061a42741e680e50072081424682950eb6111432c808d0c7609f232cc17f27aa0fa41b9448d81160224043804c80730e8401c444587420d0c18780e5061a42741e680db236e0e848c6837707aa05fa1cfca711a2229f2032c5c90b2100fe8db837680734b0c8c6402f8b3211943388df900573a2c914401b9aa230846d74013a3b216844e181190b92164a008c6a314cd003e7d480110026003c01591eb0c6a006c351804d1f4e1c744828bd30c8a086c811890f0f02242c4768843005e0b6c68b8d8b0da6122c01591eb1e1a1a1c97c86350006483c1da833b073e4962015c0130022003c9078f0d007223d465b804d1f4e00ac97c871f12062d8c5674039809a3e9c7d4802b25f21c7c4818ac916c6242c57f890516da0044009800f007e21fc421802f241e08cc1e19197064e440c38882ed187e00e43a386570bde15dc0df86e725d62abc2c98cb3088a10048fa85970aa223da01ccc170dca141432c402ba41e000c4ed804d1f4e004c008800f0e3a2414015854125d614ec47b803f166a193403285ef18a22b9a015c02b23fe2f4c5dc80130022003c00189db005647fc42a8bd31f523edc5cc8b6d10fe210c017821300721bac47b4039868e1aec2a884250c82123439a402b80260044007802b17a601347d38fa90e2e242c47680390d42497ca45801a807301347d3871712062b2432680390df601347d38fa9001e004c00890e3290622141d08c451ae2030c63588f68df73ea40268fa7241e0044786833b230e0ed419e8c4f215500e60098011001e3ea40268fa70e2e242c47680030c9a00fc01c820f236e0894323864500de106426486750d460b7400d849f0d3e47d43658fb480573ec401588548dd71bac4368317009a1bec1bd88830726083c6b88fb091073ea4119804d1f4e1c6c4858ba521cd1bee0268c831f4d1bae0268c80873f00440078fb1200a05fc035839f1c8d1a1e0268fa70e36240c5b1868700260044007920f1e1a30fc3a48cb711e91a1e0098011001e17bc2fd8aca828714ec5ba40cd8c46181476a404d819a1bac8fa8011001e004c01f80390eb647fc0a186b11f521cb444c891d083223b4026849c8287033400180130022003c0a192eb13b617c42a086eb23ea483c78685a90b4642ac47b9517240e221a066c6eb23ea0044007801325f21a1c8f586d5001e004400986eb23ea1a1c06691ea8d0f19c437d40cd82864bac97c85fb0dd647d4326874512521dec3438d4901991a1e0a192eb0022004c007803f007214e42a088f71106168c91493471abe3fda066c14325d61a1c2fd8011001e004c43f8843005e483c7868745187224a4493892b0ef62fbc476857d0ca62c1447a8b311f623c6c83190a110aa02cc19b8ad91f520d04643821d0b8e0334855488791ea2cc47d846eb82864bac37591eb110e44f497c48878dd647ac298814325d6000c4ed85f101262fbc45a862a8dd700440078013110e050c9758ae90dd64be400189db0be233aa574c0110026003c57488f721562c7c37592f8963f0044009800f163e3ec431a8b27003621b42af88848dd7050c97585fb0dd52c9e170814325d6000c31a89db0036150480e4b1f8286004c008800f0072483c5ee81c68dd70044009800f0dd52ba6008800f002614c40a192eb1db6220c00192f90bf61bae9a5938f0e89050e58f8721163e1684855859d23ea050c8f589471f51050e58f859d001e00440098ae9007e3c3437d866f0dd61b2c0a14b1f80224ea258ac5f11b792c461708d7e961714ec6a189d695e320ac42483fa95cf34c48554acf80260044007874917e617bc565d47525d52b1e2b484ed1a592b0e2f78736957f20747c68a8e957b436452d82e914912a9e997950095433a9461f49eb819e154a4ecc245115927562158531184645124e9c5990686121c07490ea93870d0c6c48ee7039206823a1c53119d63c744398dfb0f0223ac96587431f6926de9438e86935f45ec3a786f506ee4f54349930e933f13b418993e50ac2179a4c1ca4b150e28244918a5c92ef12b4370868292e7276400189ec8a0300140559363207a1404259496f8bf617c452580031481256e0f4818d07f9255e5218a4b0daa30a24a3c2db0a62010c0f58633116a22dc6048dfb11da3494241864f1e1d24ce2d38487154e4ccc8c884ed0bd523e603585ea91df098c1af46178702185a471cd3f0e61238655285f5151d237e8ee889691b707ac65d48cbac5a04e21d7ca4b075e2a1a45dc76f13fd22b649b80bb19cd0a6e19f89a71c0e417c5d482450536005c4cf40838bf6020c5df48a9977e353418a4083925220ac5f78082914f) (ReplayFast.packedGroup 6 0x2eae5158e9b0bf6000c51b4ba181fe03325bcc5f11a6d2dd6015858c96df27dc507894714992b5e56b8e7496cf0ed462740e581ca0cf418745e78006179a5b0c46500ce29ba5aec9fb03d60d943af884d00061e0c6258a708a2f145c7da4b5ba152219228cc51903aa003a5abcd8d2225036609b8139015203625a7c141060600a418382e7072242e23f3c7931eaa42e22e3c21d17a62f5c66e864702820c0c26d84250e22171a009c3411dce4744602801288471b5ca8f870681bf023c06f43e99966108c3c842cf9602354a137c2e9211e3a3a045c26f0c6a022a137c09104ee4f541b883d3059e41541f48313061e18f43f38225110618ec2cc806f04de0f3426447e7812218f42c88225110618ec94a806f099209ba1f4d3d504ee0dc41e9905507b202f4b2685990c762c9431e93b48117022c186830f236e0dc41bb81cf169e003a045c33f16b646dc13c83130c76021c4be80bd06e60fa400781d70fce022a1f4c08f16ae0fa25adc37106ee2b540e79055001e2d5e30d87250b1d2d3e05e81992c9a05fc2cc86112c4a49c25a4ce6717712d0e1148d24967345ec1848567165713b42b44b2787a64552197ca21146e00fc52e8a090a9a0cbc593833f165618e4a4b86370c6a0a6c456964d0b8a4e5c5d44b2b85b607ac5488e910c5a22cc45e88530f0240f4658835325952c9e44a8a87007e2c9a197c54d065e29b4223c67106610cbe51b854d08ea14c45958343009e09342238af3228a0cbc54f4b2b8a6211d42a68a0910ca22d46fd824d1e3a2882593c983075a3a42236c06908d92c7e76b8092960b109421680251a9214ec5fb86d517f2204ca8e874503fa249c495885311b223b481e85bb203202dc27f876d100e21e425986a31c8a2c7462e8b22849f428435a824e95fb14ec5478dbf14c52ba600d8a6495cf481c4fe4ad586ee0dc40e783e890f71b5463d44f79e5618ac0b284f710f52b3e4148897283a4d22565cbd316da4d524d7ca2d240e27fa4cfc3db07b2003a30ec61d001d265e52f8a7114de126c8898dab18d9258e4f98865144d038607080868103020457a808692bf2a645258a212906297247bcbef19ca126c250944e91eb0cfc8c3808d03a6092c82f488d84f20dda443d0310e59221650486cf1405220e151822490ff28244ff80cd13f921b62fa8a6c908716542c784650b65022e0eb8b38811302545454087810e022c044800e82db05b42e9431594aa290c18a8a008fdb2a144fe8a2b142a1bee55c915715a91bd639492d11d1509ee13d87588cb329441748a3e89df0cf4773448da3022d0c311445ba54a5562222c4ed035217aa0d5c745057a1d22077ca4b18f628fa062c3df001d02fe17a837d05fe319495840bb8eb602ea050c0a1035502ee326803f01760314047937b017d031632680bb01d6031403780e3213e0b74077848d009610544cb40efa13e0064111847300960c3439184a2817f193405d80eb018a038c84f803f012202fc246804b04460c3405184450bb2158474880ef041a0a9a077c64d0d421b04a6d92331c5203ba222c64d0e7e42bc39186a10d823a44a6d92331c9603be3268d390d563682062ce1700e213bc39f40bf807e193484f843108b63fdc748804b132e148431d91e129b6559c5f6892b2bea23b435192848177427c01f830f06260e142b3856900be385c2f1843104461c8c246888d011e0604b1f403f87421d6c0628015002e00fc32686590176038c05f830f12960cfc02f87230e4a01bc2b48963087205d444680df81220fa205dc659076a00fc326860d018a00543ad844507421bd4061964d01764f5406f80ef0df60fa40478e6126761f9e2c7859d07e51bee22280c50c1a00fc37a80152c9a037c32696248d7710ac4fc40ef8c9a1aecb1280ee81bf0e841bb843f00d61bea01fc03f018a183400a875b088a0e8405f86f50186593406f83770df610fc31a8a01153229cc54481eb0a7617d486847359842154a37dc06f0532179c8da46f58c1a031400a83a1129601bc03585e71a3102fe32c80c50c1a1d6c1d080e31aea16641f29497236e0fa41bb8091017e338201fc75b007e2a1c53f8659076a18d4375ca810dcb491c50a46bb950e3a443e78bb511611a3e19f830e807f1d6c3068e91018a11141d08659076a00fc5488a090a8207ac3478a7b1b7a18b452588b5067e339457e468f81c60c3c19f8dbd149518360628017002a1d6c07986bb15ea46bca85860d1e251966062801507422ec405e8da3129500fe74880a7007e005c00a80e31aea0c3c4a5833f00de0a8c14a82c10fce055c0ba83e90122132434f843d19aa249c4299247142e11e62a085bc887b280c5458a4504e315046de403f89360d3413889ff14e2273c520833f007d09c68c08929124e24b45f788530f0615e47be922d1e5616f42dd84f902ca101c3e88b3f2226115a01fc30d061e593401f40ef81de3a4424d8271149636f4504427184e229c451e8e430daa0332138c271148210f48c04271939e27fc93291990daa0c7406640ef940211e454c40c581de03148da83a104e2521c036806b135d11e653f8a73139e290a138c2a3040e0892077c0ef018a09c423c91b50cb21b1c277c4ef0ac519663f68ac08a6f03ac560447987421c9429b427181de03148da86a10eb611141d0918d06ee0ed40e78271061e)))) (q (q (q (ReplayFast.packedGroup 6 0x46c1d3953f0c010f2e001815911390eb653092bd1501046e30680ed000603cc1d686870236189c1e5889c8c4f29bc5b28627149d0f2e08d86cf2c763b1c513411b953e225408d83ca875b1834076800301e60eb2453c60d000603b4079834106860eb641f81559bca1b945a8411182aa0eb40768069000603cc1a080030c02044419a88a9066d1a1e1a0806909971684554865f08fd055600180ed01e60eb4306815502b3132c0ac8e4d0d0e293a265c83f117e2f4c5b188e90d4642dc1c4cec31441056641f942d228a269a0aac3ad0c1a03b4265804f000603cc41f85a1153e295c5228a1b14ea299c1c4851708563d74a6886db0dba2f4c5b68835068614cc0ac8555018642cc0aa415994ae25a44f089a90a7a14fc32186470d421ad435982130e7e1db41bd81591d05227652b8edf1502189e2fd843687130e2431382e9149e4af45264627947a4af451d44cb80060eb430680ed01e6132c31346e594ae283c52686cf271e42da265c83f0996295c9238a0e8997142c41f84cb134e1b94494819514351b9626589a7125624bc476878105b6145c58b8ca88c4f000c1d6860d01da03cc54f8a5d112a292c17483cb849a0f2a306c0ed00d2000c07992c712320d0441f923109ca4ecc6f28a5116a23b7426544e581da111c03444cba16e50a21d6c0ed00d218340b98003002e260c00a80f3075a1c843928937286259342e785ef0a2a132c272873f06f61b9441b8627025624bc3c0836519f61612372c04b107e0cc424988a7088212ec28543ad8096000c07680f3107e01a44e786710662501c220850b09762a1c44a83ac897712ec44e86e4939f20dc41f89a70a1616143a192bd14351d0e2158742934f299c9238a10906f29ec41b8a9e9307005400180f3067e22b40018ba9166222a69278c02914f22544c14837941229b44ea8a208d0f29ec5b28a3d25de386a313ca57149e27dc50789d514991836076860100d114ce0368bc72a51147629985cc89772a0450189cf148905ce076800301e65342076c5d902e61474882943109761cfc2728ff70b4e189c7df860d01d9189e28e8ff702e6176425d873f220a50c427286c705461c948bc44bb8a3a3fdc2d385a30bb205cc88294312212000c39d86272a1654a425d8087041618e45ee94db26ce46a489e92368c4f1764a188fbf01da384c306d0af2b4514760b99277070a168c2ec93431ffe3f0c2e68b590bb205cc93b83850b463ffc2e68d2d1f8612dc28e8003272e17bc9a185a708861c943908157083215348cd919d066a1cfc1bd8e130622083c3068a9f14ae2a0450188a914891836001883f0c1a297462a85ed1412292c74080ff194e20da306c12b12521dec68341738bb21834001817314622a7c31385a70ac60e149a180c301ce05e40f68687143608744538a4529720b845bf8f5c914f046456146878c1a05cc2ec86270b4e158c1c280dd0832000c54f8a810bf61a1c8108a93125244f43bd864314ce1a846f792c08d0f189c2d3838501ba05cc829462782e6000c30686870b32168c313905328cd1a1e2ec957082e718342ec81730b32169c343910501da189e2ec80150c4d03b6076904b2bd11a1e0b985a30d0e176420c8fff0b9a17bc80f46018c72269a0b9c6870bb218342b1838508324d0c0b981791f7e07b4453860115861a8ca9d83c30c86301ca784ac386821ca40a984971f0518061a6860d0d0e2bd43679321070a18342ec856326863efc09d813d01ea0d34343817902e607b44538af508321b3c3008d892b8617ec80f4601a32611fc3008a0d15864dfa57ac6cf15e9229e2ec8563268605ec00186390c6e229a57ac96b14151a1e30685d9000628dc3438563268605ec5108779264229b48f08431153218e40434687800617642a685990b4631545368687153218e431389a78c6e021a313c00302f62bd485789a70c4e493c8024c818c6236ac68d477985b61a8c3bc9022982f320460b8a3b14821b8c00d4c179916320c5168c17144d322e5088c17142d320e8678a6310da2a82640ca37144229ec12690cc93cf19345058a371eea279a63ec2e107864b4a63ccab90512246a639cc790d761542632d2471461318e5038c7914f13166503886514d5314e50589f3128e289a626ca1313f6251c52f4c498dda1bbc0074c41a21645144fc4c39987229d261bca0114e6308c5328c37187730844324c3994062a2c8858a30986f280463c8a2e9863294c52789f722162892617c4ad2571268e06189a284df0edc1374c2d8bea29c2611ca890a7629ca3b2ca7f0eca2a02091c58d0b22048c0ea926f0ad1307e54385411521306e5088a1518da286260bc42b161517b652e85ed1411302e516853b145130161de8a52818303040434bfba40e28025f6ca4d18c2293a08dca5d05c628da01dc11b00751b7e36f8a36889f113c53d4be7948a275c545491194462444506445f85b6117a4b5c6a31a2e23a446c8b1d04be23ac5e2871711e61e044738b63264228cc5129247076a0f0c51182db06e20dec66a8cb1145627cc4b58ee697cb289c8a28a2897c311742cf8aa88b5f21540fe8656828300a40a085af060d1aee35d89fa97bb417c8278b30979f29343a18a0e97930ee41dd837f25cd2ef61de8cfd176b3b44804477f8efe21925adc1eb16b52ece2ce846500962dd221bc4371ce9) (ReplayFast.packedGroup 6 0x36c435882331692247410d957f19150f861f083248d1329743f38a5527221b5452d8bed14a603b42ec965d199a29442cc910918aa4dbc20c93c7098e191ca1b88bf08822ca43444ccd94aa1b54b2e87e701da18f42ec854d12a227244c8913d149a168c7fb8385141e315421880e105b628949e380dd249a54dc4fb837b109232c25f6ca5514ba17d436a87451252352449588ed125a1e0c52a8a5d0daa3c6c4a889c9132218b431581e903c614a449d8709141e1ad4a9089088fcf01a45298bed14ba1f9c4fb85f503d618b44588b631645325e2fa853b10f624a46728b050aa11f9e5f68a5d14aa1f9ca588a0e8fcf325c5f68a5514721f9c9c88a5a8fcf168430880130fce289264bcbed14ba29540348a5312a226445288605141e2c8c36a82db125224ac4968d4911da1e0ca9095fd0e1a446c7be94bc97db01a45298a4f0eb6296c5f684750a7629544a889c913221ac46d888991236247449084250ef6352447687810c8a283cafe8c9705b6084c36c86d7147208cc64d96331aba195a665c5a90b3a27dc6e68a5097db01a45299459149e14ec3588bec9993169c39447e780d2294c3ad8a5d19861f9c4944cc38bea2c8a3f3ca4f025a11d452a8951139226443bd8c09103e428450792231e2a032c32387e701a62d3a65dca5b196f31e45074c4d842e313483143298652297265ac531197a1c3c05282b10f35329621586b505b242f44748ca8979f2f3c4fb451daa523af425f851c993b1ad410d8f3a89ab14ec89c419185b6064464e8a2509aa296c35895fd1c4623ac1bd877b178a2ee438b820f197e296226aca2505b61d0418b895113922644395875b14b21c5c5d6890b121a243c114823111da2f343c095fd0e1a3c6c35a8529091613541da83ed10760ccc19d8193067a03d409989f6993b0b6c326922320f21ac452d875b14b219d438b890512162f4c4768ba515fe191c38691ef04ba462432841918006294c3a0831712a227244c886d70db2325c52c8717121a243c3c1878109aa06441c890fb0bf21bfc3cd85f72a61064636b86d9192e28944c889c9062e1d0452c8717121e1e0426a890d0f0624145cc86cb05b625446d88c9d19ee1acc35a86ff1076064489691310c5d32764c889c9062e1d0438b890f0f0213541bd890d0f06083c186833d13ee313c0f5904289ab0b6c76783fd0366135264bc6cd14ae19343ad8a5b18f2589451249338b3a1ca45128a0f147208cca588a5d0eb6296c3588b490816086c36c8c8b1266125c9994c8b94720b6c4a8899113ee36c448e8921190723b43c08c699b1641d46b44c5f8b3a012c338846516e93156b1280ec80f7254429d85530e62064c2a8872d09b627241488c8710ea1f342dd840319be14ec2de85bb0a02059403d84b281970b9c0658302989b1c447884c138c8a190c10b83e8980f0b6c64d912d09161e6c2fc8d8a91df18dc31c897c87930ba43b68cb31baa0f24477476b8ed6154a2d6d51d2305093e01085ac80b7016c1274baf8e56330a34bc3170d2d229e24d88a68c2312ec30849a78ade269a3d7c3170f5d08d60e88bae82ff044411a40e382ea526a043c0e3010d05be0b7808682eb05d4043411f823e021a06ec0dd010d036e06d808682f705ec04340bd817a021a053c0a7010d005e00b817e824f005c0934015802a05fa0c2c0150309049600a812498072864500842114c904765398a4f27ee04722c9c4610b3e164a5eec9f11fc227da5bfcd9f197905f6048808d096e05f25acca8f0be22a125a8c1a714112c562a08b1496471d1473a93d2834f27e40d38d5082b305645114b17941a3b0451d4af59d1a1632571c2db15a7387c6544ac383d6281a4eac91b181234924e7ca6313f22c5451d49a7acc251442be8c6d01fe27e24c3c82b17de514c63683148cb70edc32d89f093071e0c62c496f989a29ca454ca3f150a29fc9c68a50914f2a145378c690e59227653c8a4f0cb627ea438c605256d1d7652a8a8914322804343c2db1779189e2fa8a16834f17d44ff4039834e385c2ec80e3052a00e230ac86108ad184608c8341009e4e7c4e193848c1b013c4e981c68c0303a43ab45dd8232199a2eac2e11dfd1726061830a8b8b1d7484e45ad8b7a16ec0c5840315a5144608c83411552054c2e4847e8a1701a47fb84fd086a4afa128cee5182609420a9c33502a60544adf80e703d913f62d380ed0bb20e14073924c89cb0b8410e8cee82273d2408992e08997180432f8e1089770d0426543cb8856317a14dc85710be200c3cd8ad900ba2c8c2fb85491f9107860f4863082e70f0c4384159878628da095c9f3010628aa08dc96f147d044607680f380061d7a076c0ed02e6046c034800301e604443388159079604ac390858f0b1a41540f04159867e18e4673866124cd044608d804b01da05cc034800301e605643008111292e304414d92672c9a16b433584930ba9044608885dd01da01a40b9800301e605646e7863902360bd441f850b07960cbc25d844125020b74288809109f90f2e00183cb106d0566076815909ca000c08d80f3139d056609580ed02e6046c034800301e60cfca4b863919ce261cb268017272e1712095c4e501da05cc08d8069000603cc2f786150c22003c095833f048e499c31c8ce6825720dc095892d0f0605649ac411b914e044457180ed00d2)) (q (ReplayFast.packedGroup 6 0x36c21a3c2db009e0d0c243872d123624743bd8ce511da362c6548b6514c632641078cd3068d121e1a184869a1f478454c4d0b8d5a19da4eeca650d9a299a390c5f70c5d1ab69d586711a1a277450d8db1123624843bd87810c8a33741078a310e420cfc18880c3197e0dec50d82db1962280c3008a750d5a382c54047218ce22a4c50d8db1123624744768d491812226420c8a450466195c2208d8b05b6096c29080410e4212724eed3ab0ce2343435586cd0da21b4c54c8a191b62226448d891d12421dec47687812a1e3264823820f043627745218a19134a259416d8d8b193624240f48397056927763388db112421e0448f878314320cfc65f831106f6277453f82db1962382c50049dd867e0c440618cbf06f6000c54489a513ba11d42f885410d5a221c8358d0b10ad343654b86cd1539340e62a9496810318ec31e808102f62c9c2e990af001e493c6c34c83823234ca57bcaf727aa173c2e98515001d2bde0bc8af68c0f3efc3b446038c06181c6ea4c0b90f6352c5fb4b838be23ebc8be4b678d6a1912291c5f30a4618aa0acca23190628cc0ac8a2d1706282c6418a3315de28bc4f98c0b0d9628cc5058d310bde2d9c3ac4c0ba26a288a0accaef145e320c5198a0b000628dc0ac8a23046627cc38c890b12062bfc5b18ac9187e195c19385ef088203d407f859514552bbe64187631a06320c51989f31446302c51580ff15dd302e3958d030b6a320c51989f31446282c4e0894913120b6c0f58c4f0e360f041df83b71216243448788ed0f061e0465889631a1a343c0c983990bde37e45148c0b18d5343e41d890918ea362a686c28d0c6a02545184b83946e2e0c4eb4d03990628cc5058a2d0006056462789f299070d146418a23141627cc6818a27008607ac4b188b5117a37b46048781026e349418f92ca9a0f14c46404d038ce224943948a290b3a28ac5d595169907282c5118a2f13e608cc4a4898905b652c451b875b146a36c45a486b1123a248410d957f190533fe5808aec93cf1d044f34cf398f2286a671cce3154933be6b191cf28752d4e937961d087215a2233cb5308cd339e31d80da833306640e64ce398f228824f3ca2f13ce288a3eec6d90fb90b3e5248a97143e0b3ca414cd98a823362670d3051c7d33565458a75140641645184ccd93fe03445384ccb8a82489a65dca1121c2289a5a5c0f5169532de2a0860701fa15f2657c61d24960eac0074c9189da467215dc65705761942621c33d213930c62cc872918220d0430c461d8c3618725e7c46b19212bbe68f871c939318e431b811e932318e4802493d9bca01ea3c5cb6d0941121e07485a7090e436a372c2e92271073637281cd00291b96a3681cd002d15d6111831289b318ac31684d9195d0a8636b86ff2aba3e7a0c8c0af1fd50556276843880f706440aa86710542296c358872d123e1e0c2ba8a5300f6332c394457580061d7c150c1910542182c52942a18aea01ee1508a4f032201ec51c81550bfe27dc29d85b512a227244c8833f144a4f1c61880d1112620945a789168aeb0a84527853b0b6a064403d8a3902aa17fc4fb86710e5216743ad8e910ae917fe1a089188aeb06440aa807b14720a84527812d03d6481c3168a25116a0cfc62f8c4319ca0ca62ba855282ab0a845278a4d0856055452e807b032228e419484bb179d0ca60aa8a5d149a0a845278a510bf6354445a8ce515dd055652682a10652293a03dc19100f619c452682a1149e055452e83298006294c1e586b128b105561e1819100f619c42ff407b82aa1d7c194815514b601ec1508a4f0322000c529853b155a317c526432980f60ca44fb415580f627dc0aa8329865229420aac07b03222ecc03d875b13ee293443288bd0f020c5c41f92cb141d01ee0c88155144a47649638a51149a14c403d875b14ba24f43c588b080f70a845278a5b0ebe000c52985f100f5055637282a103220cc465b8a5b03221d6c18b883f05ea18d40aa46e58542294465b8a5b05c2293c3ad8a5d1dba2efa305c63501d90a861508a25141e0644372875b0c162972372cc7914b517fe31a86e48543064415085ff0f4b4b1c30645ff8bfe017c1508a3913ee07ac507819105b60ca4528802f149a010c43288b5117a37b46048781026e1e94692432981062c5419445ff941e06444928a4d13ee17fc3ad8a5b05b62286358877e8bff0a840c88925149a297451c8531032219344a88991107e020c96585ff11422122150c191067e249408a89f7054229342988419141e3c7443788b710c9045619f89250b4e03a40278151090e366c08a81ec8543064465d82a1198731542b54c43867e091462142a183220cfc4928a4d0a621664528855d061e0c441bd82a1254a385c5298a5b0be2363c3154cbb8322322e2b48c558c7218dc0434c4386662cc40e9812497db18f40434b6f8ad6158c2d38d628c1718d49bc45ff88ea1b6c8f788e711e21e0c36d85ff16c6498451c81910c16310c52881eb097627da499cd9311911f9e2fa8dc9198518462d0861080f7354445a88b319ca2e64429807a8d13076c6c441c790ca29320c8ca0f0d121f9c52a81c70eb6064452d92250c1a2dba0e3cbed13ee295450786890fce1d6c0c88a5b197628e46d892250466246c1a18c091266349402081c697db29545078689025a1d6c0c88a5b1472) (ReplayFast.packedGroup 6 0x2a1c29881eb008603fc22f813701da1f1c55288ed1ce232a222fca87183e3a4464043c982a629b41828a870a6229ec3af80ed1db62a421a3c087061d0ca631c8637010e065a182c00b0cde0c145ca847f0e52167422f80030eb64eac1e483470b920ca453a8a671b7e2a72194c32914f227ec52f8bd90cc322cc4324329879218e457e83288b934eac3308be518710d1e9d5834688bf0c1400587290b3a16840058305172a054c41b434787920d1c57e8c7287932db467288b312361cb462c434794f227ec5b290c4860b0c141e4845f00060d1c9d586db0cde002c02585c90d0311942ce802b156919864638af316fa24743968a8f146a281c8858a78868f117c00183c9060a1b6c369866f18be0d1a26ec5991a5a32442b4445f8ebe0f2618286db0cde054c0058bb307920cfc3ad8b17106d0f263ad800b02a619bc1828bb307921b6a182c6db0cde054c0898343060a1d6c1e4ca3714da1de451043058ebe19bc08983430db60c145358a350ef2287a182c6db0d4a000c1a1866f022612ec368866100f651f4182845f128a26f44c28a171422283450585311c7e2edc98e88e3136e247448a868104ca06bc0b1815d127620cc1e4841b09b9117e35282db19c20fd46b2845e8cc31b6c3528003068619bc08986611a36285a182c07b076e28341828ae314751b6e3378153153e000c54586db09760d0c50d8a310eb62a74330869507391b6e5018153153e19bc3ad8a9d18be431c533466f82a6343c337875b1a1919be33786cd0db633cc82346db82a6343c366800300161b6c501834323b233243948cd30b52299a36dc1531a1e1ab40f586cb0c6618b438186ff0bde1cb43ac8921076a3eea356c8b30d572e646d8466f82a6343c0018a9315121a943558a010cde07ac53f85f10a822c543168a4311662e6442991150e6616f452a837b02ae2fd2355c6ab15261a940a98d0f00062a240059047068647643948a7f0e5a16a42f8891f233e2772355cc79143119be3668a1914021aac33786fb208d1aae3668a1902a6343c0018a890da21b4c00587290b3a260c4ee466f82a6343c36586cd14020b6c352833f148619bc3ac83b52596348c423466f83d61b344d289650da617bc337891f12421e0c3c08c9507fa326c83a899a8cdf1b34ae246618d562ae448d8ce50ef61984365800b0c6e1ab4337820b0db618745538ab520c2280c62089fa8db7247c3c1891510a215bc73683d9058a17bc1bc815728da40f42c88f910b3a4ffa356c6cb15f61aac55c891f0f0611ac232800f1cda17bc9d58d5119751aae330904713e628c492881131a36282a330c12d0d56198482381eb15d6258c316859d08ca38ba330c6ab0cc2337a355ca311572198648f89210f061e04365839303d64bec1fe83b50e061d642f7862e8a6b0ed43c18f92899714ec42a43cb809600ba0a9cc3300161b3c07683cb0d561d04265888502a60c5cafa85350bea27844b489a90db61b743268a1b00960b6c330802f0b462a046088f730d5a212445a8929196218c41cc8c8d20a11ab610e854118122fbc8338257196e2d52330c6cf2749054e5f394b9125e1e040a944cb81da1d0400583cb0db61b743678cc906820d0c50d8c7d1ee50f2e07685350db61b7436786ab25de0f2c2658a810cc217fc68e935e8cc317d429d89e113522f9c52294b91252249c4968b0b091a2fbc4298783053a3d5c0838e950b75132e07685350d560f2c2fa86cf0976044c5f390d726bd0f2e076853525de14ec3678741110a57d42fa862d240e22f47b98781007e4fac0a9d2cb1435002e1e586cf07961b6c36e86ab1436347c00586ad01da14d43388741009e305c24385a71ee6132c5408c7d068219840a9833301ea0ed42464c7d843a0b6c4f0896913522f9c52294b9125624bc63e88ed0f020e3c60344cb8b4e132a68fc6ad01da0f2c29a87410d5619c402787110a7615049778d1f14362a042cc8c17090e12ec7b98be7043a52b2693c77b1c6514d63678a8a886f2f4c5b685350c8d002e1e58741001610dc7b94d1f8d9e0f2a60bca8b0bea4e9221bc6ad007e01ec1e586ab0ce203b43678a8b0bea3b7c21b400b87961aac33892ef0d9e286c3a08a670016280c17a86ad01da347c25d8c169a3f0f2c97786ab0ce21ab407686cf15162a045338d1d9dbe3b6a685c5a7034603740a643cb87961d6c3564cd38d9a4fdc5458b7915012d061be92d287972a7c68786a30ce229b4510804f0d5a03b454883cb14f62d048df8a08977717c45dd4b41890e2d025ddcceb14412c5e53686a314422c5c5a0c779146d2c5e2cc8a6d0a62288402789d31412048c0218441090637ec47583888d5b04443564983808614c466f891b123e37ec3c184831e3a3ad48898d512a4a10045a084588d5b4eac3568983153a299c6698a1a9307342c9d586ad1306172668d8a1f142e2844505872d1b7e226448e891f14261064476878310ca444c4f88a1509762eec2e48b169a370b6c68d8a6b0ef228d268dccbb15a72b4c66f49838d5a1b4c1a3c04f068e287c5088dbf1b62284c48f84870f0621944f84347a756013c1a38a8f14d60f2c2988d8b14f223c42438982968317dc5a0434785b60d1c68d877f132a25546d8891b123a24843bd88ed0f0232646c592cb196241d4107821b06f6242465f83c1162d346e4fc8cd395c6))) (q (q (ReplayFast.packedGroup 6 0x10c2208135083217b433380f5090221cc3e58c8e826b04d42f6c635013d04d609a8677186104d62cc81350bda41842c881d524de2b1a2f6c135144228245368043088217b488485e1154a14c46fe8db08bdb11045368a09083213b42408d2d10e6030c3e58c0e826b04d42eec59920c216440ea8b52826b2884504859914da010c2208531090621a4439886f16521f2c45b89ab08d210e42b480c3026a03d466b858e8a6b3adc525446381ba159a1efc1cf002904fe31e8b39010e0c4a09bc37107aa0f4c007409f813e24744768a9f001650e4510409f826e1d7c53d813f013e288454f8a9901da002c1ef8a87183e3a442318de714d9118e54f800b0b4e118a1efc5a707be118e35190790ae228da1efca990b4e29b402781b714960f262ee8ef71b12262c853409f827e002c54f8a0914420b6c1e48a9f001600fca6d81eb0d461c2424788eb06f61dec04f8cbe827f04fc53d415381fa03e4558413f827e19c4536804f144203b45488a9f00163ed43bc88f1146e1e0c2438a0908c6444c543413f81da2a7c005813f183e2e5451083df02a504fe510813f07bf117c50483df14da168c60883c888c700bc53683df9f6a0cbe45588f0827f288409f8b9502a7054c01f91d900be20fc504802f25962e5c53641538792288209fca21150e3a441e4803f0f4a17b209bca9f027e054c2a6832f153e1a8c510844f00160f7c83c813687bf2a64a6d803f12cd0cbe0058a9f2c7629b4510832f07934c8451b432f85ea4b1c197415399be2a9209fca9f19be19f209bca37007e01ec19f8a21089e2a4435189ed12ea26d468b88eb11ce1dec75786450bde3a44107962080170c140a9813f150e520409f830502a62a1c0018a81026e19bc39586a5001628fc2ff87ed13fa285419f89250e5a229c49080c30f021a3c124c37b1831002e182813f02a62a1c54086a5026e19bc0058a15237201ec28c8249255218e431b800f07b6038a124c3170c72092209fc3c9026e19bc0a9813f143628843528003142e17c41ef8a0d0bfe236c4f843df8d4a2c544f892c714160b84665413f87be000c09f83c90e5604dc182866f258e4eac63c8a2d175627044c48a310a82221c25782db0e5a246c48e891512421dec47688510f02362c2de8c990a5e204c05b895b05ad04fe09f83df05b60f24182866f0016118c00186cb0a6a26e45018941130227fc36986d10d4a337c2a085f1110e248466584af0f020bb41758c9b156114d600180ff03d62c545458cdf1236247c29a8ca68a33024404684b71cd9118e522811b13ea430466f43df9fda0f2209fc3c90e5603cc1e4872b0ebe0f2439581370cde002c36585ff009614641eb83dd07be003c23192a927560cac4928b8b09261d5448e813f0a3d146633781370d96002c2ff804b060a1d6431c866b11de13eca4b86f50b4602441e4830502a6225427d850f08861cac09b866f0a32401403d947d25022d743d38cd48cd70cec19a866b0e4a00aa1e4c137060a19bc0a9800b0d9619f41e486db0eb62a743ad85ff1586131449285a3067e287c51a9023043a157c464807b10024b641eb90e70dea08a427d833a898b17fc5038b5914f2131486988b5117a28d467287811a22030c347837b1832287a36dc1530cfa0f2409b83050cde2a9474885ff14121b6c53d90d3065d1b6e0a9866f026e28842ff8a0905b62a7c1828925067e3dcc811821d0abe232403d88010f02439c65892cb04520dec1da8d7c8cfb000c0768aa487930c140a983c9183e1504330c75b151d0f261e4875b026e0c143378153153e292c7488a210d46139451b92c7007e17b22e4c8df1e3d0f2654e866f026e2a3c52483c9146a4b1c58a8a0687930bd4931416994c22a145568a6e826f0c1409b875b0cfa1b740058305026e17243ad80030792198454e9263068633240b446618dba19bc09b85c9000619343308a6712aa28ec53186a50be21cb4665888712360bb41758bef1d4615e2330c13700061724182875b0dba0f2433086db02d11986356911287931b7409b80030b920c143ad83c914d629245ac8a071586341a1e4c6dd026e172400189cf079204dc2e486dd0006273c33085f119be10f2330c003123e1e0c8898b990cc227fa36ec305026e17243ad800302a6225433e854114c62a3c36d83c993fe0f2450b46db95161a9453185310c1a285c6388a2c8cfb2a045308a850a621a9466f891d11da4aea2e4c1370eb60c142e48153112a04dc001816982d219f453a8aad153919f633e8a15142e287c5ab8cde8cfb14c416d86db150a2a3c5ac9113116622dc42988ed0b7619f46c546db8d4a2b4a0b4ca67132a273452f8a611422298c53585f119be246c48a891f0ef6339442887831a2216f47be80ab02d1172609b8003060a002c22f875b0b92299c4ca8955139a27e45308a1114c629ac36981eb05b617c42a086a50c5a22cc45e8b9910a61e0439985bd0b76402483a8395037230ba2e4c00b026e1d6c22f8003060a14c42e48a0313e227f44ff8a0722261a942efd1bb116d17262988003060a07ac1e48a1b142a285c2f8863111662e6466f875b143d0f2629888ab11e2177c6c54137860a054c0058a6d150e0f2409b845f14121d7c0768bbb1521117e1a08cc8826f054c5368a21009e0f2454f8a4b026e282424387791ee504de16d830502a6) (ReplayFast.packedGroup 6 0x26643e0857b132a1aac4d2803322d217fc4c0470b8f821aac4d2857b132a19c4018803308be1bd664789808af715ec4da86fb133a17ec01b86fb133a00cc2c0889b10de11d475a457b88ea1bec4ce8033006e000c4d085410be215ec37a889a8dbf1b7c4da46fb8d56269438586fb0c16268237dc6ab134a1d1c4ca8c5f0e8e2654385875b136a17d435589a5006612ec96386fb13191d1e385875b136a1aac4d2803500621d1c4c084bb131a26144eb8b0d1a491d1e385875b136a17d467589848e1726144d886b1006a00c44ea872c8df71cdc4c446f590de3ad2355c985006a00c469287f716525472283c2eb187912f64d78a7083970f6c1b98e350c7605d20b5c27904e605d40b584bd00e105a6046808f026e2b5204ec09d02d1065643e84b2813b15e4355889681332a3c5248a07162a2a1204bc61d266d012601e801f1ff6012203bc03d003e00c456e40758d9a4202039c639090101560b78070807b26f404c809d007a36e4486403d807a1c644f24053809e121a028c5a71dee36240e581a2807b141c4f4819500e601d4029807700a2015404b8f010daa40644738b6311d635246048bf71aa608a44e2803d1b6a417a283c6ad2a49026e2188562812f025c28389e4812f18d404b820f00a601dc02a807500a201cca60809b013a3d1c60488eb00161a8c38545078dea025e04b89c100a601dc02a807500a201cc31a94c1202e2fc481141958eb627b204bc6350a0e279404b831306f63d3442588ed0329025e28389e50c6a025c0cac00b2031025e0ca89b90186025c04c922e832b18d428389e500a601dc02a807500a201cca60809b013a0d0c48c80e9139a2744005870d032a23aa283c5070186026c04b80990e2e242c486890f174a2f343c0825b027226e407489d10df60c3419e89c52a560c641e184d512e51bee1bd8f4c8deb083c38c89311e8d141e189837b0e322f0c7a6422da00608b432b850708a91b9ea3685948dbf000c4d04405880a215236ed1d122d63b9a36dc717120a2db47bd8ddf277e42e233ec4311ac615a2337c0090626030c60a42f985f23812335c5290be618aa07cc39901f216b21c3c38704d117b621a8f848713165c9998bfd0ad2262c025808700e211741c445cd880612ca2e5c4571dc610ba2bbc5f7223514d617788108a3b14a4284c6d1156d13964878781178a0b5468483b90da6098c3ec44c78e220b9485c855089531e5c3c9880b0eda100c8c5868b0da6099a10ac2150f2505b60d481a502da131c060448181ba15a2236c17b0ba655a457b424d8e8a09343a343c5aa421b9c1e28df088b7416c54744218bea238482d8a888793395453a424d90e220320a0cae7145504d660c8a1481770b6c50b409f826a05042d18a21017628dc10e809f19c60934464864708320f2403d83af8ac6385c1d183ae879302ec6f243af84e618ec1bb863d017a15a2126ca21017628dc2f68a99028204d404f8ce305b6087440088250f02439c12e89130466010403d8a4b0c76093470b873d04e64b3c1bb83b507aa18f4a3692cb1a162822126c5a3049a0dec95f8307086a4652126c63b249a18f407085668283288409a80bb146e17b4034844f14f6093417382e502821fe453d821d08ea27b44ba89b505b6097448b842d084a0ebc56c88232296319a1d7c425169e2b648a54141843a27b44ba89b517a62f5c3238f152142109485c80d30281093651080bb146e17b453d8069089e093436f8341089e29ec36f8a21146e093454c821d13da25d44da88111e22320c45f88b10fee225c4668a871d22337485084a9168a1362126ca99043a292c29a82e104663c4427287f704ae23343808d52817717b454c813514420f2452582330176093450483af12be20fca0143af807e1d7a126c59d049a1d7c2b8803f089e0eba05dca210792292c54c8233026a02ec1268c1f0ebe00fc1d7c26f00f509361a1806908b603a461a909c81772a1c51083c914962a644f68975136a28241d7806901762a9407f823305b61ac41268b490816239c422821b0db231a205dc1350b460f2454c803f01760deca5443e1916a22f45f7878100ce32dc8be84952a050f26b12809e871313a424e424d96522b243fd824107c104d61268a0914da28842408421146e09345048a6d026a288404f8ceb1d220e2431a83c8871329b45108ceb0bde17641c485cd0d423ffc28e442194da28841268a09043a0ae21c4ca6d065e0e2215cc42111561ffa126c2b9149609343068a371442169c28440e78ace158c0738ac124d5093653d81350572292c5368a870a62093476d8a91079a01ec68a8889111e2db4564886f116622046f085771aa10f261e48a7a85730ae453d813514da17b41e4c46d15310ae622f85ed0ced04d602781350b420ae453d85cb09760f222e5ca4b009e04d415c8a7b13a628dc2d08a210a130b6c2f68a99046608742ea8f588573027c2a6824d057215442e5844e857304d453685a1111e2db443788b31bc235442208e2e83cb38c46a24135826a288450481eb14f629b402189ed12ea26d4298824d19d63c7443588731bf62f4c5b687cb10021e044758c9d03ca323c09c94f51a4a10849658fb501520ae410985091ebd120616d88a1154904d65108a6d1412010c2cc81350b22418407a85ef03d6323c6f688b50c5904d65108a6d1412)) (q (ReplayFast.packedGroup 6 0x1f0c4068635075d203650b8a8b001625aa1d7ca17007e28b410e834d013e2a2436a896b0e8a2a2c4948d27075d1f0e50b85ef1d22543431e8a8b0ecf002c99045c7813e07945388a170b4e117c1a0851114fa3a442e38a630cee1de425e45c7942e0874538896108ea249454486d511a2359a1e2c09f180a01ec22d8a41142e0b6c4b085c715121b541e28ddd125624bc47687811a2e1c3435a848a8b8f027c602807b142e0b6c2e38b131459171e0f28a71142e045419f89ff124a22ac965445b813e0c5c50b89d50786116a0f2c09f03ca285c40689d508b7491c25e41e58ebe116c04f81e5007e004c01f807b13fe285c1de92cb108a2d8c3a18a6318be521454441e5813e116c2a68a1712c228b40f28a630ece27fc66685c7088e2a222e3c2db0daa171c83c87c3108e233447486b522d2306496595210e1a06f41c887a68ecf12ec1a08c8283cb153450b847503ca18444ff445b813e29f4748845b14c610ac89e901f151212f631a8a8a88b73a4453e809f097a2a2422d8a890daa285c4b083cf145a00fc19f8b23107226521e7c6d5216a0f3c3b344bd9d22153424d85ff13da0cfc25e49ed8bfe27fc04f8e91142e27b407a875f14f600fc5168337066a087411483b521ce2f049654a7b942e01ec6028a37a6ca39d24f6c9ff013e29f47488f6717de372a333d1091a5a199c2088c2493d31e243c84621a212188469649e58b3244244c585ea93c726043d349e18d9644ba455c84d1156298a4eaca890daa285c520880d13c512dea6c8c6c857f024404684b683ff07f40ff82be8fe71e443f9823c831b1c4459487fb0319274e7e48fe7073104360f58c8f021a04e24e8c26304c2254a4e7ca3b13f2485453045d18bde174474846218c42199a4d9c9b31e123b2a4e6c11f230d23d604388f524a9271627690250bb9270643a86aa937b33fc9db45718b4615c24dcc1e903c6254a121c1e903c6090a4dbcb7f1c7126d630d924a91f301bc47c482f87ae20bc5fa49b1810e159a4d7c73928ca2b022d5c5310b5632f24d6c9fd1a0a29824d5c9f5141a046c6758a3a93530d145ca49a59142123a161c2c32a9d04ae0958a22934301ec1de8fd317b926762f785f519d22a324cdca0115122c54521499983e6021a062c3dd01891b3e5108cfd141d19a647588b517d232a42e7c1e31141040e3bb81030f2909d63ac833b0cd2092a0ebca2d231a294a0bcc6d519da1d1449489271a92236432884ff1cdd05b600586ce828b051400740e382fe18ec071414587aa401209ec145027a15a2071c17901c6173c2ec80f281c7038c0eb81d5298a05b47e140e3811e09d40eb817906f2083407146cf8d9e2a6a25fc2e1284505b60bc8373211212fc596816d00e1265619b833504522b924c6c6d918dd174e0bd85d28d732a0c9ae85f100062a3235bd5830b1d15fe0f481e32c5e1aaa0cace3b0fb219420c6d5990afd01764298b9919be1cb439885bd0b761ae435b818d080e13fc02e819493131db43c84315862a29fa4c2c86513f9020e0418a608827228420949838ee21f4a4c0c3912b5925ce51585411459141e36a850692cf1e5435549658eee1aaa467d1490c8d1b6e53f8a8917422802283c2330e8a233c49440318062141a01ec031007a1b6a07cc03d01f1131e01e8031098d12a601e80310951085601e82148c0700c401e860287c300f41f04153806200f40a942a1807a00c415044d9806200f426c47dd806200f43ee429b806200f414d4955806200f465a4953807a00c46174943807a00c4609493b807a00c4603424f806200f4127405b807a016a30bc03d0c2d24d60188bc88bf300f42fc4931806200f456543e9807a00c41f44909807a2b3a2e3c031007a171a477c03d00622d3a374c03d00621ba2470c031007a42e20f7c03d006207ba159c03d05651ef601887bc891700c4245421180620842121c031007a090a2a2c03d00621512016c03d00591ede01887b691bf00c401e894291b700c475f45ad807a16b23b3c0310ecd086601e821891a300f40189536879f00c401e83ce914f00c459d48a1806200f449d488580624cfa439c031007a3e7a438c03d006255d2435c031007a3aea434c03d006248021c6c03d00620e3241dc03d107520de01e803111a120ce018803d1d5d208e0188f0685af00c401e82d6901700c401e89348c1300f401886088fdb00c44a941c5807a00c40e247d9807a42523e3c0311e151f06018803d1e7d1e9e01889088f3700c401e8ea88ee700c43b940078062001a3b8c0310ee11e5e0188cb28edb00c43b6479580622b623c9c031007a2aba3c8c031007a37523bbc03d00621e6a3bac031007a1dda3a3c031007a1e5203fc031007a01fa385c03d0ee91bee01e879680bb00f402e46f5807a1e4a36fc03d0f211aae01e8c868b0300f4778457b806200f462e4537807a2aca1c2c5d92a5214dc1c24083810627e2179c03105e500dea258a58806b036cac1814e806708bc11d8a188063261401989ad0e32242c5d2803500623492019c0330ff61bec01b899c80671f0448a857b132a1bec4ce86ab134a00d401986f5131a1c2c4c092c713120b84192882b125216045df89b48b031d6c55c89b0806f00cc01b858122fa17ec36f470b806200cc64746f58f821aac4d2857b132a00c4019870b13124b1c37a470b8e16) (q (ReplayFast.packedGroup 6 0xb3c0af8287000607941aa86b50d6617542c58b59150a1e2c50382590b46374c608804b088248a401592e3076a0f5c5c94259950a2d644b88a791ba6114c2288d57116a33945f78d490942096406780c70b591e2e2d4897a8b1717540af8027152e0b3c14389711ab20d0419f8a07143e28d49ba82db0b1629e4631865581a2245c449882511dd162e6ac92d10b3a26d431e80c524525434220858b067608a412b8b0f0ca91756013815f050e000c0f287110a8214ec5428a791ab216744da92d1067e48a451a937508823be44668ad086ab0a1c3a085d50b3a168c44a83548bab057c6088f3486ab009c54b8a8500062d6414381e50b4616a46e98a79140e114c6ab88b5116e33945f788ed094209640678210859f009c54b8287000607943a08971059e281c1aa859d0b462d645428a79112a05c45248ac31aae481c45a8a3519ca2fbc409833f09423a7c12c8b3d2c96033c1bd800b27562692262c8cd11d2194471d842309131e5c7f7444d90aa203c7bc881520d2233447488dd2afe100440c8e3b0846184c1d74355804e057c9d5800b152e12246089564859f057c14385a90e52002c1a18488804f0a1c01392c7059d009e0af8287000607945038ac3059e317c5ac8a8506aa15042d18a1f009630445249289055e320444f85210f961e0425280272596306421a80c3076a0dec5c6874e86ab0a1c62f8a851586000c2628098859f18d4226417180062c540f2415f850e057c9d58671152e0d54ab2415f86aa000c0b88099000607940b88a850a822d643918287143e0d5452482db0ce22a5c119897104a20b3c36b86d90b8a195c22885d5109221146048bef21ce23f410782130f0a1e1c18887970eee030c08082ed02be1e622eac2870ce22a5c50f83551492000c0b88b59150a07942a08251059e1b6436b812d0e460b6c119847519361ddc31e8785126e011c06180e91a4a29e43c587f88b8b234c46a881710021e0447e8c9b13d10b3e16d8d5311a623546a4881710021e0447588fd24d2326c3868785077e14a43bb41718e460a1c50f82db06aa29243388a97000607942ce82cf04a20c0c2e2803514f21b2c29d8d53081611bc4668641041e2db40b84303949208cc03d949d157900d657d81a10c7a18ec01a4251943e292416d8a97046625c451a937505c211bc87382510dae1fe43fb8ba526e62f4c5eb8b291592212c66e8d790606195c7008c9b0d660e4420080a90b590b3e143859d0e46287c1aa8a4905b619c454b8233000607945038ac304921b2c44782cf146a4dd417090e702861fe42ea8a78911f292403d8abd076e2bc2167c08b15f60dec1fe863d109224dc6a4926f16f6195a124ca07143e0b6c5248a971aa60b3c23788d514b64dd43c0824901150d561438671152e287c00181e505b61c8c4478a850a822a9c54e800b27561134a4588eb11d2239c4798d4911b21e0456d86850452417c8e98811076a01ec1aa83f4954f0a1c338888f150a000c0f285410e46287cb128a35154e2e8c03d4aa782fa474c535c63d0495223e4478723050e19c454b8a1f153a4eac226948b11d623cc3bd87810c8a083c65f831106f630647058a06911f1c8c14386710ccf18f431d89cc896f287c51a937505b60d341be8913172620845eb83bb174a211c3bb825d18324042226c00b09110a1e2268a6b050e14c400181e51586199c5428541096d199e0018287154e11343268a6b140e14c44dc888f0cce4eaa553ca7918b2308455f49b98016199e2cc8667137213b430c8569154b18f44f2c63b010d26e6001919d13c912de5ac84b71509223e1978706889b2a5c535863500164eac80d8287116e3162143ca6b000607944b88aa5152e0a1c53c853b089a2afc630881d994a2db435988b305411136535800303ca0a1c53c853b0a6229ac55f881d18c2329444786b311da3ed42264287954a2a5c00181e5154e002c1438b59150a53ac2a08dd2850f2a9454b8aa714d614c454e800b000607944b893ab0e0e23ac47488f10ef6352446c8783173e2c743228287156217bc30e862f055226e2558d4e320c12a9e5538aaf89ba2ab631d863d01b92a9e5358aa5152e000c0f28b7115092a965358aa7143e013c2438a350ef22a92553ca6b14f2000c55f888f15e64514552c635153929ee474897e93db0afc3ac49d59f6a387c3984985930a29824cac9951d2217ec16d85ef0d621cb448e892111da1e0468b8d8b0d961d641da90448d1f066c0e6419986f60e0c347807b07ae2fd40cc8ba8932b1cac07947c3892a29fa2fdca15092b17ec2f8809f00060792086c043092a1f0c08648aba4f64452081c717121a1e0c48594432afe0a74217810310ad222e06192b49073178c24081838bc2385c2ec92bf0306551a413d4fd066d20366d88a848f871eec3c8472fa6061c62330c21d1701171e003885e875f1b3473786851e361c2414d906a83cb07943308a1705b61ac44b0872d123a247c49088ed0f061e0468b8d8b0a5e116c1d789fe88b7355c22d907520120e5436f82bd0fd90ebe358872d12361dec50b8c79145a0d0c5dc820f075e0c4431e8ce688b752dc397413f8c760dec322820f027e0c321e2c27312950ebe3588a170016209c68b42b98d6245620f2c75f013e07945388a170e2a116c52083c5069a00fc516821d0b8e27fc15c8a631116) (ReplayFast.packedGroup 6 0x2761ef837680bf01ec02e818d05ea3fb400181e50a761ab4315866b0a5e017c48d891519ca21442a885bb08061ac409383050cf612cc04e887c824f14ec48a88510b76246c672855108063f2461581270d5621d441984b2824f14ec48a88510b76246c6728551080630ac1c5809d10fa12cc2bd8b18813b1ed4167405f974e01ea02ec72b00ca0cc40c6899500ba01ec17a94131151017602f818d1fda265419880650006153402e8a7f14ca266c6a88151068622d41bd830f018623da02ec05f066215347f689950006079429d809d02a235445bc8395116a22cc4ae8d4911ee01742d78258813b017c5308fed069a265400181e50a760274358812e80bf017c0058065066226540c68fed0006079429d8db11236247c6728bef1a921e0c09385a906862dac8be85530c5a03d406181db029d049e6d8891f0f06246c67287cf185615dc1c6843c80bf049c0c68fed132a000c0f2853b0a9a19ec31e821102e20f142a9855101861064187894b0626017c037827305461a7c26f87a10e4e124a1e2cce50343246c6d841279fda068437786ed001e0f6c2a68003031a18f433d8065132a079410881711cc20dc409383c482e30d3429d837b22f61cc4267891b122a247c6728bef10a21e0c2a985510b7616f43e78f7d1f2a100c27b412782e259340ec812712f908460c6863d0cf60d0c49b80c301b60ffc3958fed069a265400181e50a76154c4448b6d19ca1fec42888b3123637dc2dd85bd101a40047c484f683431cac0c68fed00ca0cc44ca800303ca14ec2a685e52b9e08442d483430d8636c435887290342246c9138887232633942538497093213cc8bd964a84231b2c108441d8c561f3c2908cf51e3d084620e89951fda000c0f28db10d62247448f88ed0f0615dc3358f7d04221f3a20ec99516da3394459891b0c5a337cafa418d831a01947f6800303ca14ec3588c5b097e489a0c6c18d0ade0cc40328fed000607945118a2f1292102629d8db11b7e1ac462d891b123a2e64913889903f23524476957f05da109421680070f2e108c262887d0f261b342fb84b3110d063619880651fda000c0f2853b0e562654204841d144628bc4a48db10d6248ac48d891d122a221c5f788a72afe063427f83d10f21107629d8ab91236245448f8ce517de21443c18c2b0aa634547bd917d0b7a18b47ab81b110263a140c582e51305102651f8a2b1d4e2032198c331081226540328fed0006079429d86351b62246c48a891f0ef6339442887830aa615442de87cf1aae3df4055829d087a15144f844098662012c20e8408884f23b44bf441d8ce21a02198c54d081219c419889951fda102433885a90c6a002c963800303ca14ec31c86372b8636c448d8915123e339442887831a2234542de922d018610640ab852113be030204ec54d0e560272204c635001636c470f8302825f3fb400181e50a761cb4443891b123a245448f840719ca23b442887830aa615444bf85bd1efa02ac269800b0cf613da032c065025e36c448e88ed0c6a17fc00583038d6225fa097c0651fda04bc18183559e4a1872181cfed00ca19b4097428185021874181833f1752276482f4303818a0bce23589c90b2904be6d8891f0f0626543e7862b0a4218b47f6891b00ca14c400181e50a7633942a8841917de04bc78f89f908824a020a8d4110e6101960a88fed00ca265400181e506f607fca3e8bf502ae40f442889151b6107fe001819882a33fb400181e500ca265429d8731122a20440a881fe851321ac17941ff8a761cc448a88510b7a02dc2dd891f0f06246c672891d1b2230ac2a985510cd60a740c481af08060b3c45087ad0f9a21d43bb8795031612cc36983b903fd05467f6800303ca01944ca853b05ea3a1403d83d702a20cd407a853b0e62364448d8915123e1dec6728bef1a9221443c18c2b0aa23dec9df917d0b7616f4335829d080629fc0d790a10b5905461a0815080cb3fb403280030a9a054419f8409041e0664b128bae82a33fb400181e50a7636c448d891d123e248467288ed0f061e040a8917f051227c20a8c9f3141625240f582db0d623a7c319845b0e1101962a68611068211fc2d081191c1601940a842cf8a76246c48a891f19ca21443c185530b7a355c7be80ab01a90a9604f81e516a217d48858664831702ac0c58164850f36bc51d42598a762db45cc8853084e15443988cdf083a064c37a86ab0eda21d4280424993e6289c514819f987636ba0b8c19f03e1057e25784ab04c2259a04cc635001500ae4938853125233942a9818b0b79009e3af82cf004e2a5c0af828708ea000c12486cb0dae1b6404c831702e235642ce92d1067e12dc52d83d70c7a4b648f98e8b005609dc8af845d20da05bc73582a504a3132434f4171850e057c01380990f162a5c12486d90dae1b2c167847502e2168c608804b096e296c96c863b1d1611cc0154171850e057c01380990f16281c5428003059e2d6453c90d32c4a28d204cc2871492094450380990b3a05c45424099804e057c3948251140e2a5c52482cf050e000c50f804b01320d141198b7506061104045865706f6213c46a4251804e057c12882868493009c0af828704b2092450382518b521ca41a18250849309641aa812d059e009c12443559492009c54b800303ca2a14157889b15fe198a12cc027152e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4143ec418f87821e4a0b3c8e505d60c8205dc37106f20e940e640ab81760df41a680ab180a2a441da83c7121e1e041fe81670bde18a414b875882cf0f1c48280ab07720eec5eb82e306fa0c044878781121a1e0c4b083fd031e285c77287a70c5504fe7be813e81570df40f28a8d078e243c3c083f705c624145eb8301031e0fd46558c89106a25841af8d3d03ee06bc05582ab1012059c3e9870b0e8e149428443cf85aa01fa1e3c1e50e362a321c2c425006220421a9c91b122a20ac5b1874911710c1e2b18567086a038403842b78bb218ec23640f1819616942cb80f0850f27d40208d31148d01fe03f933481e301040788a46842b1b4c3c940cb9476010452380cb1b8227d2065c59b0236032c4868783228505b632b82bb0fe504fe3d3863081e327d4077c11b1a61032e93980418082032c5244041827e03bc5218a0d056e29243a080f11482255c4948d492a4224bc3c0892d0f061b8c143804113ea25340b68e17050608549658c19192a00fc1e387a70722288a0b6c0ef056e29243a080f11482255c4978781125623b452186d5141a01044fa8d171f963062078c0ef14860adc52486d5050e283402085d901da05b42d18ff7086a0e14511834520f21ca435080f082db0a1c07780410c4205b215bc0ef223d0a1e0778a3d006a292402089f500d229040f58287007e1f9c09f4287808203bc5068a3d13ea01a4520853b129a288caee821d0ca9093e9658353183108565258a0d008227d451c883f146d05b602089aa81df283416d8041009627d40658a4901de28f40b6802f124a1d6c51f8345149600fc51c883f176a42920b6ca0d008227d451d91bf0c6a51e2077c0cb1492283402089f501de28ec3a1813f8eb6292a077c635141a01044fa800b28f2345c4788c5f0f06046c6ab40cb808204fc20440418196010451140cb81de1c8c06580e90c1a15c41888a49041e316a020ca0d01de01041e740ef8196169c0778728808328340b680410c6a19da020c723141a087416d875b1496032c2d3891914861b5483c86a10082255c34881e480831b54494892b0ef630246a488ed0c8e09745fc870d08320104714416d8ece2912065ca3d006a29244a6875b1496032c52180690daa2904371853b12ae24a4493892b125e28343bd8ce51a922c1442988ed0f020b6c801907b0c86155c5fc85bd0b763c6c38686b5015613e4203895b12f1032e51e803514921d6c52580cb123228ec298816d14821b8c3158c21050d05b651e80350c162922065ca3d006a29243ad8a3d056e290450682db0686288c096894d14961b8c239821d088a116c1a680cb02da0e3c1c8824f085a1aac10a87cd0ff21ffc4298783207a15dc0b2424f947a0d0c15b8a4b0dc611cc51d8a0d144608743238a41147a22fc4638b6316fa255c68a8113147d05b65118a0d147a08740658715149605b4488830705ca093c31a8956849f087429d8929124e1dec8768cc110a63c5435a824e88b70adc50683431446206c5b1845a888b288c51c883f24622d0215bc343056e288a077ca0d0686288c07783cf98f22922077c0ef0bb211fa077c7150686288c506875b149605b407786d50c6a290a077c5a70e2a0d0c5118a0d0eb6292c0b68493148208741e7837b0e7a11140778929103e43b44458306888b1cf41bd8a0d0686288c10e875b14961ec488480c308320c1c8768821125211121e7c75b14961b8c38a8343144628340b6873f1c2e18f411383cf08d601ec13982c315a90f3e2d3875b14961b8c38a8343144628340b68635079d05b6522816d2641124e2d389ae88ff169c2b38aad01d911ce5258a230a9a283423a8d51116a22f467287811fc601ec1e6828714810ade00183cd14960adc51c43cf947e290c394875b0686292c5118a0d0daa403c16d8b2100f628ec1e7850b03c90f3e51f8a43141a0b6c52586d5164225344ab8929043a0f3c468446ba3b21d6c511900f1495116e410844595e629043a08957204618d45224409947614c43588db1123a23b46c58a0c827f27d409f8a0c87bf39bc4bb83c5895e0eba09fc035147a36c44908781123a23b448d877b0d62168c3958c791a2e3064511800b027e22421cbc4cb14ed0e5650b800314410e365998822847708ec1df83208717243c3c0890315920f0415683f686631c043ee830587ea06cc1fe4023945213bc537401f803e008c12e42cf9e46191a12cc6ef0c390846297879e83b7344c6568cf6832f181c2b381970ad106ee00786250b1e49bc82a85670ad211149ea419789da17ac0ce8af8831b34b477b903b164905c625981518eda21e2097c6390c6e036c0cb412781520c8a032ca2b18f2285202ec0d50ee21eca01acfed00060794097805d006a15bc19880650a761cc448d8ce50042247447681270c521cc448e88ed0a76246c6728021024e1ac449087810e560ff415a870308123032010c0250042155a093c6b11b16049a097c0351fda000c0f285f70be614ec1cb83951b621ac448d891d12421dec67288ed0f0243543588e9f0d5622843bb870f0e1218a415e83fa80bf12cc0dd4035806a1ab46ab40359fda01742b7833100ca000c0f2803513ea28044a08408806b063402f805d0ade0cc40328fed000607946d886b1123624743bd88ed17fe00d468b8127941a102450c40358686168436580350609) (ReplayFast.packedGroup 6 0x54600387e2815f02d42a187b7020e15cc3cb85f90f2614a40f040a983ca2a340028a2d0e32241442a890f0f0224343c189031592242c4768bd30a9a258488b8cf70c86083c20280a914a60edc4408cad02ce02d43ca80070fca215c3f182210ae64464055c29d085d02a60f28a8d0e3224345e6890b15fe23b42a68c45018603a44ff81eb03be563c09980b50a9631543c98423151100160028a8900ea079454690fb142d01d635184bc800b02a435181e5151a258400282e7015500160f28a8d12c21c6489c86cd00ea02ac482890b0a5e14a400280af11b223b45838e6f0c260e4423540ab8e321b3403a8905121614bc29488d915fe39bc3428d8515b6101c25881fb02a102a60f28a8d0156294c548896101521c64482890b120624344878bd711da2b243c18781131a07bc1da83d907b60f5c4c089db148213d41708c9f195609b442a8bd30c861014169426d8e32240c05a881083df2a440f28a8d0156294c15f8a8f151602a438c890b11da2634486878315fe24145e9896103de38d4136838f0722190c322842305ee215420282d30c76029a169c645042e190c4a188710f2a001c3c987e30d5617f414e426d85f2079454680ab14a61c6448588ed131a243c3c089030ff62584136871105ca0b9c1708a4125b20cac2f78a7d0af215f43ec81e3037a0fda136c2f903ca2a3438c890517a609b41948a7084db079454680ab14a609b46d48f84851f1cfc136c37104e6385a0f7ca9103ca2a340558a53057e2a3c54580a90e32242c476898d121e1e044828bd717a6258495f84cf03de1b2c6248cbd0e0e1c240d6852911421e4c4c0885900fe0b847948643080a10ba0f7c1e5151a02ac31e837b15221c6448588ed131a243c3c0890d0f062f3457f890517a61cf431d8759014e17bc3218645084610640f78a711f0a15ac17082fb01ba27fc0f58cf9026606f403f41ef9efa21c2054c2bf152207bc53181e5151a02ac52989610e32242c481890f15fe2b243c0826d051e0ed41ec83db07ae33e44c083f507ee344c4ed8a4105aa1c040f184f505c238ec64f87930f822c1c0548f18851f09b40f28a8d0e32243c3c0890b15fe2a2c547896106620f8c3658c49035a0a3c17282e705c23b243298651148208a43ec90fd14f90a3e0f28a8d0156294c54792bf099e0e8c4828bd712c20bfc1478a711c2e17b2147c28f120a2f5c4818f290d56085c16943e3951e2a2c13683310c7a0f8c3ac826d03ca2a3438c890517ae0bfc1478b070156294c54792bf099e24343c189030ff62a2c4b085ef07da29f49ee8f951efa1bd410b876c87db17bc0558a53257e1a844b0861d04ee1cf434f9049082e29c405388111efa14f42fc8c4d0f290f8e0f28a8d0156294c95f8719121e1e04486878312061fec4858aff120a2db44b0871105ca0b9c1708ec914824b642f7873d07c6412453893bf0d6a131a1f1c96114fa15e404281e30fb10cc60f28a8d0e32243c3c0890d0f06242c57f86a10156294c4b0873f05f20dc41398e1714e23cf419482e505c23b2452092d9065617bc53e83e31e561f62194c1e5151a02ac529833106e10be605582f914a509b63508a8b151e02ac529837b065209b417cc1cb189109b61bd81e5151a02ac529873f0e3224145b6837104ee09cc70b8a7105f209b2198c27704db1c643ac861d04da29f2194c1e5151a02ac52983b507ae2904170832885a71f1c40841ef83ca2a340558a531522258438d890b12062434476886f15921e0c0f7838f0a6218cc16983ed07e20f5c7878a410542424c26d88fe85a714c431586330bde0fc471e8f0e83df0794546871b121e1e044868783121621bc476833103de14ac26d8c750f3e18ac242847d03c6112c282860f115e1e343ba804505a60fd415e8ee086630794546871b121a1e0c95941ef83ca2a3438d890f0f02242c476890517ae02ac4b0853103de344c16c828f05160c146bc86d90dae01fa0f7c5310e36243c3c0890d0f06242c57f88ed0dbe0cc40f78f9d17bd12de173876c857f079415f44a18fea560a24cc5a50135124e36b887282ef18f431d869d0a2a144c373837681f703ec0bb871e878f14c438b8e57121a0fc46dc432ba0da4b6413b861c8307178c0c14329959a285a15fcc85151902261958355057e124c044832914a60cec31a863909310ca6044849303ca2a3419585ef015628b4199833d1a6227fa044c32901120cf44ff81eb065617bc69783c68113285c51681e5151a18d410e808886530914249832b06aa0afc1948a2d0156294c19a8635093318dca3690048653124c0f28a8d06560d5453e85ef066a03d4690832914e1124e3aa832a88ff18dc413432b8932285c114847f14a602ac16d8a2d078e242c4878493174a1e043ac8257076a0cac1078cc71d9d12661e3863708fe294c0558a2d121e1e042498759076a12644ff833d066e18e4a7e4499a596285a249c90f0f02242c47681e5151a02ac51689610d961bc437980c5001e230450b89ff1dc2313c49a8c1888ff079454692d907ae4cf454586cb142e1c7c48588ed2871077e0ef80fb02650076ab0801c860f0624450409b81360c1a239c09b1361039e07380dc826f04dc236c68f06f105aea36833a80ab09dc139816b001e12e4261805488d72704258445b88c2147a222cbe1093510265ce89b0852f)) (q (ReplayFast.packedGroup 6 0x214c010903d0b7602dc32884ff080e1222124c22d088e08fc3ad859d079a5434955863f098218942088aa90a1e4b2211fc22d0b3a111c1e6863d0c76543408f943708c208fc04683d502ea331211fc75b0c4908b611f8611007e0f34002822d0eb6027c2fa9021125224b46728783013e00142fa82a527fd08b6005803f079a08b211fc63503de1c94333422d8eb6027c01594d683df18f431d811f28e650da015c035004e00fc002854d005617fc33884471d22002c02595c303cb31ec494892d19ca2fbc3c18d1508321072015c54d006a009c01f8005005612ec12485850bea176c002402b806a009c005803f069a1c54002853b1d220eb40668c7b04aa24a4493802b19ca2fbc4298d151b5e16f42128ead144d077e0058a2f24722a4a0ebc8132c09027600580ed0e7e1a8404e825f0d0a44ca04ec09d06e106fe2088b6e835f03b43ad8e910e2a0544810892d0f0624ac476892711b2214c494877b0c3e17a4002800b007e1cf42f181830c7e105420b81bf27aa051427a851f0a421c34ae185410c5e3c6c2de8bff035e0c1a0dfc00502ae005c2de81690a82097c58e8a80831b00fc0df873f074a077c0c681d683bf002c0d641bf801600fc0df81ad03af002c38a815118f6570a0dfd109233a10cc6b541ad884e24aa0d1c07b14b1054604f8aa2824f12bc255896681b3379417a890d179a240c5648905144216d417488811de6215407a853b0a82152460f844f0f2e1dc45a687b90f6629b40278127008607ac87b838101b1049e07a8a09021603a42cd814d035a068a03cc2e9120a240c4878ef310aa2b243c085410a920c8444087970f721fc411f80791ca6402408540e79c2e026a06ac0e70acd02be3698c6e814b087487d866105fe064c2fc4089866e3d948c34075815a049a002c1e523d20012031d58318a1001605781e5151a01d44ff871d121e1e04002837b1832285a002c72b00c60794546807513fe1c744878781121a1e0c4828b6d03d60014548896101121acc63b86a310ca34c43198a8b14c617bc290870507fa0fec49a83b514a620ec0eb8373039609dc71a81931892003c02a845b073d02260318a7103ca2a3403a89ff0e3a24345e6890b11da07ac0028a2d0112083c18980c3026603d4635849b0a7234c42f780a5037e210c3078a89115e26343ba408983ca33dc546407583ca2a34002807501aa1c5c5cd89051216243c54788ed0f02022450b896105b6345c6c58ecf07fa0c1415e83b503d2075c3d3825f04361f5a058c33d07ae03945fa81cd066902264b081e5151a018c538807501aa1c5c4828bd3106a240c564890f0f0202c45208005145a33dc107875701862db47028a9101120014516833d00c629c40f28a8d255e320c53e40b185d20edc44083f707ea0d841af816703d202c4142880919a215fa06ac6b31522018c538807503ca2a3438b8905121a1e0c487878101aa126c0a8853d0a7214fc3888903159220d40968005145a25840ef83f71a26078c2bf86f506c21eec529810b064629041eb84ee83bf240c564812d12c20ed42778a4107161ad437a87bb0eda042c192822b142d05460f48f7681ab018c0f28a8d14e21c5c4878781121a1e0c48187fb12162bfc4828b6d00ea00145168a9112c2215406a8a41129e0bac0ef83bf0d6a05440f48f7d1bbe18cc21287970fd9077e1fb8d1303d205464708dde81ab07945468e9f12c2022419e8a8901aa29f48e884ef04520ed40628bad07ee0fd468984f503c607a4158896481ab022454481e5151a3a7c4b08b4501aa05441da8335066603d41148f3313c22eb20a8c3f51a26449c35587771a120ac45d640d583c6479c1fb40b5886e14d4212888480eb018c53881e5151a1c6c0028a2d00ea2a3c54880d5016a133c2168a7103ca2a3438d890517a6371433740d5921a1e0c4828b6d06f629c41c081931efa294c2ac839f0bde10ac9368a630b3e0eac2c68461001d02d60318a7103ca2a3438d8903120a001403a812d12c202d4215842501aa20ec37a86ab167e05442a78535110905465318a7103ca2a3438d890b15fe24145b689610aa634441cf87c703e60544ac18f49142e08b454441518b3e0794546871b12062b24222845d1482164407a888081ab07942868a8c816b2db45e985510ab214fc06a87b30e160a34148864880c7018c057ca8f00eb079463f8a8c80c707945468a91000a28b438c890d121e1e0c3c08063148201d452981e5151a258450b80a913fe1804074833d292502a60f58c4f183224d4319407581120e848368bf5236e311485d81cb0469018e0f28a8d152200145168719121a2f3405482e914a601d41da831b015e31146d1820f1c2e018c67b40af818603a445d4075945a0e8418b81e5151a38841d081e5151a1c64487878112162bfc47689610d421ad43518075236a2a2c5448e170396090455589db09ea24ec50b40a983ca2a340028a2d0e32240c564896101521a843518a8b0c7a02bc5298075236a2a2470b92cf076a2bb450b40af8e32241442a890f0f0224343c18903159220d45e983b71bb2220405a80af0c8e10140a88f6b07f5054635986b503d215fc2fc836703f61e52057c71912062b2444080b501ea37641db890f0f0224343c18905106a153410781f503be0ffc3ca81510bf202bc0f489c683bf021c1898f430181) (ReplayFast.packedGroup 6 0x28ac5d589731b7a27ca0cdc0270182066c09485a7248212020cdc9b509b9065e0cb802101be06347a58e170336003c0e9936d01c22b0492683690d3d066e16393d515c21a7a0c6c02101be020401183b5004e06340cd859907ca06ea0cdc09f132a0d4c55c812a831b008406e814f018223e40e9818d0cfd065e31a8021013a0f6c37e417f826e04a42d38b2b029d04de2cc8ac6810318ec010863d17da03040e98081013a04dc1398369129504de1bb869f252e45ea04ecc4922c1020634e837722f6138c270856a8047000c31e82b70ebd00860108023000602749f08080813b05fc011c0230eb6027409b802307ae23e40cb81a9031a417c5d481cd06f20b1412586352009065e1eb906d17ea06740e6833b058a092c31a827c813b04dc0118021030623e431e8639013a06345fa8235033a00520c6c1a90765027601183d720be02745d44137826e18f40108023026e18ec3ad83d7029e18d4b128607032e34b42b585a302fa46741258e6b105d04de01183d7004204dc0c6819b023e1044884419b833651b422184112621066e1bc9089200a38644f6418d804600843ad83d717520cd41a08725032d04de01183d70c7204dc19d80d71c9233140cd8235002904de011875b07ae008404e91d320be0d0430381371a5a049209bd5cf03aa4b6204ec20908da3922011c0050042027c7f68027007e027401186350c6e002c0f795c3026e053c06680f5035e3efc0c6873f06ee0dcc14c915c831b3fb4013803f0042008c09b809d037e18dc00286350016027c0f795c3029e31ec49787810c3e0dec1d1951101ce1a8c0c641bf9fda009c04e8021004618dc01f8137000a18d4005809f03de570c0a780cd01ea0d340df861f0b461c940108635013e0cd41da818d0d421cfc1bd8ed2835f00842b3856b0182168c8cd87250e7e0dac19a414f8b4e118a09bcfed004e00842f181ef1d22008c31a800b013a18dc01f8005013e570c2a08c7b124e214c2de8157026e07b40d7834129fa03742d3814e835f3fb4013803f0042008c31a800b03de570c70b8283013e00141a681ae83df008404e80230c6e18d42cc811f164a16449558fce837f27c44b58a02835f17d42a08c7b125a20642dd85bd0f0624a46f680cd1f1e18b431581891d561344051c7cd0d55008e04e8fed004e001404f8021014616642d38e91035e008c39e8e1704e64b3c1bb83b502ae4e8c493892d10a61e0c2de85410f9d008e0108fed004e02740518599035e18ec1168023249a1cfc070803ba33615aa011c021014616647f68027013a08b40d7863b08e21c942d3861f1d22027c95f918701ea110c01d897d00462c9c007856b0d9612e4273851e835f008401f863f035e06fc1d295e881473fb4013809d045a008401f809f044e19dc22f823f0c76028c0f78e170ace030c7df80e112fa2c9c92690c906f60ed49d18929125a207c3c189631a56285476989f0847f008401f863f082218640d78562845b008401f85a3044e039c03580a30c7e06fc33e8511035d028e1d186c104e60a9c16180a282f328547da8a60813b18e47f68027007e027c002834d0c7a17d404e8a19001625ac549409d84163fb4013803f013e001411f809d0c7a09244938bd3125623b446c885303e600842a6822d1416251436a90a114361a8c8c58179015e26dc1e2901e813b24ac476892711b218f404e4249874a0dac0e6833a847f18f4810422d8c7a3fb4013809f2042249c495892f11b223b43c0809d06f60834afc8378813b00840c1873f178e02720efc09f001640843b2892b181623b472041998c7650d20a2d17b07d502ee494892d17de1e0c8be87ce8057246c48f8bef0f06188c3e74023800a21fc0668a1519d62982010c0210ebe00840138035079a0f5c0a289210f0200ac2b780bb1452008c0cc8364817700d4809402b879a00840138035028a00ac1eb8a130c7a05f405d824b20be31e45144145806a2ae43988199145102ee0108027132a00d453783cd0936001448a891f124221443c187810b7a444c0ab8a5f17ea17fc1bd8364805700840138035142600ac1eb80bb132a0f3424d803514ea00143528cdf123a24544768851291616f453981570a32264205dc03514ea284c00586a519be24744768fb52916297c2238a72805700841e6809f004e00d4616809f006a0f22010c0bb001600fca6b80210176002c01f83cd000a00ac3ad809f03be325cae14137811e02340a2402b81760f343ad802b013d02ee1e68021093600fc00280bb0c6a18f409b878b0eb6027c748804b08ea08fc4ac8a7314de08b4494887a847f08fc7ba86d517f508fe3a28beb03cb07943e74137807e0f340028137076a0f5c11f809f1d22006c24680f504aa461a09bc03f079a1d6c04f8e91049204dc12a8332826f0f34125809104ee04dc19a825586821b5461b4249800a006c06680f5066a0cec1a08229181630da11fc3cd093600141da83d7013e3a443a6801b125224ac5f788ed289e325c420414191622d8c04c8744803729bc00d8a60817718d41e68021093600fc002863d0c761d6c391809f1d2234cc05d80f529fa0ed4246814114dd02ee1e680bb066609dc125422d942628a4537821d11a100862b7803f079a00141168475088e08fc005875b013e17d412481f329ae077c29d87451252249c6728d491026))) (q (q (ReplayFast.packedGroup 6 0x28bc6918112825300d404e40818046002c0408027007e03b400280e1011600840208129013e17d44f38e6513ae48cc39b86a3169606b2094c09d0103008c070808b0d62348c474812b00061cac2cc800b00420104396891b0ef6190c20c91090ad223e4061830b060626d4040954900060e2410681288257008c35880e100420104233809e82530de411a90ba822700fc013410b804e00d44b740e182160384011802100821ac401380ed00165654002875b013e17d4089812b2b85044e045810b0d62009c09486a10e7e178c07080210b3205242b481130ce21c8c4e2804f21b5044e4d4811309b9052604586390b3204a408586a10e7e038401085610c6e20e44d4865f287504a6011810b0d62009c01080410eb6027c00580ed000a17d43a2892f0f020dec1e183f505b60d72085c1290eb6042a09bc2e111b5042e011812901da0014085800b01c20084020809f1d221d1449588ed2b865524095c541154104a607980050216009c07080230016008402095c30e5a348c2a0891b11d2544caa4410b8046042c08880048217022c011800b02161d6c013872d123a23b44bf810f82260f2a085c08b01c20084085809f0046002c2fa81ad0e89042e49281130689038601f875f0042022c3d2803f004e000c08580e10046002c0108995021e1a9421e8a80821f348c53d410b807e008c0058003000a009c010808b0f4a010462f86b11a46225c4748d1701c727c41578a1481c3315406fc599026e15a421c840d0bb902f631581490c5902ee2a088128117022c01a80270eb6022c01a80270042010404f8023007e0f34002853b078617d45508c651415022e011808b004e00fc00594d6813b1d6c013408b804629d400586a519be24744768d171425013631a8a728047008c1bd80bd009a009c04e8c5b041e0c341a1808a8047013401380350046008431a8a7300821cc448e88ed1236352435884230ef6190c62d824112b202ec17582ed01be0f0418c87910cae100401840df8e6224843c088e3195a078c0f483e90f2502ee01183cd000a013401380350e62247c3c1891d11da246c6a4882b013a15bc4ac8021008208ec05d86b11026108c2a385490f2214dc3dd8b3f0cae0c9422a8865021502f6011804d004e00d4010804114520b841c992b1180102ee15683c111c502760268027006a008c1e680210082126c04e8ac514510276011804d004e00d41e6849b132a00840208a6f1b7a27ec04dc63d068618ec06d8936809b008c1e6875b013e0084020803f009a026c494882b000a18d44f382e1102614ec2c48c22813718d4a79404d8e2a00ac01183cd0bea0012015c75b02a1008e026802b0d96008c31e809b0c7605bc0bd81750d3231241b8809d06f6027c74880bb0bc2366401340bba57e17aa04ec63d0c76053c04d80bd0ace168c026817b005605d46248e910ad6106404f80210c6a1b2c020824d0db624a42838dfb142a378c508409b8056008c6b6404d8056008c31e804d0c7605bc6b6404d8c7a00ac011804d00e204dc6b6863b0179013631e802304e6013406f8d2c809b008c72f83a304e601bc31e812b0bd500ae011863d013a09cc31d817306e600ac05d89b10ac6026c8ce8e6b004618f431a8021005618ec0a7809d04e602ec04d862108e2159c4be80e10ac6467427381730d3a038c13b875b0c3e07c428f81d9009902ee31e863b0056053c0b9809d004218d434e80e3000a01042cc85a3017600fc3ad809f0ba253cc4f38929125a0b8440987830a8226b205dc0230c7a18ec0b980bb031a030205dc599004e2654011863d013a038c00280210c7600ac0a780f5025207543ac809f0042010405d8c3e8057008c0b9837306f618f431d809d01c6001413b82730352385c038802702fe01340cb80c1026e03d408784fb132a1d6404f802b0e61066e2a08d7f0af9065e04e802304e6385c0b9863b031905fe011863d013a09cc70b817306e606a4038863b0042023c0bf818d97da1da20bfc17f018105ce04e80210c7a18d431d80e3000a09cc020816f017a0db4038894b026e063470b84ed004e26542b485a30b4e05ca0c6c63d0c6a008431d80bd013a09cc0b78071026e0db44a5869301c60014020814f0ace1cfc2d18027132a05ce03281590a822c444d340e384ee09cc07192d5254a003c28a863b0ba50276011863d013a04ae31d817b06f10276011863d013a037e31d80bd06f102760b9809d09e2138c34f409d804605cc6d6802300e24b3c2f5817280470084011836f039e18ec31e817b017a05bc04e817302561d6c56085e101be0942095c02306de18f431d80bd0042073c04e817302de05ec09585eb09724a5c34f41738ace15ac2d1941482570084011836f0c7618f40bd80bd02de073c04e80270c6a0dac0208081013e04ac34f86a1252e01c415183132a0a10840b9412b8992103c271856a804718f401140dd944e3ed450540238c76008a040c3db07b20132011c08100460ed401081970d3a0ddc0cd812b031a39ac1ed84c90a2a0372095c37b0c6a0084020875b257e1cf404f84e1029e4e8c2b58929018604ac40f89ca8337065c34e837703364afc39e84e12211066e2cc81970d3a0ddc0408023031a39ac1ec861d0f4216320cbc081004600840cb83db07b2003c3ad875501bb009c020819b018625f406e830b164a) (ReplayFast.packedGroup 6 0x9c0018005004201ec02080810ade125458f89ce80c31d6c04180ed0112002c030809e811300340448a01001a28640418a9300160334a444089801a020c010807b01be001404d854d006a14ec013800b01160cfc04488ad03e63d9482f83b503a61d6c1f3809f055217d45918b1b1252249c1788d950ef6214c5ff903d0b76058420384ff1311022e06f8005013614ec0418041001a008403d82e90e2637cc40a8817101e2bfc40888bf102623ac005804b011657dc7bc80e30d461c1c32184410b3a38aa06fc0830221026e04180210b6a026c06f85a301c21d6c01393ab03fe1ccc48d877b0c8a190c1078419197e0ec44c740e18106002c19f85b5001a008404f85f5164624a46a486530ca208a42208b3120be4e5c0e9862520c204940c640df810629d44fd8a1300161a8c68b80cd9aca04aa04dc02100f60104174808308ea026c4a289f114360edc00586a3160608e466c844d0a8e152400384c510be2f4c46c864320d6462a04dc041004201ec1db802100f60104174808315da20b457f808b8016354a041c00d004201ec04d80830116033453989fb289a284ca0195b4819b00340418069000a026c04580cd0a76008403d80410eb6027c2fa83588107022c006809b0106037c04d8083001a00843ad809f107e03849d140df804e037c001800503420104010807b10562fbc18a948301c5037e4ca811481170034b1240838106168c31e84730c762fb449b808b01be03cc47c40df80424a2c4a5408b8042026c041804b0b4600342ec875b0e46001404f8b750bea1d74220900d1645020e04d800d010618f4b1289e501bd020e010807b01161d6c04f809b001a58940208115010617ec0a487c2826b265458f89f9142202f47dc812a8117022c3af4115813e008441f811481c335340704115a7fa0382045c02701360034010807b0006001408a833f0116273c4548995222615044c388b4822b0034a5a85990136009c4ca8db1123e1e0c05e40ff81d2169c1a18cc9090e008424b909d06224a342b640db94e63a644cb409983d2173a00dc0050936027c2fa80211646006c4948bef289e325c574400d81320032030c0050bea008403d8745125a1e0c56b81a6801b0184006802100f6036c96384bb0eb6010404f8abb125624b4476878312fe18d407680110d92001206dc061001a317c31a80ed000a008403d875b013e17d406d88e716c61d2a06dc97f0d464e92030c00d0e2a018401540bb8d0a27443414061804201ec05d800d142a01844fe92c714c2026428b4061804201ec16d8bbd0c160012006c0bb004201ec013803500c20034537899501fe0e0c4fe89ad117a1e0409a400d80c2013c00689c30ebe340c140400d80c2013c01380350042036c24386b10019036e0138041004201eca4c865a819b009c01a802100f6513444e4061a58e317c9638027006a02ec010807b14de27f4492833f00c2010205dc02100f602ec08a8005019a009c01a8383174e247c49087830f02444c52f92c706c9033605d80cd022a0014010807b01b627ec3ad809f0d0e284a06dc0db019a012c08a8005019a1c540158671092a15bc0a0809903c9036e2b780bb019a008403d8115000a1254a0580bd116a22cc45e8ce510a61e049a0903d0d7610ac1278a10819b02ec2b7811509361254010807b0eb6027c0668359008103363ad8635013e4b1c1a18021022a001400580cd01ea2cc45d48245048e0f9c02781c9029618dc06d40bb8176045631a8110817718d405d80ff822a1e9205dcd03032e001402080ff140627c4010807b05d21a8c0058d17017623aa0cbcd03000a45f444f8df3004201ec4408040831b24dc47a918682ff008449e41738f8628645328ceb140105be7d0809c8217044c027810b00a21d6c0b78c52821718443ad810a82df008403d80271f4223a44dc8302829f0cfc02789c30226008403d814f142227c429881eb02de027c36a8ddd125a1e0c31885ef0c4e01a413f8b9482df013c4e1833f0eb6042c33b8b94829f013c4e18113004201ec38a812b13f205240a8814f0eb6009c08589b913a9053e010807b070602720a4c6d50a2d04ae16d802100f61c549658cb1077a0e0c0114113809e299429881130292053c51789c302561a6c500414f9432008403d837d18320ad43448a0082930084424881f228204ae6048ded0226299450c804f13860cfc5008c0303d6010c46541139432008403d87152922044c0a886770256211c5cc8ba7013904ae16d802100f63f848048a2f23b22802089ca190082008403d949105b6044c7f19009145e280433b91d88227008403d82e9108a1a5c5b1806913ae0012070c02100f6010417490071d963c9ca29408181020c5c070808b142903860408a110eb6009c005802100f6286c29886a51155022e33b8b95155e037c552834481030274010908300f500fe10285268043008404540238056009a010c0230016038401080810082044c9d580ed007e0014ae195950a820b845c8835c8227008c00580e10a9a008c01080810082102c2fd8a15143625146508113004e416c1ca85411b62348c443844d123a245447484ad095e226417588dd2afe214446283ae8227008c0708081004201042058a151942251450d854d01da00fc0028a0b0a820b8422640e181c2008c549800b0d462864a44932111d2)) (q (ReplayFast.packedGroup 6 0x194415d86d7039a289c4da81750b2e01040b685f7038628940e9c63d133e4afc07386c1051d05b602b8a2f01c61c644858aff0ca21b5c36586570172252429b858102da288c0f980808083194436b865703c607a429b85810eee01040b641cda21a14b40f181e9114206d63bb85f91951020604489b502ea165c06280e70eb21b0430e94470c760682016c08901c61c6448288550a8228ac29d8a290a9228bc779890d0f06242c57f894901ea040422086510cae0aec36b8229005a06d45118081221a289a0dac31f00f500b60f181eb0a6e00b2080c595166a31442f78a271a0a27ca03dc719120a21542a4853b1de6243c3c0890d0f06240c5648bd3064208e43ca885700f6191432386b30bf24acc217407b864208e4656807a817328d463f80e280af022451880e3145e252482395950e322eb467b89051216240c0fa8bd311b223b4abf8ac900ae462c58e89771a2e088425787e50fde200c3bb8795047a099c0b083bb0a920bb403a81010171049e1dd816106c60d841fa83f7050a099438882f103ba06d409385c283931b8449c41bf8a623b8438682d5037e11240d785f70f221e24319809903d63e6caa041bf8a620a2c770848308fa3e6c21d41bb813218ca0d7c5310c623ba404c40599b0a1f144668d4917a6214c46c88eb0c8a1a0c58e89771e361c24257906b03ee01620d6c71b01c5016e8e882cb09dd0166155805a80af016402b41a980de3462039c63700e500562da8014830b16d40c240178b6a005a0d3c5b5099906862da84c8830316d40c040058bb2001202dc2850535015e02b805a803f007c10c419da1aa250a06dc0db034502c608382968007000c05841978802172a0a9c33d0db900060008152832b00941f4418d804a23820bfc06f0581027630d809c80ab09e402a417b97a204520bac5e1209105ceac18ade8017002c1cb416f80161ae20adc00b133905560058672806f002c01b414f801612d20a5c00b1cc5052600596028283002ca634135801626ea095c00b275904a60058348824b002c1a5411d8016287208ac00b12d9044e0058a9a8223002c523410f801629a2085c00b0b6103fe0058a8281e7002c2d940ed801629da071c00b146503860058a0481bf002c54a40dd801619d206dcdff14a9033631a83f2817f12cc2e040a39d2615040598f89102a20642de409f810e26c40aa8568813b11842cf858c8137002c8f6408b81460592040c461018a0cea03dc8551de62bb42a4879521e101a630e87551ca101964018795206a107a029c63d0c7605d46b6405184820652020c5f911c900d60058762805f000c00288530b7616f45e9802710aa2ffc0158d31140500ae05b84af09560a22013c00b12da296454d816302ba049a011c00b0ad20c3c1898411040e560c08f83488043002c6b8401b803603040bd8175001e0f4c19d82470c4a44ec2c7401b8416503c19d401380161d82006c2e92121002e009800d0016282c029809c80170034005802100f600bc0018041000a48c41be801b21be28542a0875b02b6009a00dc02100f605bc423400b801a008403d8de5006a008403d802f0082002c028856f0c9a020400d400b801a008c517800d00a2289c0178041004201ec1db8aef14160b6c02980270056437c64d912d06f613f40028635004201ec0068949001628c4aca808b1f6900ae0178041004201ec38a8849108a20ac5b1802a80a700bc020802100f60edc006947d0571008e0068021005e48c403d837d00460c040618052804700bc020802100f61c5440d881f16c62b2448d89b3174e008a029c05109b900ae4d9802a80a30034017801300a2043c010859d24621d6c013940128fa454406192410ad101460098035813a00bc020802100f60edc006803514520e74509402f801a008403d8de502520194006802100f601a40178a2914e60b8c1be84bb06ca212440f80be805f0194017825300d20034010807b145e0df40288a0103d6014c15a402f80d2008404f802f281a026c028c45f00a219da04dc00d00424e0c029c849103e4502017c75f00ca12ec025802f0b32003404d86350016014c04f80050bea027c010807b13423b443a5409b801a19e47ff8ff680d3026c00680690c9a0084013947d00ca16649ca87311236352406689b5018a014444c8419131615a4677903b08820b32028c06508be01442488d72819b0194006810a8137003401093b30eb60034010948d004d01960098003000a1d6c0138995001a0194010807b174e2454428891b0a823f242de85bb02c653ec0068a0b1132316c269840305ad020e43585be80d31d6c00940619456298450a87791501014e51389f3065e037200dc00d1bc9004e0bf800d80c2006c006857101fd0036030800d0106008403d8069000a014c01a853b004e1d6c04f85f506b2010400981df204208a44948b3120be2fbc07a83b51ece1baa029c00d00d20014041800b004201ec08e8e4d14261d6c04f85f520e1006e006805300d2018404d91d901b600d4013875b0035026e006867680a7014c030408bac0e02ea044c00300090186030875f01120034045811302e5022e0308027000600140068021006a020c044811d011601840138089001a020c005809b019a053c425884d11da1e0c4bf86a507f103365308a15128e27f204dc061004e02242b781348117) (ReplayFast.packedGroup 6 0x7c60dd863283bf133c0ef8f2082e705cc2a841ef861e0c34b26803e83cb049419a41e19dea163c1d584a083bf097c95f837082d31d04009403f86ee4f5401f408d811a00fc0b441dd874246345d8964d236e0c4a0ecc53b0e6a355a0e9c913023907460e88180837b16945e541bb83d2078c4b2415388a210942e440f990a6215481e82ef10d502ce19e890512062db43fd8d110afa030c07a875704060cda041c041012200b404481ad036a15042f880830166242c481890d15fe1fec5e6878322fa019c7c786a30d6a1acc0a981c31526280c0de8e1508a203e2059c71f0359020e0d6833d0e2e022448289030ff645f407a8b47066a03141eb84f50ff6019c8be88530be2150435186b50d6621545498a570166114429a8fc912f2020a048c0410d4200b40dd83dd00b600d403680910d960b248c681d283ab031c0c641d3835a070c35181530e3225a450d8a571216243c16d88ed0f020ff449a870c81231a8401a806d07ba1d642f7805b035a1c7c4868783038618b2036c3dd011a024404486ef0c7a18ec08f89cd06760b148c6869f034201b427181810e7e0c2406041bb808200b401a861d0ade1a8404480f3035a06ec36586f909ea146c0e981d5249616340ec8e170e7e0dec38f890f0f021a8ca8841d9802206b4350806f074e54a42ae871f06262414485890d041e2f4c5d28aff0f06300c32881c30c8e11dc31941d59c9a06b438b890517a62db45ff81d508ea14ec3518a93019234020eace4d1b5e00420e9c75309dd06ee35080f3035a18740448759018a06ec08c8ef70b2639340088717120a2db46d741bb8c3a1a8407981ba83871a8cafa41bb8eb20ed40d681538d46280c6278a1a81e7187404480f30c7618f45f6811f018209d42ca81cf018a0f5c3a98513030201ac13d40f381e6312453590fc81e718743ac80c50c7a18ec08f85950b1e11840a980f280ef17dc03b4041808200b431a86a307ae295c4b481ad03760ed404486b50d6606d438b85410be224144858853174a3f2436f87870c72286c6278bdf1406011c19e8b4308fd06ee062835505e5010631a8041035b1a8c08940418c7200b431a81ad0082022431b8c55036a150438f89030ff6241442985f122fa03d406081570b7906b6020864d0e8222540448e4d0e2e24343c189030ff624144298b6d062e04d42a981ad036b1a8c54041ad8be22e0c74980672226312c9168f5703c602e20b9cc211aad05666bb8d24825f45f44fe4127867a04ba020c35520ae1d649298375001d00b602080e30112049c0168a2b008b150489c402d805a011451384650c7218dc0b98158824f038c5c2802d0082022442a854104a628aa05cc4f90a82115c43387bf02123e242de40558a62078405c404580aa28c4071802d0c9a02240228bde817319a43688cbc808b038c38f890d0f06242c43788ed0a6225242fb85f30be202e488c8955015e1e143c88b3f10ca064c02284ab0fbe120c20d8458817317cc2fb80e30e3e24343c1890b11da14c44a48633016f1aa435381e904861b7c10a40558c6a00b2020c02d035a241431a8041011228c4aca80e30e32242c47680af121e1e04486878317a619140fc8d4711b2214c38889490172049c3c8879310b6201405b8055036a16ec3458ffd04cd02de4298b6d0e2202dc0568e050b8206d6255906b032714c40dd8e56824f038c38c890f0f0224343c187111292078c2fb8ca30c5e16f40da81b9091502e638c890f0f0224343c18d4710a620d4178805500ae12bc255876d000e1e4442f8127078e10ba02bc8d910a61c44345835b0b81015621285771311010629480890be61c440718719120a242c42988ed00821c1c28185ba808300b431a9594805b0104016871100ae038c38c890f0f02242c476890510a62db45e980b90e5619ec51789490112070c0e98cf72afe190c38784190a42135c0ea83fb07fa328c1da834f06f6289441d92cf06e20dcc0c3819300e201545608e0509e6178451441d589ae078c31487930b7621dc2e641d3838600b40718719121e1e044858aff11da241442980b90e5628bc4a480890d661ad40e981e90dbe1bec41e81e303d21c443c987dd1d921c341cd862906ad074e02b86b50d661a8401680e30e32243c3c0890516da02e4395894907f60ff41da834f06f6289441d92cf03261cfc7028e171451070e01680e30e32242c57f890517a628bc4a4808905b20b5416d81b50d661c043828099175a19440fe81c30f221fcc3f482ed0a6e100446741c381c61c6448687830e4202220dac2db05aa0b640718719121a1e0c67b81f904421f942bb8776835f14c45f481af03c2078c0da41018fba21640558d8081931c64486878312162bfc5c48ddf084a15dc22a81cd10ce218406487750bf255fa020c0e30e3224343c1866b011100b60718719121a1e0c4818ac912162bfc43788ed120a28bc4a4808910aa3bcc29d85410a9228a4515802d0082110408081c303a6073436b85291dc2282a0e6c1cd08a9074e2a08a2b129206fc886864f03d60c944f981191445073643188670f2e08dc3ba41c38112150451580b90a7628a402b80e30e3224343c1890f03c617dc88681c3144e28940b6c9b502ea165c0e940418112150451580b90a7628a42a4805701c61c64486878312162bfc43788ed120a2f4c4878a2f1292)))) (q (q (q (ReplayFast.packedGroup 6 0x17840d48561087200640aa41a9804600ec00281a90216322a0d4c71b120624343fd878302821f3c2a089a6828317c42fa8a86807700ec01180130e7e1a840d48c430e3e242c4868aff0f060504129919b0ac608949ac8cf7041e0c340eb87550b0e0cec1148adb0bad075e011871f121a1e0c4858aff04a64d6447681d70b2a110410142258d421c7c4858aff04a623b42f78339040611042ca81d71326220c186420392fe36144ee91191431075e1968cf10eb106a639f81a90e7e05068cd81408393510c0dcc419028106a699c81290042264c44140fd802e18fa07dc71f121a2f344818b6303d6315c36740f38bea4df2038c71b120a242c481890d15fe2d8c5648bcd1f1e01c45258a0914da297454f8a991bb20ba407d82fd039208e442a88230f2101c641f8b8e8047008c03880f306f60e84004873d0e7603f421a81698c762fb42b5415b81d2092207ec10f01fa022411281518c6a01b207ec1a302a20ef407e80ff17e624bc3c08cfb01c218040748bf312521dec090cdc70ad503f60a893390c762fb42b580e11ffe33ec0ad953281e7008c62180e100e204540f58013011203ac39c8635028a04748db80df20da068c03680ff02de150431688b10a6a0f82036c06d01e503ae39f924d0d8203aca5283128037165c31d8bed286e047c230801b018207442c740718046045408981ad00e2001470b85e105060e9c621811d01c207ac16d877f021e03f409080ff02de15043168203116622dc45e885311da1e042de80af259606e44ad89528243310c0258597136a094c16e80dd1fba34d42b085750c7d03f60d68071023a0b6c002811302a217d47224071835a044c011807101d2310c3d8800901fe092408791d5024e037a038c1ad0226045407081eb00e204841bd83a10012068c0b4817502a203fc0b780890a82274c08e86bd183206a4425884503ae0a4c3d3816101fa1eaa090c07101c207ac0d681130046045400980890e7e005407f816f0a8203140d189d3023a1af409080c30352075c9658849109637b4149813301fa1e9a0ebc3bb126a1e9c60c8293109506a62ef863082431cfc0d486c7086a15aa062c82f20da0f5c72482c51cb900560ba89b50b2e1b1c062856708e60a6414f801504161d44168861c80e3043c070802300260484129816f19d60472011c02302220454009808900e203a40eb8e170bc21cf439c8283023a0b6c12585a50f9218d42b4820f052a037c218846f04661b2c36c86d704ae1a7c5d28c090342212c475851525c60ed449d424b8112043c10a822581fe2dc431a80de842b4ccc2cd8fff08721034a238af483af03a43d880ff03ae0024124810f011215ac31a841901be024c3ce8de283af03a43a0867b02221cfc35081d70b4a1f242b6811d041e106416d864b11922f4c400878111d2439c64d8d8b1a2e08bc11985290dd1075e39f924d00d603a43e48225003235ac2b54071804601c439e81290429051631d8bed062501c601180130112044403881a3028a075c2cb863d08e5075e07080ff0a8205bc4914145834604441db80e1021e00ec1bd8b5a8077493439f80eb007501c68da86bf02520512011c16902a206b4089811100e2385c1d38023025a03a408e82db03ae11d42d287c90ad2083c20c864b11922f4c400878111d2097464d8d8b015e011c29489e883af047416d80890222043c65488eb11e235243c193b72226037c07f86390b3618dc04f402380e2385c1d3816902a20224089811101c22c5407f81d703fe00dc0d183b70046037c4de811c8047165c0118b4c83ff26d4555899f0c3a4cacade41d781c206b4087877f05b60472038c16902a206b4089853303fe03a40eb8249035201c20ebc089267203fc2a0816f02220454087853123aa037c2d586d30da2092c1bd83a1001200dc0d184cf076e075c0b0815d0f2622843de8d650e1d092e127873e83ff05a40a880890222038412580ff02de0abc2a0889f12461f2c0d1958f0742030c0ff424b81c2092c128837b001205d45ad810e84a31cfc1268121049f466c661424d8b2e11cc0948992849714cc08883b5076e068c1d091b506e20a640388175252e3154090402398aa008a124c4350ac9091e0468016848b1b5c49c41c1838226fa11ac5f70f25063e1df818e82771fec56485f1056504c600886428243044c0d680df01c2043c366832f1979045e38f890517a624343c186430386443400840e38d8e08d202cc115022606b406f86cd00b100562cb858f0b1a11744be8df902ea26d400a8113035a037c08e86cd1a2e41e416d840b11d223cc071811111b21e04074800902422c74070865d259632c41a881a2802b37e406e85970b1e163422e897d02ea26d416e801505ea03a400482230096008425280910832510a00acdf901ba165c2c7858d08ba25f403580c3011200b481d8245022e04ec6578015094a04c420c812a848b0b8c121c37d160d08fe089855f023908d60388e170ace069439f422d8c3a165ca23863d01cd057e33d81ad022a1a0c0af8684844f0a740cb41a789c6069a10cccf701d9085631e863b068d08363ca85f884131c5c04a9443120a242c10b821f10a623644768207aafe0f7a102d64d1f0e10fa021c04304b5035e2cf811903c2164c06b86f9018a1d62101c5bb1fce18b20ffc129061d07f66b994711ded) (ReplayFast.packedGroup 6 0xfd41fb801712ba2a0428e8098802f056c38f890f0f020fdc4868783121623b45e28089099e17c400b80890a821c7c48787810dca51ea00bc1e312a2295c526851d016e015200ac0050012178401182f5002a004c044801b02ea024400b82530e36242c48688ed179a045c20c856b01860c2469980f50ede02f200dc00500121784010843502d2008c00a801300421c7c48187fb121623b4482885317a6006c23a8089062e0bd4041802b03660fbcafa81eb0e1e1c2465c89fd025e18a436680671eae02e2015c023000a004c044871f121a243c3c0878306f6312ca2d401b804600141bd890f0f02006a010c005002a004c00485e10046042c204863d05ea020c0e4401b9d9e43dc4f8401787520e8431e863b17da047c01080c0802b001400483a106f6008c0098089002a05d400d893f0e32240c3fd801701dd006e38c8903121e2b243fd878107ee07ac4fa89fd025e20c42a0831d2271005600283a100460dec00485e1002a006c49f871f121a1e0c31e840901e20edc0e3401b899e1c7c4868bcd1f1e243c3c0890b15fe0fd41fb81eb013227e41228635140100660fd8064802b001400485e1074200540114017876e023200ac4cf06f6005449f871f121e1e041bd86951832351c20c856301e20edc50740158e3e24345e68f8f121e1e041fa83f705b20b54afa851d0375001601180170056005400b802f1c2e178439c80710c6a012c002815101ba051414a801b0032052c2ad84a280333584289801880370b7426f80198dda1a7a002c023005e00540388e170e3224343c1890316c6241442987390c7a178c00280170036006401985410c0a30a42dd86cb094e1a7c14a814480e300bc70b808700e102364fb82af14a1021e5528014809f0edc03d402f81d6005600b8023002a00ae07485a50f92083c2b4841916bd0056009802305ea005407d8015002e00ac39f856b086a01c43634015802e00542f085610aba00ba01dc6450c8608843f5885d20d616ec2a485470ee500be0258c550075005600980170e7e00bc00a824c805f1cfc35080230026013c0628c550e3e24145e98643083233dc48580dd009643544878781121a1e0c48187fb062e022400b847505ea023c04686c709d6127c69a8441010e019c0f98a15043600ba046c71f121623b406e890d0f06241418b847505ea0a0c0468999005d023e5018a1b0152295a017cbd30c86435447688d910a602242a6808f005e57bc68b402f811215042f8802e811f23b41038a18811b012c69a85210f3e39e2027c6a1004604a45c38cf6807703747ee403394120504698401982821f3a00bc0230076004c00c8e170d82178404682150e3e24343c189031592310c0028635021a00ec70b808d0f920a541078013003218d401186c10bc2085438f890d0f06240c564890b11da241442980e9009e310c096863d0506178c00281cb259e2aac0bf81ed1892003c1da8157268a005c34f84f5029a029c25380cb19ee2d7c012808f064200cc26c85f10bee1e6c0bc408f8e221702046c013003200ec70b86c10c7a02340a8863b0216027a046c08d154a0062010c1d10302165404780cc803300ec2f0802300420064999859b083210e4206858d0bde1c64482890d17a61e0c6a88130803300ec00c802101d2385c62185e105be178c00280230e3e24144858903121a2f4c42988ed15921fec3c180d9021a18e407480fd21390436a299113299d03f68ce8637027a03040ab81d10302073c3ac86cb0ffa05e206cc74f02fe368c107899f07b61d4c3aa8017034e147c22080671b062a02010c01900460bd401080d901f7020c18980f3841e33da06cc021011b00ec015c0711c2d0086011803b00320bd4061855d00560084041871f121a2f3448588ed011a02f673c853113f102366988f5b0edd0086015803b0aba008c38f890d0f06240c564890b15fe0084091844118aa533c1fc8d85007314c43cf8a008057008c01d871f121a1e0c00280bd0be22612010c0390041006601d85e10bc6385c0028023003203a4621802b2666106421c808d0e3220fc4818b6315922e3c4ba8a4b14ba257c3d780d903ea2d7a046c74f048e05fa015c71f120a240c4298b63005620fc5c78a4b150e29742a086e4805705fc6d18157076a2e3c543814108f1006601d85e1233a00ec0118e1700321c7c4868bcd1f1e240c5b183170506178c002802b0ad20c4c08582230ade03ec0bf808d01e603f207dc90f0f0224345e6890316c61b3c07d8a6d1412297469885f70be6043207dc90d0f06240c5b18b8f0bea2f6ca3b81ab1dd203de0dd862c81e70c4c111817f1b46023431b946d076a0f4c97685950bde2e3c97e402b804600ec70b80190e3e240c5b18283000a030c0158c5501f603cc07b40fb8aba178c00281830072021c18684150b1a1644955832d002e0dca07bca6d01f62822015c0230e3e24345e68f8f0f06240c3fd890510a60c5c17a81410f9e18b42a0917d2bea06c489c80a30b7616f4255802b03121c2c29a90fe803300ec70b801900e30c4c11181548033008c01d80050032385c2ae80f700e2048c23480870446008207bc0c30076008c002818318aa021c38d83ff12062d8c07b8e3725f903de38d890d179a3e3c3c185f50bee17cc4368a0914962a640f5879f026604e407b847b035314dc6ff40198076)) (q (ReplayFast.packedGroup 6 0x8e38c890d0f0600e2008ca67002208245324017802600241298635000a004c016817b0e3224343c1890b11da24145eb8bc5001202242a680230b36005c04b85ef055200a4170910700e500a651d8a4528f23ba402a402382f61c644868783120a0224014802b14ce27e46a3809522723bcc1088023085d00ae0bd8719121a1e0c4818ac9121623b44828bd3178a012c029802b0041014e9ac86a300a900ae29885ef00561d64019c6cb23b6070c319402b876a267c5e78c9e80531c64486878305c228ec010c86513e90026004816f002603fc0158475000a00b4044854d0066037c02980850042225c74980f5005204441eb817d0c7a4322014c541112e15e42288b3d1d2622cc414811508ea1534484823b055e02c41da818f01c2085c42c85a5135e02ac5f1828e804315340028013005a00ac23a800901fe00cc02980df02de04540448bd317ae008408883d70c7a18ec96780a71c2e126407080590052085c1674021800a00b40428005005a022413880e10b4a0082042c089022a0b8417282e702220f5c31e92cf1c2e126402c80e080032634000405983d601642288dbb00cd01663cb862d116a2fbc6a48e93196e03d43ee87a880a7037c0448541022a06b408980590d9a114c228805310aa203c4099069119a23a457988dd2afe22940a7861311ca0eba029c11301be1b3499081ad022a0b8417282e702221e543cb83d710ae1fc402988cd11d2053c057823c80a72f4c46c864303be10ba019c005005a146431a81130066022407f8541005a407408e403382260b8408886390c6e0f5c802946d06760474114821d1cce408a004c02b00260014016871b120a242c48688ed0f0600cc00480530c6a29fc38d890517a642844ae890d0f0611d4044854d011e28fc1eb863d259e385c24c89fd0732549c37a87bb10b6021442a8ef30116208a042c1eb0e3624345e6890510a615343888085083241ac2b585c301863d8409940858e36243c3c0890d0f0624145e98b5f0c860bdc042408f8e3624145e990a1121a1e0c4818ac905c208ec039408b842e02ac5af40738c5a18ac335852f0375014e5e990a112ba2a049ad81b50a3a0a7405780f68047152410b85c6802b1c6c48187fb0af211444878781121a1e0c4828bd3020207040f18c268013004c02980050e3624145e98bff005a00ac019808912061fec8be80f50a8215e4486878310a611d41a6854d20c601cc00483d7067618f4011863b259e08a40538499002a2cf42288103175a1e5c24940158a8215e47518a0100ca42842e18cb70422022a004c0890a82214c42a802d01120b8401180f10ace00540044073802602242a08005005a1c6c482906317a62ffc48187fb22fa03d448687830a9a215417082e700e60f5c19d820b0c7e0ffc3ca88570156190c03285f880e72914a3c82091485014e0028013006600b401585190c6a022438d89030ff645f45a380f50a8215e4482885308ea418c029864d01120f5c70e8637200a029c0ab8ea30b85014e044854122720b841438a4501e22f540394033800a00ac009802d011217bc2f885f70be6257423a80890a9a00cc53f808d147e0f5c96c808f00a63122047c95d150206d4104408d8e36242c57f890505c23bcc89c8549039a06a2019c71b120a2f4c850895d121e1e0448588ed069a02243a08635150206d404380af147e01fc4f18032810f0b844ae871b12062b2448588ed120a2a040da9139012a3bcc88b8549042e2622015c013000a00b4044802b021e03fc5b880df0c6a01c60898779023901ae8ad810502020142025c6b30f1d00ae00280130e322414015890d0f06242c57f886f11da2f4c016808900962ffc0358a6114fe3ba45f490a1048a06fc36c81ba80d71c64486878312061fec48280890a9a1504033917d00ca418c42a82e717be2994030cb3d08a20834081404b800a004c38c890510a6022428c804b0c6a0f5c31c900502ae1ff4030404b80260014015802d00965332032c1e91895012e044854117be28ec017c2e1227100ae00280130e3224343c1890b10de23b44828bd3121e0d3401680890bde17c42fb85f312ba2984850802b14fe06fc36587dd2bde1b6496c88050f22046c13582e11de621542a488230a6e085c3ea402b811217c453085310bde00cc08d802b076a4cf4017875880571c644878781130200aa019c63525b200be54086cb156d00ae38c890517a642841a6808905c218d44ae871912062b2448288d917a62a049ad81b5227210a40b385490951008e70b873d0b7a09cc0ab837680433bfc08e40198f22085c41140178b1a163c23486392b0500560de89af258100267df8009034a0e8c8e780e680134934446806b01cd001601180050012178400a80e90e3e24145e980170242180200bc023000a00242f0801502b6004c99c83a1002e006451f83b714a1006604485f100360edc5ef8a3a802f008c002837b074200242f080150026056c00b867b26721c7c487878112062b24482883517a6022426783f507ee00844ae8a61147e294432c81e91d1e394c16c836106be1aac0b18018804300141bd80230012178400a815b00261c7c48787810742005c767808926721c7c48187fb0be2150431a8c1a803702242f88bdf1499005e0ad93390e3e24145e980170d2a06e465c4017a6721c7c4878781099e) (ReplayFast.packedGroup 6 0x393451e809519721474057820f0022293c1db82e900f601ac0b3893b00f1004620c80051c9a25640098089074231141868011236a4f942f3806f099e13a40c98a5f040a51bc0a3849d094a11045b080dc80230e841868c45083200147268a75002602245e38011142651bc0a393b71b16446453985210a5e2d940cb8b61093901c65b68f7b16da14ec2a8842520c6260c03840318e222cbc01840718a762db4038408197a6015437b8b6d189a1f1c42a82e7031a155417d8b5e80fb1abc47d407190a6154c0c5903c80ab334402a406b8d5e235a031c17b129101867be8fd50d550166212876d10d6180c81e40558dee1aaa029c53b277d012e3c987770dbe17e466740458eee00e645085f90e11008629d8e9e80233e1cb26907e80130b9425b40058022011401c8005002600b400481a30112012c0218021116601540298d73082a07f202ac63d0b2e020412c91f71891014e0708865021d010e06f837d05c6045407f816f0a82215440a880f108e233440c8af31e62010c7e490a10f4e014c35985f90dbe1ddc3ee953480a7205440c885511d2233483484230e1e228426985ba809700440028013005a002411f81a2808b00440028013005a00240d18635047d010e1dc9028807300440028013005a00240d18021108e0df408890df0239009e0ce879280430014009802d002200240d18bd703a5006e0d1815d02c6058446c8115035a044c013826302be1e9c3688793032a1f8436f401986fa0b8c5eb88351de6215464483011a7a0d7c2a485b902ba07dc69887710f66556a00bc2e3104621ac40383870de9004600280130e3224145e98bff004200140098089005a00240088017062e006c38c890517a62ffc486878312061fec4858aff10de23b452a90a100721c644828bd3214229545ff890d0f06242c57f88550a82294400c8217046e1cbc2cb80448033295438c890510aa15042a48ef317a62f5c5ff890f0f0224343c1890b15fe001c3cb879510ce1fc40528043047a01f415d8ec900321152021c54114aa036c5d686d70fba11540f1910c807302242a682e505ce18ec01c8043149a00ce0df86d9006500e652885f100ce45f4032809300c1006e0168719120a2f5c584801b004300b41be82e3011215345eb8855220e322418085490a8e085c41187710f66008438c837d121a243c3c187811e620fdc1dc87910be604fa00dc0890a9a295c52a8719120a242c5e9885311b223b457f86f700361a8c4728ada8037295c09586a30d9a263465e83de802f002400292310022004c01680890a9a005c00d867b0c761c64482890b120624345e98bd7106a2bfc564878317fe441c42a85490a8e00e451c8a550476010c022c0331499010e04481750b2e26d431e81a101ce1b0411694470b1e491400740338a62012c12281f08037002400292310022004c01691390e3224145eb8b0917ae02242a385490a9a243448787830f02006c1be8c890602085c41180070ee2201c42f87b30042324c0788a45221a00ca010c1e90321006e4818ac912162bfc4768bd7220e23644298bd30112151c2a68a571472295411d8cb90d461b344bb91db1c760eba00bc009000a48c40088013005a022438d817b120a242c481890d17a62f5c41a8aff0f06008433d801706fa322489c82170a82208c53f8a3f100e00ac1db9038802f1fec56480890a9a294451c801b14aa17c4033917d08ea005a010c005002600b400492310042022201cc37d19122c1c10b88230f2a201c3d682690b7234c481640118c6a004200cc3910bf20f1a008c0050012004c0088253005a02242a6801880671c6448588ed120a23643978217043e15346a386a3083241ac05785690d16030c121826680331c6c91891390a8e15244828bd71612243c3c0890d0f06242c476802914ae291434a837d003100a62a38549012a14746a386a3042e02bc41187950f22215c2fb81af015500664c08cf9026d00460028009002600b404480110e3624145eb8b09121e1e04528954b15023224798837d10aa139428e8018802300140048013005a1c6c48187fb0112019c2f8890517ae24343c1864d0a9a2f7c00888a314ad0086022871b121e1e045288a81147e14747988086802f114403540119a8e147411340098026002400b80130012008431e86350022166c0148033183a103430d86b680671044031402b84822c0411d40298b3618f401940118026002401086350022043c00280e10052044406f8865116a302408e823305b6010a010c011021e004c00280710059004600980090022005e0b68175257e165c0ff80e28023005c0028009002600b4044802100721c644828bd317fe153401580108073166c31e80d50bc24674019c63b090100ae38c890517a62ffc486878312162bfc43788ed2142012c298802b037e091436c81f080572a4c351851d0325008600980050e3224145e9801717fe002401680890a9a008401480110026001400480210052045c214802a80530f5c014402b8e3224145e98bff121a1e0c48588ed178a14c402985ef00664b62014c19903c9008600980050e3224145e9801717fe24343c1890b15fe00242b7802d0112008451d8a652142090403980238bee17cc04640218e3224145e98bff121a1e0c0108719120a2f4c850890d0f06242c57f8023048a090402581bb2219))) (q (q (ReplayFast.packedGroup 6 0x1b4449d401b8be608d200ac2db03460edc08990df1202211c132826100363e92008c465002600141d080110b3e005430e93af27a900562cf863903c1004609481ee801b36bc5bb91448003004c0448005000e03b40b7800d01fe14ec08a80030346004406f8153023a005433d800101c20cf40128577245a3df4335852f00621ad437f807301f208c4845403180621dec5f780a3038900c645288eb0b76345c25988770fb90056003801101be003400181a302de004c07f8005002a03b2012c53b05ea22d445988b119ca2fbc42980b50aa6028c7e486c48003054c29d81731aae10b445a88b3116e22c45f780f911da14d48be81e70d6a000200ac113035a022429d81150d9a1df46e9883308a622c447385771efa02bc0224011800e003400181a3002600140b786350226047417a8041011203b429d877d0022049c07040118a7605cc212853b03b2274c6ab80c705ae330445a400d800e03fc0098089000a03b429d811102de36f408a8011023a003406f823302a6009400a8036804b037c119853b022a00ac01286b500e622d46728c090aa21904873402581be00ac07f82db0a76102c36b85c501fe037c0a9853b022a052443488551022066c81588b507821fe445f8105085a3df4304401585da0bac00a87950d6a1e14030804702b1003631a8007023a004c044800501da03fc088853b022a044c01281a3006e09bc0068815101e40ac115822f020a2064149842d00b100960098089000e044c0d6811d01fe004400280ed0a7604440b78dbd022a04d4212801510aa204440a819b116623a445f8819020e3df4057807d12a616ea00ac2db05da0bac3cb87950f0e011c00a820f0436311403080c30e69005649986448023001c0098089000a03b407f85311db5001e00880030026001c04480150a761c5c4828b6d0aa6030c012863500da1cec39c86c115820c4c07289ef110643f40c280a0804b00540098089000e004438b8905121a1e0c481890b15fe23b4001831702fa18d4018853b0a6a19ac5b68551084a154c59b80210ff6214cac98577004a221442a82f10f2e1e4c3ee82bb007201940e640318a7624145b68553121a1e0c48187fb14a217c45c180b313ed009653f85f100ce45f49168b830171005600880030026001c33d82f501121d040028a4f0e2e24144858903121a243c42988ed179a1e0c3c0866b002a18d4048806d14e633dc4c6873b1582083c0c380e5062627ec1b280c303d634c4a93837f00ee04e200ac66b0ff6256444a8a6f0a6a17c403387fd0c5616ec0b1852f080e05c2008c0110026001c17a8005002a004c044853b2b261c5c482890b120624345b68aff0ff61e0c59b85510aa615dc2128025147219ac29a80310ade18d4521885505e21e5c0e687dd0ca100c608d8a3f1a623df47ca805c804b004c0448717120a24343c185770cf619ac29d8b6d0aa210942a98b370042214c42a82e900621f4443c818b017d005617a808912b228f452782e9009e0132008c0110026001c044853b2b260e840e58c49002a15bc034863524da1d6400783b50e2e377c27a89051216240c486890f004a10b42128b6d15fe2b243c187810aa6030c622820f0aee00ec52180c919ee076c028403b89ea01a403a803b0a6e195c6238326807701a45328461013a05dc500851f03d6336a00ac0110026001c044853b0e2e24144858903121a2f4c5b68aff0ff61e0c0108b370aa2154c2bb8425018631141078635002a046c51f8a430cd63df47ca8b670b59005629d8551084a2cdc01087fb2b26191400a803b0cd61ad406480518542340201dc7fb00ce48b409d86ff1759005629d959314fe19ac35a85f100ce185403040118026001c3a08005147a005444a8010802b001400980070e2e24343c180890cd6243c3c089031592242c57f88ed120a2f4c4ac83a10396312417a80690eb20ed431a8a730482076c039893b0bee1ddc3f280150d6617e40f887052259005610c81670441004638b890d0f06240c3fd890b15fe28f44ac808914de17c41e88d5122fa041431a8a73002a0142003c013000a004400182f5010602240038717121e1e0401d8b89018603cc3ab831306f6544201dc2f5000e1c5c044853b120a21545b68b37121a1e0c48588ed11b22f4c48182f501060c5c01d853505e215dc02b84af095a1e5c3c982630da61a1201dc6450a3a2e2403781f9015a1f6a003c08301121d044ac8a75149e1c5c482890b17a6214c46c88ed15fe001c44a825314e6578c3668d1715b616dc30991db11ca00ea003c717121623b4057890517a632e44868783120614744ac8089227214d41788057095612bc3cb80070f26217c2fb81e317d210ba001c013000a0e841eb800303b900fe4f581d48023004c0448717121a1e0c481890b11da24145b680110a762cdc01f853500d65124522406b8a76377c212866b0d4644e4178876d00dd00fe00980890e2e24145b68011166e008429d890d0f06214c0358a4514ae2e241d080c31bbe19ac6228425007e055c2e084b310f200c442a406b8026022438b890516da004459b853b121a1e0c48588ed17a6240c3518cb900d628e428e838500df02bc2bb879080d7004c0448011012a083c62280c317110046002801301120bd438b890f0f0224343c189030ff62b244858aff11da24145e9895914ea) (ReplayFast.packedGroup 5 0x418c0c64007800e0004009802d01121c6c4828b6d00a614ec486878317ae2e242bb8f3d0aa2202c644800d001e441c008400f96da14ec2a884250042014c59b8853001201c43e888790be6017a006cb6d00a62cdc0404007800a0004006871b121e1e04486878312162bfc4768905106a2f5c0038317002600b4044874112b229cc0078711220e00a400b801503d226041c8862d0cd63b2417f85b9003601fc10b880504d1005e2bb8088802b0014009808912b200040168741112a00a453a8bd70e22441c2a38835002a293c64480190772085c1c680170a461e4200ac00500262564000801d0dbe0052007c005001a29cc000871b121e1e04486878312162bfc0038317002600b40448741001e07a44c083910c5a19ac76485f7254201fa007c00500260004016800d001e1c6a00ec4cf1e364afc365832a802b0f5c3ee86530452474c19d81190249003e482890d0f0602245e9895914e6428442a92a105ce15dc4829063121a1e0c48588ed17a6003c3598523131a009a007c90b15fe241442986ab0dbe1f343ca87dd02ca194420385c0801b00340028013000e0004007802d01121c6c4828bd32142004638d890516da014c5e9906322720b9c0c6801c801f1d041298894801b001400086350d19001e0008013000a001c016808900c618d4007853b0019003e38d890d0f06242c57f886f11da24145eb8bd3147a29cc17080030066215404785410045003638d890517a6418c850803c800f004c0448007000200b438d890516da014c26a871b120a018c17080811489001e0008013005a0224002895914ea001c38d890b121a23b43c18028800f00bc51e4003843e0e3c6bc40018002004c0448005000e03b429d811505ea003412980910006037c0d1800f00da2b0439d818701ca038408e8011116a22cc3bd8ce5217a23ec3228553042600fa008c2db03d615dc31980111a2e123c47989352739004629786d90fba1e9c30b88fb26ae3062007c08901be14ec630810f022a044c366877d001e07a41c0801101c2016c30e80d6801f14ec00788b31162236441985f70175003e2bb866b001d004629d815d13d6033c67287a2801f02ec4509608801b004c0448005000e03b429d800d013600340098011000e037c0888089000a03b4000853b022a0e840e58c4900d249b43ac800f076a047400a810f013a0474070812925960c3c4d18848802b14ec6d78c61103a06da008c007001a037c0d6811302221b34205811c801b18d40038113035a04440098089000a03b4000853b022a00340878011034600dc1db811d0d7a1df400a837f0c2e006c03988b7116222f447688330f02)) (q (ReplayFast.packedGroup 4 0x1b7c3c487dd11be011c08e821d04b90066359842d1186008200bd0a1043e0e3c48340158a7607ac0688143033e1dac651821d0091003e044866b062e04543a082e30346003c96c85ef0c3a18ac154852f00fe104c039400f822a1b2c3298f1b0452228487e8709189206b2005c0890cd615dc08a80ff02de010c85a917d245a068c07a852f07ae0cec4508229023a087412b4009802600140448001005a001c006800301da14ec08a8bd316da2f5c850805300423dec2a886f51262202c212818d001206b417f81f306f60df40d183d717ea41b412f82010c7608a40b5400381be03b429d811502220b840158011001622cc2bb866b0eee000c355804b16ee0082001d0a116d2000a005c2e1001500360098007000a0004016808901da00343fc8829108e22cc474800f04a603fc0b790b50cd615dc08a80ff02de444c869922d0c5a14bc04c811d043a097400f8257008e1ddc6848787071e1b7a007c08901da14ec08882e1001e0046069839116e5003e088808901da19ac2bb80890c6a0b8429d8115035a044c88b8777102222fc02a400d8c9a022429d811516da2f5c0298021221636bc7bd8551101610940068317023a0b6c41b87870f72218c129804701fe05bc12e87f70ffe1fec3c185770cd604242c1400d97ae022429d81110006) (q (ReplayFast.packedGroup 1 0x14ec3a080090ff2211c44b88b3119a23a42bb866b0016003c0f48981072200441fe82e3079d003e044866b0aee037c00c8115001e228400b80150dea) (ReplayFast.packedGroup 0 0x1a800500260224000802d000e0034001831701da))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h84 h105 h113 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z814 u49 49),Z4026,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u1 Z1644 1),(R u48 Z2392 48)⟩,⟨⟨(R u71 Z301 71),Z3675,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4127,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2716⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1973 7),(R u56 Z2863 56)⟩,⟨⟨(R Z630 u69 69),Z3943,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1484 32),(R (R Z2195 u44 44) u59 59),Z3339⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z866,(R Z4047 u84 84),Z866,Z866⟩,Z1698,(R Z2430 u112 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3733,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4165,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,Z2753⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,(R (R Z1344 u28 28) u59 59),Z2011,(R u128 Z3095 128)⟩,⟨⟨(R u70 Z673 70),Z3961,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,Z2259,Z3386⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,⟨Z924,Z4068,Z924,Z924⟩,Z1746,(R u50 Z2560 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3776,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),Z1889,Z2788⟩,⟨⟨Z560,Z3903,Z560,Z560⟩,Z1411,(R u57 Z2076 57),Z3211⟩,⟨⟨(R u7 Z706 7),Z3983,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1540 32),(R (R Z2301 u46 46) u61 61),Z3432⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3642,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z4103,Z1013,Z1013⟩,Z1777,(R u113 Z2624 113)⟩,⟨⟨Z454,Z3809,Z454,Z454⟩,(R u57 Z1220 57),(R u70 Z1938 70),Z2818⟩,⟨⟨Z596,Z3921,Z596,Z596⟩,(R Z1451 u61 61),Z2161,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u48 Z746 48),Z4005,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1581 u96 96),Z2372,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z4031,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1655 1),Z2398⟩,⟨⟨(R u71 Z309 71),Z3707,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4134,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,(R Z2724 u61 61)⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,Z1307,(R u7 Z1978 7),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3947,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,Z2205,Z3353⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4052,Z898,Z898⟩,(R u50 Z1705 50),(R u48 Z2444 48)⟩,⟨⟨(R u1 Z370 1),Z3752,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,Z1853,(R u56 Z2757 56)⟩,⟨⟨Z525,Z3883,Z525,Z525⟩,(R Z1348 u59 59),(R u56 (R u48 Z2019 48) 56),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3969,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2269,Z3403⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨(R Z945 u84 84),Z4075,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1752,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z428,Z3783,Z428,Z428⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z569,Z3907,Z569,Z569⟩,(R (R Z1426 u84 84) u96 96),(R u57 Z2083 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1545,Z2311,Z3437⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3652,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1027 u5 5),Z4110,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1786,(R u113 Z2633 113)⟩,⟨⟨Z463,Z3827,Z463,Z463⟩,(R u57 Z1229 57),(R u70 Z1946 70),Z2832⟩,⟨⟨(R Z604 u5 5),Z3929,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1456,(R (R Z2167 u105 105) u122 122),Z3319⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4011,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1585 u96 96),(R Z2378 u112 112),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,(R Z4036 u84 84),Z847,Z847⟩,(R u113 (R u65 Z1676 65) 113),Z2419⟩,⟨⟨(R u71 Z313 71),Z3713,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4139,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,(R u113 Z2732 113)⟩,⟨⟨Z503,Z3866,Z503,Z503⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1994 71),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z647 6),Z3951,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1493 32),(R (R Z2220 u105 105) u123 123),Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3579,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4058,Z905,Z905⟩,Z1721,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R Z549 u44 44),Z3895,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1365,(R u56 (R u48 Z2028 48) 56),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3975,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u96 96),(R Z2274 u112 112),Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3620,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4080,Z957,Z957⟩,Z1760,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z437,Z3789,Z437,Z437⟩,Z1158,(R u6 Z1909 6),(R u56 Z2809 56)⟩,⟨⟨Z577,Z3911,Z577,Z577⟩,Z1430,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3245 128)⟩,⟨⟨(R u71 Z727 71),Z3993,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1560,(R Z2326 u125 125),Z3445⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3658,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4114,Z1035,Z1035⟩,Z1796,Z2681⟩,⟨⟨Z472,Z3831,Z472,Z472⟩,(R u57 Z1235 57),(R u70 Z1951 70),Z2849⟩,⟨⟨Z613,Z3935,Z613,Z613⟩,(R (R Z1476 u89 89) u125 125),Z2181,Z3323⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4015 u84 84),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1601 32),(R u48 Z2383 48),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3559,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z856,(R Z4042 u84 84),Z856,Z856⟩,Z1693,Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3719,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4157,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1844,(R u113 Z2739 113)⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,Z1333,(R u71 Z2002 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3957,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2252,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z4063,Z913,Z913⟩,(R Z1742 u114 114),(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z391,Z3762,Z391,Z391⟩,(R u7 Z1127 7),Z1881,(R u56 Z2768 56)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3899,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1373 u123 123),(R u57 Z2067 57),(R u128 Z3198 128)⟩,⟨⟨(R u7 Z700 7),Z3979,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1536 32),Z2289,Z3424⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3633,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4087,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1772,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z446,Z3803,Z446,Z446⟩,(R u56 (R u32 Z1178 32) 56),(R u6 Z1921 6),(R u56 Z2813 56)⟩,⟨⟨Z583,Z3917,Z583,Z583⟩,Z1439,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z735,Z3997,Z735,Z735⟩,Z1575,Z2361,Z3456⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3665,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1048,Z4121,Z1048,Z1048⟩,Z1803,(R (R (R Z2699 u84 84) u114 114) u120 120)⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,Z1275,(R u7 Z1965 7),(R Z2855 u120 120)⟩,⟨⟨Z622,Z3939,Z622,Z622⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨(R u1 Z800 1),Z4020,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2387 48),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z4027,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨(R u71 Z302 71),Z3677,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4129,Z1057,Z1057⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z487,Z3858,Z487,Z487⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1974 7),(R u56 Z2869 56)⟩,⟨⟨(R Z631 u69 69),Z3944,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1485 32),(R Z2196 u59 59),Z3341⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4048,Z876,Z876⟩,(R u50 Z1699 50),(R Z2431 u112 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3735,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4166,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,(R u56 (R u50 Z2754 50) 56)⟩,⟨⟨Z521,Z3880,Z521,Z521⟩,(R (R Z1345 u28 28) u59 59),(R u48 Z2013 48),(R u128 Z3096 128)⟩,⟨⟨(R u70 Z674 70),Z3962,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2263,Z3388⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z935,Z4071,Z935,Z935⟩,Z1748,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z421,Z3778,Z421,Z421⟩,(R u71 Z1144 71),Z1890,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z561,Z3904,Z561,Z561⟩,Z1417,(R u57 Z2078 57),Z3231⟩,⟨⟨Z709,Z3984,Z709,Z709⟩,(R u32 Z1541 32),(R Z2302 u61 61),Z3433⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3644,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4104,Z1019,Z1019⟩,Z1778,Z2626⟩,⟨⟨Z457,Z3823,Z457,Z457⟩,(R u57 Z1223 57),(R u70 Z1940 70),Z2819⟩,⟨⟨Z599,Z3922,Z599,Z599⟩,(R Z1452 u61 61),(R (R Z2164 u105 105) u122 122),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4006,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1582 u96 96),Z2374,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z834 65) 113),(R Z4032 u84 84),(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R Z1661 u49 49),Z2399⟩,⟨⟨(R u71 Z310 71),Z3708,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1073 6),Z4135,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1829,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z496,Z3862,Z496,Z496⟩,Z1312,(R u71 Z1988 71),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u6 Z638 6),Z3948,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2214,Z3355⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z4053,Z900,Z900⟩,(R u50 Z1707 50),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3754,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),Z1860,(R u50 Z2758 50)⟩,⟨⟨Z526,Z3884,Z526,Z526⟩,Z1353,(R u48 Z2022 48),Z3158⟩,⟨⟨Z682,Z3970,Z682,Z682⟩,(R Z1528 u96 96),(R Z2270 u112 112),Z3410⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3617,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z947 u84 84),Z4076,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1754,(R (R (R u50 Z2567 50) u52 52) u58 58)⟩,⟨⟨Z431,Z3784,Z431,Z431⟩,(R u71 Z1153 71),(R Z1901 u69 69),Z2806⟩,⟨⟨Z574,Z3908,Z574,Z574⟩,(R (R Z1427 u84 84) u96 96),Z2086,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3988,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1546,Z2317,Z3439⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3653,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1028 u5 5),Z4111,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1789,(R u113 Z2636 113)⟩,⟨⟨Z466,Z3828,Z466,Z466⟩,(R u57 Z1231 57),(R u70 Z1947 70),Z2843⟩,⟨⟨Z609,Z3930,Z609,Z609⟩,Z1457,(R (R Z2168 u105 105) u122 122),Z3320⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4012,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1589 32),(R Z2379 u112 112),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z849 50),(R Z4037 u84 84),(R u50 Z849 50),(R u50 Z849 50)⟩,(R u65 Z1679 65),Z2420⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3715,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4153,Z1079,Z1079⟩,Z1837,(R u113 Z2733 113)⟩,⟨⟨Z504,Z3868,Z504,Z504⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1997 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3952,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1494 32),(R Z2221 u123 123),Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,Z4060,Z907,Z907⟩,Z1724,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3896,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2061 u112 112) u120 120),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3976,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1533 u96 96),(R Z2275 u112 112),Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3625,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z4081,Z963,Z963⟩,Z1763,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z440,Z3791,Z440,Z440⟩,(R u32 Z1168 32),(R u6 Z1912 6),(R u56 Z2810 56)⟩,⟨⟨Z578,Z3912,Z578,Z578⟩,Z1431,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1571,(R (R Z2327 u105 105) u125 125),Z3446⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3660,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4117,Z1039,Z1039⟩,Z1798,(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z473,Z3832,Z473,Z473⟩,Z1237,Z1952,Z2850⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),Z2183,Z3325⟩,⟨⟨Z792,Z4016,Z792,Z792⟩,(R u32 (R Z1608 u28 28) 32),(R u48 Z2384 48),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3563,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z858 50),(R Z4043 u84 84),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1694,Z2425⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3721,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4159,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2742⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,Z1334,(R u71 Z2003 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3958,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1506,Z2253,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z4065,Z916,Z916⟩,(R Z1743 u114 114),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u65 Z396 65),Z3763,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1129 7),Z1883,(R u50 Z2770 50)⟩,⟨⟨Z555,Z3900,Z555,Z555⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2070 57),(R u128 Z3199 128)⟩,⟨⟨(R u7 Z701 7),Z3980,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1537 32),(R (R Z2297 u46 46) u61 61),Z3425⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3635,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4088,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1773,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z450,Z3805,Z450,Z450⟩,(R u56 (R u32 Z1181 32) 56),(R u6 Z1924 6),(R u56 Z2814 56)⟩,⟨⟨Z586,Z3918,Z586,Z586⟩,Z1445,Z2154,(R u128 Z3291 128)⟩,⟨⟨Z739,Z3998,Z739,Z739⟩,Z1576,Z2362,Z3458⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3666,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1051 u69 69),Z4122,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1806,Z2700⟩,⟨⟨Z480,Z3839,Z480,Z480⟩,Z1277,(R u7 Z1967 7),(R Z2856 u120 120)⟩,⟨⟨Z625,Z3940,Z625,Z625⟩,Z1481,(R Z2192 u44 44),Z3333⟩,⟨⟨(R u1 Z804 1),Z4021,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u48 Z2388 48),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z4029,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1649 1),Z2394⟩,⟨⟨(R u71 Z303 71),Z3699,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4130,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z490,Z3859,Z490,Z490⟩,(R Z1294 u58 58),(R u7 Z1976 7),(R u56 Z2875 56)⟩,⟨⟨(R Z632 u69 69),(R Z3945 u84 84),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1486,Z2201,Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z894 u84 84) u114 114),Z4049,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R u50 Z1701 50),(R Z2432 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3737,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4167,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1851,(R u56 Z2755 56)⟩,⟨⟨Z522,Z3881,Z522,Z522⟩,(R (R Z1346 u28 28) u59 59),(R u56 Z2014 56),(R u128 Z3097 128)⟩,⟨⟨(R u70 Z676 70),Z3967,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2264,Z3390⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨Z939,Z4072,Z939,Z939⟩,Z1749,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z424,Z3780,Z424,Z424⟩,(R u71 Z1148 71),Z1892,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z563,(R Z3905 u84 84),Z563,Z563⟩,(R (R Z1422 u84 84) u96 96),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3985,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1543 32),Z2304,Z3434⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3645,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z4107,Z1022,Z1022⟩,Z1780,Z2627⟩,⟨⟨Z459,Z3825,Z459,Z459⟩,(R u57 Z1225 57),(R u70 Z1941 70),Z2823⟩,⟨⟨(R Z601 u5 5),Z3927,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1453 u61 61),(R Z2165 u105 105),Z3317⟩,⟨⟨(R u32 Z751 32),Z4009,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1583 u96 96),(R Z2376 u112 112),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z4033 u84 84),(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨(R u71 Z311 71),Z3710,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),Z4137,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1830,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1991 71),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3949,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1491,(R (R Z2217 u105 105) u123 123),Z3359⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z4054,Z902,Z902⟩,(R u50 Z1710 50),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),Z1866,(R u50 Z2759 50)⟩,⟨⟨Z527,Z3885,Z527,Z527⟩,Z1354,(R u56 Z2023 56),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z3973,Z686,Z686⟩,(R Z1529 u96 96),(R Z2271 u112 112),Z3412⟩⟩,⟨⟨⟨Z189,Z3618,Z189,Z189⟩,⟨(R Z948 u84 84),Z4078,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1757,Z2594⟩,⟨⟨Z433,Z3786,Z433,Z433⟩,(R u71 Z1155 71),(R Z1903 u69 69),(R u56 Z2807 56)⟩,⟨⟨Z575,Z3909,Z575,Z575⟩,Z1428,Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3991,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1547,(R (R Z2323 u105 105) u125 125),Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3654,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4112,Z1032,Z1032⟩,Z1794,Z2639⟩,⟨⟨Z468,Z3829,Z468,Z468⟩,(R u57 Z1232 57),(R u70 Z1949 70),Z2846⟩,⟨⟨Z610,Z3933,Z610,Z610⟩,Z1462,(R Z2169 u122 122),Z3321⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4013,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1590 32),(R Z2381 u112 112),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 Z852 50),(R Z4038 u84 84),(R u50 Z852 50),(R u50 Z852 50)⟩,(R u113 (R u65 Z1682 65) 113),Z2421⟩,⟨⟨Z315,Z3716,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4155,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,Z2736⟩,⟨⟨Z506,Z3873,Z506,Z506⟩,(R Z1321 u122 122),(R u71 Z1999 71),Z3052⟩,⟨⟨(R Z656 u46 46),Z3955,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u32 Z1496 32),(R (R Z2222 u105 105) u123 123),Z3376⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z4061,Z909,Z909⟩,Z1730,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u1 Z383 1),Z3760,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1124 7),(R Z1876 u5 5),(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3897,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2062 u112 112) u120 120),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u7 Z695 7),Z3977,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2276,Z3420⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3629,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u28 28),Z4084,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1768,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z442,Z3792,Z442,Z442⟩,(R u56 (R u32 Z1172 32) 56),(R u6 Z1915 6),(R u56 Z2811 56)⟩,⟨⟨Z579,Z3915,Z579,Z579⟩,Z1433,(R (R Z2141 u44 44) u58 58),(R u128 Z3247 128)⟩,⟨⟨(R u71 Z730 71),Z3995,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1572,(R (R Z2328 u105 105) u125 125),Z3452⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3661,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4118,Z1041,Z1041⟩,Z1799,(R (R (R Z2695 u84 84) u114 114) u120 120)⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,Z1269,Z1958,(R Z2853 u120 120)⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,(R Z1478 u125 125),Z2185,Z3327⟩,⟨⟨(R u1 Z795 1),Z4017,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u48 Z2385 48),Z3505⟩⟩⟩,⟨⟨⟨⟨Z35,Z3564,Z35,Z35⟩,⟨(R u50 Z860 50),(R Z4045 u84 84),(R u50 Z860 50),(R u50 Z860 50)⟩,Z1695,Z2427⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3722,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4160,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,(R u113 Z2745 113)⟩,⟨⟨Z513,Z3877,Z513,Z513⟩,Z1336,(R u71 Z2004 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z668 70),Z3959,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,Z2257,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3603,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z4066,Z919,Z919⟩,(R Z1744 u114 114),(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u65 Z399 65),Z3764,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1130 7),Z1884,(R u50 Z2771 50)⟩,⟨⟨Z556,Z3901,Z556,Z556⟩,Z1404,(R u57 Z2072 57),(R u128 Z3200 128)⟩,⟨⟨(R u7 Z703 7),(R Z3981 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1538 32),(R (R Z2299 u46 46) u61 61),Z3427⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3639,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4089,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1774,(R u113 Z2621 113)⟩,⟨⟨Z451,Z3806,Z451,Z451⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R Z1926 u46 46),(R u56 Z2815 56)⟩,⟨⟨Z590,Z3919,Z590,Z590⟩,Z1449,Z2156,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u32 Z742 32),Z4003,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1578,Z2363,Z3460⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3670,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4123,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2703⟩,⟨⟨Z481,Z3840,Z481,Z481⟩,Z1286,(R u7 Z1968 7),(R Z2857 u120 120)⟩,⟨⟨(R Z627 u69 69),Z3941,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1482 32),(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨⟨(R u1 Z806 1),Z4022,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 Z2389 48),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u113 (R u65 Z828 65) 113),Z4030,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨(R u71 Z308 71),Z3706,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),Z4131,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,(R Z2723 u49 49)⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,(R (R Z1295 u28 28) u58 58),(R u7 Z1977 7),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z633,(R Z3946 u84 84),Z633,Z633⟩,Z1487,Z2203,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z895 u84 84) u114 114),Z4051,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,Z1704,(R Z2433 u112 112)⟩,⟨⟨Z368,Z3739,Z368,Z368⟩,Z1105,Z1852,(R u56 Z2756 56)⟩,⟨⟨Z524,Z3882,Z524,Z524⟩,(R (R Z1347 u28 28) u59 59),(R u48 Z2016 48),Z3098⟩,⟨⟨(R u70 Z677 70),Z3968,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2265,Z3401⟩⟩,⟨⟨⟨Z163,Z3615,Z163,Z163⟩,⟨Z942,Z4074,Z942,Z942⟩,Z1751,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58)⟩,⟨⟨Z425,Z3782,Z425,Z425⟩,(R u71 Z1150 71),Z1895,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z567,(R Z3906 u84 84),Z567,Z567⟩,(R (R Z1423 u84 84) u96 96),(R u57 Z2081 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3986,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1544 32),Z2306,Z3436⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3651,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4108,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1783,(R u113 Z2632 113)⟩,⟨⟨Z460,Z3826,Z460,Z460⟩,(R u57 Z1226 57),(R u70 Z1944 70),Z2824⟩,⟨⟨(R Z602 u5 5),Z3928,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1454 u61 61),(R (R Z2166 u105 105) u122 122),Z3318⟩,⟨⟨(R u48 Z752 48),Z4010,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1584 u96 96),(R Z2377 u112 112),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,(R Z4034 u84 84),Z845,Z845⟩,(R u65 Z1673 65),Z2408⟩,⟨⟨(R u71 Z312 71),Z3712,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),Z4138,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1833,Z2729⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z1993 71),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3950,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1492 32),(R (R Z2219 u105 105) u123 123),Z3372⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z903,Z4057,Z903,Z903⟩,Z1715,(R (R u48 (R Z2459 u46 46) 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3757,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1869,(R u50 Z2760 50)⟩,⟨⟨Z528,Z3886,Z528,Z528⟩,Z1356,(R u56 (R u48 Z2025 48) 56),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3974,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1530 u96 96),(R Z2272 u112 112),Z3413⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3619,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z952,Z4079,Z952,Z952⟩,Z1758,Z2613⟩,⟨⟨Z434,Z3787,Z434,Z434⟩,(R u71 Z1156 71),Z1905,(R u56 Z2808 56)⟩,⟨⟨Z576,Z3910,Z576,Z576⟩,Z1429,Z2126,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3992,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1553,(R (R Z2325 u105 105) u125 125),Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3656,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4113,Z1034,Z1034⟩,Z1795,(R Z2645 u123 123)⟩,⟨⟨Z469,Z3830,Z469,Z469⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2847⟩,⟨⟨Z612,Z3934,Z612,Z612⟩,Z1468,Z2170,Z3322⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4014,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1595 32),Z2382,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3557,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z854 50),(R Z4039 u84 84),(R u50 Z854 50),(R u50 Z854 50)⟩,(R u113 (R u65 Z1685 65) 113),Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3718,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4156,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,(R u113 Z2738 113)⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,Z1322,(R u71 Z2000 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3956,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1497 32),Z2251,Z3378⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z4062,Z911,Z911⟩,Z1741,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u1 Z385 1),Z3761,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1126 7),Z1880,(R u56 Z2767 56)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3898,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2063 u112 112) u120 120),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3978,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1535 32),Z2287,Z3422⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3632,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4085,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1769,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z443,Z3801,Z443,Z443⟩,(R u32 Z1174 32),(R u6 Z1918 6),(R u56 Z2812 56)⟩,⟨⟨Z580,Z3916,Z580,Z580⟩,Z1434,(R (R Z2142 u46 46) u58 58),Z3257⟩,⟨⟨(R u71 Z732 71),Z3996,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1573,Z2360,Z3454⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3663,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z4120,Z1045,Z1045⟩,Z1800,(R (R (R Z2696 u84 84) u114 114) u120 120)⟩,⟨⟨Z477,Z3835,Z477,Z477⟩,Z1274,(R u7 Z1962 7),(R Z2854 u120 120)⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,(R (R Z1479 u89 89) u125 125),Z2188,Z3328⟩,⟨⟨(R u1 Z798 1),Z4018,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u48 Z2386 48),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u50 Z863 50),(R Z4046 u84 84),(R u50 Z863 50),(R u50 Z863 50)⟩,(R u50 Z1696 50),(R Z2429 u112 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3724,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4161,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,(R Z2750 u125 125)⟩,⟨⟨Z516,Z3878,Z516,Z516⟩,Z1339,Z2005,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3960,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,Z2258,Z3385⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4067,Z921,Z921⟩,(R Z1745 u114 114),(R (R u113 Z2537 113) u114 114)⟩,⟨⟨(R u65 Z405 65),Z3775,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1132,Z1886,Z2787⟩,⟨⟨Z557,Z3902,Z557,Z557⟩,Z1405,(R u57 Z2074 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z704 7),(R Z3982 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1539 32),(R (R Z2300 u46 46) u61 61),Z3430⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3641,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4102,Z1004,Z1004⟩,Z1775,(R u113 Z2623 113)⟩,⟨⟨Z453,Z3808,Z453,Z453⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u70 Z1935 70),Z2817⟩,⟨⟨Z593,Z3920,Z593,Z593⟩,(R Z1450 u61 61),Z2158,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨(R u32 Z745 32),Z4004,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1579,Z2365,Z3467⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3672,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4126,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1821 u44 44),Z2704⟩,⟨⟨Z484,Z3841,Z484,Z484⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1971 7),(R u56 Z2862 56)⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1483 32),(R (R Z2194 u44 44) u59 59),Z3337⟩,⟨⟨(R u1 Z809 1),Z4023,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1640,(R u48 Z2390 48),Z3514⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
