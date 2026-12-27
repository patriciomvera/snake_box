import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2469868 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136904768684216) (lf 286727) (lf 286727)) (node (lf 29139809902627) (lf 126455917625396) (lf 29139809902627) (lf 29139809902627)) (lf 12953575611) (lf 68725987057693)) (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 138553901154406) (lf 7315267629) (lf 7315267629)) (lf 56630151028807) (lf 123710025212065)) (node (node (lf 10256524826167014998022) (lf 10200743941) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550824099) (lf 15906480325) (lf 1044962122311188646)) (node (node (lf 10805813397) (lf 10200743953) (lf 10805813397) (lf 10805813397)) (lf 279256166205636650) (lf 120960574849172) (lf 9298240007368015970476))) (node (node (node (lf 1089541) (lf 139104060407996) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 12885491776) (lf 15503581351) (lf 15503581351)) (lf 106115691421857) (lf 123709890928797)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (lf 1433647) (lf 57729796874309) (lf 9445746397716005191840)) (node (node (lf 31337759301641) (lf 14630469637) (lf 31337759301641) (lf 31337759301641)) (lf 103915996995733) (lf 14966972619) (lf 136905372803303)) (node (node (lf 12819112095) (lf 14630469649) (lf 12819112095) (lf 12819112095)) (lf 855786745484361882) (lf 122060220711062) (lf 132507192058063))) (node (node (node (lf 1368199) (lf 1157563658807279808) (lf 1368199) (lf 1368199)) (node (lf 3837138962656239321096) (lf 16107044936) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 9445602264933595480224) (lf 6510338127)) (node (node (lf 12013723795) (lf 3162439) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 120410416455883) (lf 15504007363)) (node (node (lf 1269787) (lf 1105937) (lf 1269787) (lf 1269787)) (lf 104465954128038) (lf 123709085573325) (lf 1071986469458690250)) (node (node (lf 53330676293657) (lf 102264782405656) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810925) (lf 1794139) (lf 508967238012370992))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 1017924579749298371) (lf 1008928926708973726)) (node (node (lf 117108257235091) (lf 3162467) (lf 117108257235091) (lf 117108257235091)) (lf 1080969475564880016) (lf 6241755211) (lf 127558517031076)) (node (node (lf 981871590655615122) (lf 14362001415) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511308765289616048152) (lf 51132995625029) (lf 16175177963)) (node (node (lf 6644080675) (lf 14227767336) (lf 6644080675) (lf 6644080675)) (lf 139101174472861) (lf 120960977551514) (lf 6577340466)))) (node (node (node (node (lf 548899) (lf 8389492828) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 138550545711156) (lf 11611185315) (lf 11611185315)) (lf 12953575583) (lf 105181121517887267174711324)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 3984766962290204688420) (lf 136355548954736) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 10671562903) (lf 12080021509) (lf 10671562903) (lf 10671562903)) (lf 33538661834773) (lf 5436465227) (lf 66528037642343)) (node (node (lf 14832345237) (lf 12080021521) (lf 14832345237) (lf 14832345237)) (lf 279255615845777434) (lf 51682885648406) (lf 7584211047))) (node (node (node (lf 565253) (lf 141304224751841) (lf 565253) (lf 565253)) (node (lf 22542605918217) (lf 123158187999296) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744825) (lf 139103053717661)) (node (node (lf 1812111379) (lf 3277107) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 468414498119122952) (lf 1859683)) (node (node (lf 252219172996694024) (lf 15435874309) (lf 252219172996694024) (lf 252219172996694024)) (lf 103915996881045) (lf 16040845519) (lf 59930565173323)) (node (node (lf 14966579355) (lf 15435874321) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 136904298930391) (lf 1080995317913796814))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 119860995244116) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 6376087631)) (node (node (lf 29138736029715) (lf 3162443) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 129207314784459) (lf 15906709731)) (node (node (lf 10404224882845128286226) (lf 327687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465551376534) (lf 1080978823360118928) (lf 1071985919098699946)) (node (node (lf 88521357631641) (lf 117657945423896) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187757) (lf 423388948615282762) (lf 132507192074417))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 1843297)) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (lf 3557187619) (lf 7315529805) (lf 57731273482311)) (node (node (lf 4093878299) (lf 15033171975) (lf 4093878299) (lf 4093878299)) (lf 16711622837) (lf 50583239802948) (lf 16980484331)) (node (node (lf 3615787041520735256611) (lf 15435874344) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9298023808194401697964) (lf 53332555817037) (lf 991336)))) (node (node (node (node (lf 1597573) (lf 68726725247036) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 117660227125306) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 123709890977949)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 127008023044291) (lf 123709890961569)) (node (node (lf 14429642899) (lf 12885426181) (lf 14429642899) (lf 14429642899)) (lf 270246767524986916) (lf 6375989323) (lf 66527500754985)) (node (node (lf 2214846487) (lf 12885426193) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 122610110881991) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 141304224555201) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 136352327729216) (lf 31339370061861) (lf 31339370061861)) (lf 106115557171361) (lf 9298167940976408625308)) (node (node (lf 5570224147) (lf 3277113) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 58829979623499) (lf 7181459523)) (node (node (lf 119307817394327) (lf 16107044869) (lf 119307817394327) (lf 119307817394327)) (lf 846776247694688404) (lf 62127843434569) (lf 495455339820105802)) (node (node (lf 8191210140627843104918) (lf 16107044881) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 123709622493337) (lf 1080995317645164718))) (node (node (node (lf 630801) (lf 3293443) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 123710025195735)) (node (node (lf 46731190542357) (lf 3342667) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 129207314768067) (lf 15906660517)) (node (node (lf 120407194837147) (lf 12482723847) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 5704933443) (lf 62129722712109)) (node (node (lf 123708011454621) (lf 128653061865496) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 423388398255423514) (lf 9445818464107210014896))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 126458870415456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14295802051) (lf 53332622934096)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11289668610479358230546) (lf 14027432139) (lf 468430992672604198)) (node (node (lf 6241394717) (lf 15704342535) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 50583239688212) (lf 139104127639725)) (node (node (lf 15235063971) (lf 16912449576) (lf 15235063971) (lf 15235063971)) (lf 9298023808193998979228) (lf 68725718605909) (lf 8121024568)))) (node (node (node (node (lf 1335443) (lf 139104127525053) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 128655343566906) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 292768064666468384) (lf 139103053766861)) (node (node (lf 401425) (lf 3309863) (lf 401425) (lf 401425)) (lf 12684992677) (lf 1035945575395639430) (lf 123709622460577)) (node (node (lf 18143619768341) (lf 14227767301) (lf 18143619768341) (lf 18143619768341)) (lf 270246767524872212) (lf 14027448519) (lf 62129453998121)) (node (node (lf 6375858207) (lf 14227767313) (lf 6375858207) (lf 6375858207)) (lf 855787295844221098) (lf 122060287959238) (lf 7449927727))) (node (node (node (lf 319495) (lf 141303419248833) (lf 319495) (lf 319495)) (node (lf 57728185999397) (lf 14630469704) (lf 57728185999397) (lf 57728185999397)) (lf 106115288670369) (lf 6510338139)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 58829979607107) (lf 1925347)) (node (node (lf 7969714099905612644488) (lf 16912449541) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12416508055) (lf 62128917192781) (lf 131407546245291)) (node (node (lf 53330676293663) (lf 16912449553) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 1008925627905638552) (lf 62129722499121))) (node (node (node (lf 1286289) (lf 3326217) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 123159664394326) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 123710025162911)) (node (node (lf 83418980732527781374738436) (lf 3195229) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607919) (lf 1053962173263995074) (lf 15637979301)) (node (node (lf 102815008776339) (lf 589831) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 5839151123) (lf 68727060930605)) (node (node (lf 8265006124671624773776) (lf 12080021544) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138605) (lf 122610245001371) (lf 9445818463007429755056))) (node (node (node (lf 647199) (lf 3277077) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 138553498501216) (lf 3020251173) (lf 3020251173)) (lf 43435608825923) (lf 53332488618016)) (node (node (lf 1237015) (lf 1089543) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 14027432133) (lf 131407277777095)) (node (node (lf 10805813403) (lf 16643981319) (lf 10805813403) (lf 10805813403)) (lf 1116998273120764056) (lf 121510330671253) (lf 139104396091597)) (node (node (lf 12013887651) (lf 116560312827956) (lf 12013887651) (lf 12013887651)) (lf 4362592303) (lf 53332555767885) (lf 136904835801273))))) (node (node (node (node (node (lf 548871) (lf 1153058409375531192) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 128654940913716) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 68725718556749)) (node (node (lf 1695889) (lf 3277079) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 131957099724906) (lf 4094009381) (lf 4094009381)) (lf 56630687899719) (lf 141302345490649)) (node (node (lf 10256777031044682629126) (lf 10201636888) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12550824083) (lf 15906611405) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 10201735192) (lf 12684894365) (lf 12684894365)) (lf 279256166205636634) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 73733) (lf 1153060608667254972) (lf 73733) (lf 73733)) (node (lf 1035923583015338118) (lf 116561118134336) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744829) (lf 139103322218701)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (lf 3288719403) (lf 468418346611163204) (lf 9445746397716005126304)) (node (node (lf 144128933447761928) (lf 14630821978) (lf 144128933447761928) (lf 144128933447761928)) (lf 99517816152213) (lf 16040714443) (lf 16712081641)) (node (node (lf 14966595743) (lf 14630920282) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 123709622509781) (lf 132507192058031))) (node (node (node (lf 1630343) (lf 1157561459784024256) (lf 1630343) (lf 1630343)) (node (lf 3837174991453258285064) (lf 16643981384) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 9445602264933327044768) (lf 6510338079)) (node (node (lf 12013756563) (lf 3211591) (lf 12013756563) (lf 12013756563)) (lf 26941189365801) (lf 129206509478091) (lf 15504007331)) (node (node (lf 50031738724379) (lf 1187975) (lf 50031738724379) (lf 50031738724379)) (lf 104465954128022) (lf 132506252353743) (lf 1071986469458690218)) (node (node (lf 87045020344130017658339344) (lf 105563317338136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810909) (lf 52233044189211) (lf 508966138500743216))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 1008928926708908190)) (node (node (lf 99516339626131) (lf 3228003) (lf 99516339626131) (lf 99516339626131)) (lf 1080969475564863632) (lf 7315497035) (lf 129757540286628)) (node (node (lf 1286173) (lf 14362402902) (lf 1286173) (lf 1286173)) (lf 11511308769138242289688) (lf 51132995624981) (lf 139104396091627)) (node (node (lf 2886000675) (lf 14362001448) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 122060489179290) (lf 1859763)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389492796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148056227) (lf 105565599039546) (lf 12148056227) (lf 12148056227)) (lf 12819325103) (lf 123709890978005)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 138554572243056) (lf 11879686315) (lf 11879686315)) (lf 98531217785703672605851654) (lf 141302345490593)) (node (node (lf 118208171548823) (lf 12080685108) (lf 118208171548823) (lf 118208171548823)) (lf 33538930286629) (lf 5436465223) (lf 62129454243913)) (node (node (lf 14832607389) (lf 12080783412) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 47834259308566) (lf 7584211023))) (node (node (node (lf 1122437) (lf 141304224751809) (lf 1122437) (lf 1122437)) (node (lf 31339370061863) (lf 126456722931776) (lf 31339370061863) (lf 31339370061863)) (lf 106115691323553) (lf 8265136760400524181660)) (node (node (lf 3422724115) (lf 3309875) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 468418346611163144) (lf 7181492323)) (node (node (lf 252219172996677640) (lf 15436128358) (lf 252219172996677640) (lf 252219172996677640)) (lf 846777897163571364) (lf 8781650092566125297862) (lf 59930565173291)) (node (node (lf 12819095703) (lf 15436226662) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 123709622509721) (lf 1080995317913796782))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (node (lf 32438747504683) (lf 123159530176596) (lf 32438747504683) (lf 32438747504683)) (lf 5570601027) (lf 6376087583)) (node (node (lf 46730922074131) (lf 3195211) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 120410416439491) (lf 15638225093)) (node (node (lf 10404368998033204142098) (lf 1105960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 1080987069898653840) (lf 1941613)) (node (node (lf 123705863954589) (lf 119856968712216) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 423388948615282714) (lf 141303419347177))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 131956025983066) (lf 129205167022243) (lf 129205167022243)) (lf 11953832472922519257092) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 3342701) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 6241755205) (lf 495453140528414790)) (node (node (lf 6241361947) (lf 15033491552) (lf 6241361947) (lf 6241361947)) (lf 12953526425) (lf 50583239802900) (lf 15906726093)) (node (node (lf 11208532131) (lf 15704342568) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 68725987057755) (lf 8121024568)))) (node (node (node (node (lf 1204359) (lf 141304224653533) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 119859250413626) (lf 56627600613411) (lf 56627600613411)) (lf 35738221944865) (lf 121510733455565)) (node (node (lf 1187857) (lf 3227941) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 127008023109831) (lf 141302345474257)) (node (node (lf 14429708439) (lf 12885991488) (lf 14429708439) (lf 14429708439)) (lf 270246767524986900) (lf 7449862223) (lf 57731273269289)) (node (node (lf 2080595991) (lf 12886089792) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 122610110881943) (lf 7449960527))) (node (node (node (lf 1105927) (lf 141303956250849) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 138551351017536) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 1826911)) (node (node (lf 3422773267) (lf 3326265) (lf 3422773267) (lf 3422773267)) (lf 11745452199) (lf 50033081278531) (lf 7181459491)) (node (node (lf 101715631349909) (lf 16107217008) (lf 101715631349909) (lf 101715631349909)) (lf 846777897163456660) (lf 62128917192783) (lf 495455339820105770)) (node (node (lf 1318945) (lf 16107315312) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 136903762026649) (lf 1076488969238724782))) (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 32438747488291) (lf 136353669906516) (lf 32438747488291) (lf 32438747488291)) (lf 6644392003) (lf 123710025195727)) (node (node (lf 46732801155093) (lf 3178833) (lf 46732801155093) (lf 46732801155093)) (lf 91880723694654925561987088) (lf 981897982156300482) (lf 15235326117)) (node (node (lf 102814874558611) (lf 12483354682) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 5704933395) (lf 68726792478797)) (node (node (lf 123708011454617) (lf 131951596797976) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021045) (lf 122610379350219) (lf 8892402629997261095088))) (node (node (node (lf 253959) (lf 3178773) (lf 253959) (lf 253959)) (node (lf 1053944578930204834) (lf 128657893703776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14295867589) (lf 53332622934048)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482931) (lf 13758980293) (lf 495453140528185382)) (node (node (lf 4093878293) (lf 15704580202) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 121510599237829) (lf 16980517101)) (node (node (lf 11476983971) (lf 102266661453876) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 51133398294557) (lf 141303956185305)))) (node (node (node (node (lf 1597587) (lf 140754468831452) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 131953878499386) (lf 11745419427) (lf 11745419427)) (lf 292768064398032928) (lf 139103053766813)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (lf 15906218149) (lf 44535120453701) (lf 141302345441441)) (node (node (lf 13745439023113) (lf 14228168788) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447603) (lf 14966989007) (lf 66527500509225)) (node (node (lf 3468267126628559306774) (lf 14228267092) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 855787295844221082) (lf 122060287959190) (lf 132507192090855))) (node (node (node (lf 581639) (lf 1157563659344281824) (lf 581639) (lf 581639)) (node (lf 57727112224777) (lf 15033172040) (lf 57727112224777) (lf 57727112224777)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 12175256455500821782594) (lf 1859779)) (node (node (lf 7969822186296669536392) (lf 16912523388) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819259543) (lf 62128917192777) (lf 130307900137643)) (node (node (lf 35736342732825) (lf 16912621692) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 1117012018962530456) (lf 508967238281003088))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 126458199326806) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235326147) (lf 122610245099727)) (node (node (lf 83418980840616371454885892) (lf 3277149) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132504104607917) (lf 1679437) (lf 15906414757)) (node (node (lf 120409073901723) (lf 1105992) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023593) (lf 6107586627) (lf 13429734148749316948012)) (node (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (lf 106115557138589) (lf 122060556427466) (lf 811091))) (node (node (node (lf 647215) (lf 3293461) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 128658296356966) (lf 7315234859) (lf 7315234859)) (lf 47833655337027) (lf 123710025212121)) (node (node (lf 47830433718291) (lf 1187845) (lf 47830433718291) (lf 47830433718291)) (lf 1532083) (lf 14832771277) (lf 131407277777063)) (node (node (lf 10537361557) (lf 16644104312) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 120960776315076) (lf 139104396091565)) (node (node (lf 8338730055520019054755) (lf 117659824472116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4362592287) (lf 68725987057749) (lf 140754200363224))))) (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 10773096719422698307588) (lf 131953475846196) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115691405471) (lf 68725718556701)) (node (node (lf 1302663) (lf 3162395) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 136355146301546) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 10268893331) (lf 327685) (lf 10268893331) (lf 10268893331)) (lf 1482805) (lf 8707854109071898132676) (lf 1071983720075411622)) (node (node (lf 14832378013) (lf 327697) (lf 14832378013) (lf 14832378013)) (lf 279256166205571098) (lf 1761367) (lf 62129856929895))) (node (node (node (lf 172037) (lf 7449862207) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 117660629778496) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 139103322218653)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 360328107062231048) (lf 9445746397715736690848)) (node (node (lf 252219172996694036) (lf 15033171973) (lf 252219172996694036) (lf 252219172996694036)) (lf 103916265447573) (lf 14966972615) (lf 136355549880550)) (node (node (lf 10671579287) (lf 15033171985) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 136903762043093) (lf 131407411994831))) (node (node (node (lf 40134926082057) (lf 3162371) (lf 40134926082057) (lf 40134926082057)) (node (lf 3837174995301750325256) (lf 16912449608) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 9445602263833815416992) (lf 6376087639)) (node (node (lf 801725406134829203) (lf 3227975) (lf 801725406134829203) (lf 801725406134829203)) (lf 35737416622121) (lf 120410282221763) (lf 15772442819)) (node (node (lf 50031738740763) (lf 10200743943) (lf 50031738740763) (lf 50031738740763)) (lf 101167016493206) (lf 132506252353741) (lf 1071986469458493610)) (node (node (lf 87046200935750735069642768) (lf 10201137176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 95509714816837451367415836) (lf 51133398278171) (lf 141303419363565))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 123159932829786) (lf 102816082649251) (lf 102816082649251)) (lf 46734143692867) (lf 1008928926440472734)) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 5436448837) (lf 129757942939812)) (node (node (lf 2214830107) (lf 14630469639) (lf 2214830107) (lf 2214830107)) (lf 12953526453) (lf 46734814781461) (lf 132507057873101)) (node (node (lf 3422871587) (lf 14630469672) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 1810525) (lf 1851570)))) (node (node (node (node (lf 1204357) (lf 8389361724) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 12482838586) (lf 12148121765) (lf 12148121765)) (lf 12819325087) (lf 123709890977997)) (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 123709890961617)) (node (node (lf 14429659287) (lf 12482723845) (lf 14429659287) (lf 14429659287)) (lf 31339638464533) (lf 6376005711) (lf 62129454243881)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 51682885550102) (lf 7584210991))) (node (node (node (lf 1220741) (lf 141304224686305) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 128655746220096) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 9298167940976811278492)) (node (node (lf 5570207763) (lf 3211577) (lf 5570207763) (lf 5570207763)) (lf 11879702695) (lf 468418346611146760) (lf 6913024067)) (node (node (lf 101715094462613) (lf 15704342533) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163571348) (lf 1712209) (lf 59930564976683)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 136903762043033) (lf 8855513644349823500462))) (node (node (node (lf 237585) (lf 3227907) (lf 237585) (lf 237585)) (node (lf 32438613270563) (lf 126458065109076) (lf 32438613270563) (lf 32438613270563)) (lf 6644342851) (lf 6376054863)) (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 129206509461699) (lf 15638225061)) (node (node (lf 87421711769747) (lf 12080021511) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542185) (lf 5839167571) (lf 68727060930667)) (node (node (lf 123705863954585) (lf 123155503644696) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472891) (lf 423388948615217178) (lf 141303419314353))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918561476612) (lf 53332690051105)) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (lf 3959840803) (lf 7315497029) (lf 495453140528414758)) (node (node (lf 2214830101) (lf 15435874311) (lf 2214830101) (lf 2214830101)) (lf 16711688377) (lf 46734747664404) (lf 15906726061)) (node (node (lf 11476967587) (lf 16107044904) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 53332555816989) (lf 991288)))) (node (node (node (node (lf 1335431) (lf 141304224653501) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 123157785346106) (lf 56628003282983) (lf 56628003282983)) (lf 292768064666533936) (lf 139103053766869)) (node (node (lf 139273) (lf 3309861) (lf 139273) (lf 139273)) (lf 12685025453) (lf 963883583311200390) (lf 123709890896033)) (node (node (lf 7895918115861830975622) (lf 589829) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 252230719546621972) (lf 4058707078566841499718) (lf 66528037642313)) (node (node (lf 4228112411) (lf 589841) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 119311441649815) (lf 7449960495))) (node (node (node (lf 73735) (lf 141303956250817) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 14227767368) (lf 57727649128485) (lf 57727649128485)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 58829174300739) (lf 13060772241828601151522)) (node (node (lf 119309428007061) (lf 16643981317) (lf 119309428007061) (lf 119309428007061)) (lf 12416606375) (lf 53331750395977) (lf 495454789460115498)) (node (node (lf 35736342749209) (lf 16643981329) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860061) (lf 136904298930329) (lf 1974385))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 138552693194836) (lf 58827831894059) (lf 58827831894059)) (lf 3615931174303144902723) (lf 123710025195679)) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 1053955576194228418) (lf 15906709701)) (node (node (lf 120407060603027) (lf 12885426183) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 6107619411) (lf 68726792478765)) (node (node (lf 7084274890716363292816) (lf 136349643374616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021037) (lf 122610379350171) (lf 9445818464107209818288))) (node (node (node (lf 385031) (lf 3195157) (lf 385031) (lf 385031)) (node (lf 1053944579064422562) (lf 131956428636256) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 954875284410613892) (lf 436900847076114464)) (node (node (lf 7822230220957683957892) (lf 57349) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 14832738507) (lf 495452590436827174)) (node (node (lf 6241361941) (lf 16107044871) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 121510599237781) (lf 16175177933)) (node (node (lf 12013854883) (lf 105565196386356) (lf 12013854883) (lf 12013854883)) (lf 35738356244511) (lf 68725718605901) (lf 141303956185273)))) (node (node (node (node (lf 1597603) (lf 140754468831420) (lf 1597603) (lf 1597603)) (node (lf 127005338427555) (lf 136351925076026) (lf 127005338427555) (lf 127005338427555)) (lf 292766964886405152) (lf 123709890928845)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (lf 15906349229) (lf 57729259987013) (lf 9445746397716005191888)) (node (node (lf 31337759301653) (lf 14362001413) (lf 31337759301653) (lf 31337759301653)) (lf 101716973740197) (lf 16040730831) (lf 16175145191)) (node (node (lf 10805829787) (lf 14362001425) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 118761685827734) (lf 132507192090831))) (node (node (node (lf 1122439) (lf 1157563659344281792) (lf 1122439) (lf 1122439)) (node (lf 31339370061833) (lf 15435874376) (lf 31339370061833) (lf 31339370061833)) (lf 9445602264933595545776) (lf 53332690001999)) (node (node (lf 12013707411) (lf 3227973) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 12175328513094859710530) (lf 1859747)) (node (node (lf 7969822190145161576584) (lf 139271) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12013854871) (lf 101553310987325458780586000) (lf 131407411765419)) (node (node (lf 53328528777241) (lf 10200875032) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311917) (lf 1117015867454570648) (lf 508967238281003056))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 128657222615126) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 86321931657363) (lf 3342685) (lf 86321931657363) (lf 86321931657363)) (lf 864788446912544912) (lf 5436448843) (lf 129757943185604)) (node (node (lf 120409073868947) (lf 14227767303) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023577) (lf 6107586579) (lf 13429788191944845393964)) (node (node (lf 2617548835) (lf 12885426216) (lf 2617548835) (lf 2617548835)) (lf 139101174472885) (lf 122060556427418) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 56629748359235) (lf 123710025212113)) (node (node (lf 47830836387863) (lf 1089553) (lf 47830836387863) (lf 47830836387863)) (lf 1466531) (lf 15906513101) (lf 1071984270166999238)) (node (node (lf 12684861595) (lf 16912449543) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 120960776315028) (lf 16980484301)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 4228341807) (lf 53332555767837) (lf 140754200363192))))) (node (node (node (node (node (lf 548883) (lf 68726792364093) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 136351522422836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12953575599) (lf 105180088500219139439820828)) (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 138554169589866) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 118207768879251) (lf 1089576) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 1695823) (lf 1908841)) (node (node (lf 12684861589) (lf 1187880) (lf 12684861589) (lf 12684861589)) (lf 270248416591036442) (lf 51682885648454) (lf 7584211051))) (node (node (node (lf 303109) (lf 141304224751857) (lf 303109) (lf 303109)) (node (lf 31338833174565) (lf 119859653066816) (lf 31338833174565) (lf 31338833174565)) (lf 106115691389089) (lf 139103053717709)) (node (node (lf 1543675923) (lf 3162419) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 3837283095438648967176) (lf 9445746396616225063072)) (node (node (lf 252215324504653832) (lf 15033475168) (lf 252215324504653832) (lf 252215324504653832)) (lf 101716973625493) (lf 16040714439) (lf 1925227)) (node (node (lf 12819095707) (lf 15033573472) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 119311441764505) (lf 131407411994799))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3837174995301750308872) (lf 117661971955796) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 1220629) (lf 3342663) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 129206375243971) (lf 15772442787)) (node (node (lf 50031738707987) (lf 10201653272) (lf 50031738707987) (lf 50031738707987)) (lf 104465954029718) (lf 1008921229322190992) (lf 1062978719843958954)) (node (node (lf 87046201075363972919820304) (lf 116558433779736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187765) (lf 50033349713947) (lf 141303419363561))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 46734412128323) (lf 1004422578034032798)) (node (node (lf 117110136283283) (lf 3195245) (lf 117110136283283) (lf 117110136283283)) (lf 3959857203) (lf 6241787981) (lf 1892455)) (node (node (lf 1946378261) (lf 14630838362) (lf 1946378261) (lf 1946378261)) (lf 12416622745) (lf 51132995510293) (lf 132507057873069)) (node (node (lf 6644129827) (lf 15033172008) (lf 6644129827) (lf 6644129827)) (lf 7084401006900703232156) (lf 53332555817045) (lf 2039929)))) (node (node (node (node (lf 1335429) (lf 68726725247036) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 116560715481146) (lf 810742502000967812) (lf 810742502000967812)) (lf 864796144299262110) (lf 139103322218715)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 127007486173379) (lf 141302345474265)) (node (node (lf 10671546515) (lf 12483338298) (lf 10671546515) (lf 10671546515)) (lf 33538661720085) (lf 5302214727) (lf 66527500755017)) (node (node (lf 2214846491) (lf 12483436602) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 423386199232135190) (lf 7449960551))) (node (node (node (lf 1351813) (lf 141304224686273) (lf 1351813) (lf 1351813)) (node (lf 57727649128487) (lf 131954281152576) (lf 57727649128487) (lf 57727649128487)) (lf 106115557171377) (lf 9298154428528259072156)) (node (node (lf 1812127763) (lf 3227961) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 1663051) (lf 6913024035)) (node (node (lf 119307280507029) (lf 15704563818) (lf 119307280507029) (lf 119307280507029)) (lf 828761849185206420) (lf 53331750412361) (lf 58830516477995)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 136904298930389) (lf 1080995317913600174))) (node (node (node (lf 368657) (lf 3260675) (lf 368657) (lf 368657)) (node (lf 58826892337187) (lf 128657088397396) (lf 58826892337187) (lf 58826892337187)) (lf 5570617411) (lf 6376054815)) (node (node (lf 29139004497941) (lf 3260747) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 129207314800843) (lf 15906660549)) (node (node (lf 102815008792731) (lf 12080701492) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 6107603027) (lf 62129722712141)) (node (node (lf 123708011454623) (lf 126454038577176) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665325) (lf 414381199000682522) (lf 9445818464107210014928))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13758931139) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (lf 3959840787) (lf 7315628109) (lf 4058752127208773959718)) (node (node (lf 4093911069) (lf 15436144742) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 414377900465750036) (lf 139104127639757)) (node (node (lf 12013838499) (lf 16643981352) (lf 12013838499) (lf 12013838499)) (lf 9298010295745849426076) (lf 51133398294605) (lf 8121024568)))) (node (node (node (node (lf 1597575) (lf 141304224522429) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 126456320278586) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 292768064666533920) (lf 121510733455517)) (node (node (lf 270353) (lf 3227943) (lf 270353) (lf 270353)) (lf 15906250925) (lf 1035941177349128326) (lf 141302345474209)) (node (node (lf 1253401) (lf 1089608) (lf 1253401) (lf 1253401)) (lf 270245118056103956) (lf 14027448523) (lf 66528037642281)) (node (node (lf 6375596059) (lf 1187912) (lf 6375596059) (lf 6375596059)) (lf 102816351084699) (lf 122609976533143) (lf 7449927759))) (node (node (node (lf 188423) (lf 141303956119745) (lf 188423) (lf 188423)) (node (lf 31338833158153) (lf 14362001480) (lf 31338833158153) (lf 31338833158153)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 3025491222364862709779) (lf 3350935) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452267) (lf 58829979639883) (lf 1892579)) (node (node (lf 6789122479188201341064) (lf 16644087928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819308695) (lf 62127843418185) (lf 131407546245323)) (node (node (lf 53328528793625) (lf 16644186232) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977645) (lf 1117015867454570708) (lf 62129722695761))) (node (node (node (lf 9887797121271134814212) (lf 3178761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 119861129461846) (lf 58827831861283) (lf 58827831861283)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 83417800140907063963435012) (lf 3342673) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849709) (lf 1053962173398221003) (lf 15906709669)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 5839151171) (lf 68727060930637)) (node (node (lf 8264866511433774596240) (lf 138548666662936) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100906021021) (lf 121510733373595) (lf 9445818464106941382832))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 136354475212896) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 53332622835744)) (node (node (lf 7822230220957885309060) (lf 1105925) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 15906480331) (lf 128108608643271)) (node (node (lf 6241624093) (lf 16107233392) (lf 6241624093) (lf 6241624093)) (lf 136902151184537) (lf 119311307415701) (lf 16175177901)) (node (node (lf 15235080355) (lf 12080185396) (lf 15235080355) (lf 15235080355)) (lf 4362592315) (lf 68725718605853) (lf 141303956054201)))) (node (node (node (node (lf 873787397950718084) (lf 140754468700348) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515811) (lf 138550948364346) (lf 15503515811) (lf 15503515811)) (lf 106115691421873) (lf 139103322218709)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (lf 8707709976289488486564) (lf 57729796874311) (lf 8302034753247350751392)) (node (node (lf 31338296188951) (lf 14362386518) (lf 31338296188951) (lf 31338296188951)) (lf 103915996995749) (lf 13893198023) (lf 16712016103)) (node (node (lf 10805829783) (lf 14362484822) (lf 10805829783) (lf 10805829783)) (lf 846779546229620890) (lf 999917878962077846) (lf 132507192090799))) (node (node (node (lf 1237127) (lf 1157563659344150720) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325284) (lf 15704342600) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602264933595545760) (lf 6510338135)) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 113813212455107) (lf 15772475619)) (node (node (lf 7969822190145161560200) (lf 1187847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819161239) (lf 101553901283135817486237712) (lf 129207851638955)) (node (node (lf 53330676293661) (lf 98966247473176) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311901) (lf 1117015867454554264) (lf 508967238280806448))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 131955757547606) (lf 102815948431523) (lf 102815948431523)) (lf 15235342531) (lf 1008928926708973774)) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328720) (lf 5167996997) (lf 129757943185572)) (node (node (lf 837756402579759250) (lf 14228185172) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 1744981) (lf 13429788193594314162220)) (node (node (lf 2885984291) (lf 589864) (lf 2885984291) (lf 2885984291)) (lf 139101174472877) (lf 999920078253801626) (lf 679987))) (node (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 136354877866086) (lf 4094042157) (lf 4094042157)) (lf 47834058006599) (lf 141302345490653)) (node (node (lf 47830836371475) (lf 1187973) (lf 47830836371475) (lf 47830836371475)) (lf 1466515) (lf 14832738501) (lf 1071984270166999206)) (node (node (lf 14832345243) (lf 16912539772) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 118761551593620) (lf 16980484269)) (node (node (lf 24741763391523) (lf 123157382692916) (lf 24741763391523) (lf 24741763391523)) (lf 4228341791) (lf 68725987057741) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p2469868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de45d2cab700d62e8e1f0881e9743206c40e83df156d2e7e1a9804502552e762f185db0b4202fc30d815e956f186c55b4b9b87ba0cb25ccc5a70b392e5e32b869c972b08441214b9386a21fb25c8c7a10df92e3e3a586dc96ff087c1a24b7b8d1604f25b8c29900d52d363c48b74964f0dd43ff424186ea1ff208fc935164e090408f8901169a2d825a3c21106890906593893504820d2c07c8027004a2dc4488882b12722d4c5a34b71869a2412594c5ad100109064848b27069624d45b88b2906962dc438380f9004e008c2088b4315ce08445bd893104822412594c911106e24943f9834b023e240407c88fb11ee0084594424185a209025bdc7f3023e240407c88fb11ee0084419804b027a04ec0c081a103b12dc608f890110022d362d68b7112392ce63a587be964f24d4593811f12022dc45bf8b7b1212009c012880116721c1c07c802700462d341a24b27926a047c48080f9123a16b45938b7f823e0dbc4804b29809604ec0768b2912312dee5bd8b7f023e24041ba8b710ffd2dfe5bd8b8f0fe6047c480837501f223ec47b8021169624640768b7e971f047c480837510022dc62d98b7096f7247408f890106ea16b440080f916f52dfe025813a96fb0b441234b77836604f25bac4830dd52dce35c87e4966f05740624af386ae1fb208fc11f126a2bcc1af890495e7047c59b4aed90fa23c4446487186ba1fb242ac2f5078e0caa209c07d10aa21c208fcaed0826047c5798b7c969f0ec41c14b47921a0b9c5bf4b3d8a7619da579cb7716e9104e57680f9167a104c5a3891106da2bca5a3cb5f03822dcc492441396be2d1c5b58909004e008c3fd8707120a091c013802508260c625a3caff12212cf659e8925106e20a44888939168e2424573836904222d3a59ecb910fee2d7c0e0891110562d4c49c890d171e2424573821116792e465af81c1122220ac1b6893916a624345c7890916f620025c7c02715c12dee383802700462b9c5a6c21116992d560ae85e295db247407c8aed16aa2dec5bb891116c2169448c85a9124a00a401285710bca17ec5c3893896c30d2c3ff4b5596aa16a42d2892512322ca45bb8910965300a40128b2896ab0d2c593c029004616745b0880095db24745938aed0b5224942d289191722244401480250ae2009c01285e50bf624e440f83a307ba2d52576c0f9123a2c9c3fd87070b3a11dc014802315d92e2e22b8496964f247407c8029004a2e2c4888837105620d4492893912622e3c2d28b26971f245429d80290046167423b84a4971724740128023171616a45c78924972300940118b8f838204aa5c6c36910012e2e48e80f9004a008c2ce8477122a04ac0e08925106624c4014802309521c644824b898eea01aa5c3c3dd103d2e163b087d297071d2c4054b818eea1f625b1c77916c52dfe1d8831696fb0d2c5794b7b92120d4c4824af38ffa1c1c5798b798e3e24a2579c02900462bca5bbc35912092dd64888837106a2494498863f0cee14ec48a4b738b5e2dc65a5891896a710045a94b6f857202425b6c7210ff52dae1b487fe96d30dcc3ff4b678e1e1fba5b2c6510b352d8e3bd806a964f2c9c48c4b618e0e11dc57646f58f1e1bd2442c8f111092d7e01280230255221e479888696bb0bec1e6839a967b20d449880270046241459e824296b713442f04b5987ba0d9421f4b5787a60e6a5aac31912112d4e17d834296a30ca43714b47804e00945a34b4f804e008c5a589190b5e20043838b4d848624125a5c029004a2d125a4c47300d52d1e1dd8318968b15342b64b4385e60da41a14b418756203259fc77f00d52cf638c8914967712442d04b3985ca0c5259bc7ed12692cd6313881a966716a4598c8370ff52cbe2d28800965b16943ff4b2b86e61ff2594c82b12722c9e2fd8570964b0bcc1b28342964719742d04b2189a2178a571c5a915c52c7e3b987d8963b0f7c0354b1b90561ffa58cc6ab162f1e3c3754b158bd62032589c4810dd52c462a186a2961f0fdc20a4b0d8b5e1fea585c2ff05fa007a44bc8ef112d2c264158b0786da1ff2582c2e706292c0e1738b01804e009418a4aff86da1ffa57ec71f0ff52bee3b4881c95f311dc2c34af786e620d43fe48c591de231257ac6ab0fc12bce48a848309512bc61b28ae895df11dc3754aed89522452575c54f0ad92ba61ee844495cf0bcc1b4834495cb1c84571c8330ff5228647688a095c30b9c1d8831095bf13fc0354add87b201aa565c4f515952b6e2d2859a95b3112426f84bb08d62b5e46488f111712b5637086df0a021ddc0354ad38dc21b7c280847495a3149c15e8090959f1b0c00f4acd8f0a29c2565c4f710352b261c785dc958f09741ce4ac588ee118c2304ac38d7a1f92560c9cd01a627fa54eca9d00152afe063856a957b07f43714abb82ba1772425c84b019a21240054ab9841e1b8a55bc61900d52ad61808303003d2ace4348ab180ae212c42e4aaf8f0a1bb2556c847019a2116422800a95571b14268874695531b14363801e954f002c02b884511e2216a552c8f110891dc63b8876f00d52a8e17a83c707352a861dd880a953f132c2304a9d80fa21244798868953721a403e4a9988b611643a04a97821a167254ac7090fd50c8e10582f90646007c238857e952703b42bf4a918e121fa2547c02d017605ec0af807f00d5) (q (ReplayFast.packedGroup 6 0x26dc317898315e21fb258fcb1f136e127c2d785b51306266c34785e5179a262c2f2836905e61ff461080c7065e32ae36687e495d3028404f837315d12c7e4d18645163d21ae435807c963f2c7c3f64c158e3a1b7258fc49f1346179458f861f1336265c2aa85690b0e304e24e87e895e30d741ab899315e2262a58fc34b093e1a3c02c805d0bca26ec31785b1193a260c1ae8992893f268c04f809d00b201744d3862b0c5a30546098b1f026e0d2c2d989b70b4e267c4cb85e50aaa18d42c387f1093e19c258fc9a70bca32ac4db85a5132e267c2aa863519522c7c656cbc913552c7e41380a301421c8458f4ca98c6a32a2655c983134e179431c899715e6262c050809f187a19cc4d981c1132620bc1ee84450696329e6168986982703e460986390b4e329a609c63901f2304c653c99f0aaa1622609c9830bca16944cb89b7194e304c4178ca9987a26ca653c9b713061794579898b15e23232652c7730fa9328e35b89aa99431d344044c9f89a22aac1cb85e2989711c436e86f908c130d604f809d06ea16cc5544aa586ba312c4c1810501da30d2438c00b154a2232407c80f10e2020c03f86650c16199a64ac0a30142325264dc53b190b1e243dd4c6985ea0e6a554c0ed027d203e64289bb10e2179405180a1013e020c040894311fe203c4db8c691366326c1a58c6d13261fa4383880d10120e8c3a5843b0fa610044c783b113160bcc19687e501ce2b3c55487b2993b028404f8c4d0889326e40787ed136d32563ec8c6b8e962022634cc851376203c4db85e518d219fc64a8c6a99330ec44064c978e2e1faa64ac34b19271fac645c717130d31ae050809f101a20241d1874d088a26bc4c986b9178e31aa407cc85137621c431985e5128623fc2d28c891306322c40087ff0cfe269c64789b31082324c17987e5192a0e8c2118b4302222aa44d7874d101d3256366832a992726ec050809f131620341d183b108763246200898e991f20d4646cc631325322e64289bb0bca0db41b48993178e262a644c09f013a0434643c36f02793216438808300fe185430f866299071e14640c6ab0dd531fe0a085ca98fb0bec1cc4c7781ce0cc2636c09f013a0d2c1ae8983021a169c09e4c59821a2e62438cc5910e226cc6368c7718f71c1c3f48723136d31e62d68b2698ef1d8c05180a118e61e6c3ec89ab104e31d64db87e90e22261a639c0a301421f5c40987d298e3028c05088270e421f5a637c72718db028c0508c6d136e209c3918b1e98db1fa43f687070146028404180810ee61f643e9882f0f66264c35b835118d71f94179898a90e321c4634c9a70c6617946324c678e3e1ec2632cc3d132d318e0e0867298c307f40698314987b14ec3384871987a266c2f2867b0cfe19444d18871136e1ffc5b5898b0a9e0dbc6304c5f85a21052438c99b187a19444d1854f10e2262c33d8b931326179462f8c619796260a62fc09f013a3176086836b027921c661e867f0cf6316404f809d15e2264c5f588711306043409e4c5b80b223fc086811101e52bc6050809f15e1316661e805d00b218c4328862e987b020c03f86650cf630f262bc16d0ce53156231856898a7016c47f81ef041d313e2a68bc8959f250c47f86c1159d312e04f809d06960d7409e8982987b266c4cf8c4b136e30f42f28c4f18a3260c3f6835f130d313e04f809d0272031c6104c4d87462032625cc3d133e266c2f2809f013a311433f8c4b130604e4063899b1842267a625cb6b179a262a624c483132d311e1688244988b020c03f866498870db44c94c418a9a18cc2c44c3f97d604fa61ec99b0c6630ca61dc35f185930e64c38c378e36265a61ac09f013a01fc4a1811506ce04fa619c0f91863267c617c54d0b1130b638d87ee98570b443de4c2981f22d0a613c54d0ad130961c7815e984718fc3384c218a9a15aa60fc21f0e09307610f87009837179c2b54c1580ba016460a4c198c1e207a60bc54f0ad52cf60e08b3c982b15d43154c1390e2264a608c4d50bc5303e3d987d6981b120c58b4c0b8a9a17ec2b54c098f7614ec4cb4c0786d20bcc1954c058a761f0a601c7070fd130061b2844497ff269c5fec5fb10112fee416882297f31794231858097ef1d2c4104bf583822fce1fb841697e315442a98aa697df0bdc17c801e97db24fc47d8093019603445534beb86961fb2424c8f310912fa629d8be78f0e1eea5f2c1bf15672acc03e4be386961fc25f0c28304fa10725efc53b0f752f7639a873309c612ea5edc7e9136d2f660678312968b034c5a24bd78f1e26ba5eac78f0dd92f4e1a88bd185ce2f3e1d2831090b7216c02b48478c6618e44234bcd8a9a2f2e069856a908f176c4d14845908e21125e4c4830b0d2f1e1dd880c978b034c18948c984a2095c2e585c90286051c25c84b1154d0fae47888c887d30fac03283e8966b20bc5e18b1d0ef22cd25e1c81f103a18a45b14b818a8a2e0258ec3e116392f0627e84f90db908763d1821d0dfd2eee5dd8bbf8c461df440d4bbb967e2eea5dec1d10c4a1a825ddc81b103a189458e4bb99596134a5dbc71914852e462498b90976b13fc23a4bb389221bf42d087a30f42044c0484bb1947616a451b4baf813e028c4cf89a70b521a925d2cba10efa1dfc5d24bad8e0e00bc01889170e262eae4958ba98d6e1b825d3cba10ef6) (ReplayFast.packedGroup 6 0x18fc6478c9482732e744d985e5093e2ad45678b0b0c16269c39189ab132e120c4dd80a30142027c04e8081010618fc63587d90fa620d43d989930d721b742bc858d0ce603e40e0813897df0b443e14b9d9616265c55a849f0c16269c2f28be2961726ec55a8acf1356203c051809f00b201742f2899b0c62153458586a50b6a260c4cb8483173a26cc38587890dd61ab435785690ad62024234875917d92e7605180a10102020c3918b858fb21f5c3b087b2961720dc41989931366179465a4af991fe250c5f74acf95f21c7c58589b3159e269c55a85e517392c2e05180a10f362e12567cab5101e2be424f860f1376182c4cd854d0e3e1afc2f28b0b0d1e20dc400899310122f1c3a5898b159e1b7a585c0a3013e1a942da89830ffa15ac2b480d308c62c2c4c54c11872e1f925f1c63f18792be638f8af9156a016402e85e5182226ec3fd8cc9106620d44d38631132618fc5e3898b186a2f8a664c9af15f230444dd89b319871d34632c5e51011304655a849f0bca183c4d387fb104e26cc5cec63f18c92be635b871f15f22ad402c805d0bca2e7434789a70c6216cc4c18c11106a264c31f8c62973b2be45ce8c1180ba016c57c87810102020c3d786fd156a16144a18083092a115c36e4b9d9376179466b4af9987e2ad424f861513361c7c2a6860f134e020404187af0c7e2be437e4b0b8dc22b3e18e87e4956b127c407807f11fe250c4cf8c39136e2b3c55a85a118221f9419e8ccb161626ac380872119912c2e4a188ff00fe203c24f899f159e30e44db8c110fca2ad466589af0d562c2c17d8b9d08b212bc17e82f300b630fc55c89b30e9632fe3c287309823267c407849f156a1ae435d8c1098df070420b4c118b42020c02e8c1119a52ad64a18083156a117c35b8496956b11dc567849f133e203c04088ff1286020c3f28cbf0bc633441cb8ab5092226ac637874915561d8c3d84c6f959e265c4d78c6f0f1e1aac66189b2997f127c56786150102016c47f89430106017422e84d508ea337c3b48cbe99bf250c041845d092e017426a86f90e6e1b72655c83516d92ebe41a8b68959f267c61c89b7093e203c2f28acf0cd2182c2d48baf0b3620dc62d899313762f1c4c5836905e60cbc6558800959f267c61c89b7101e016402e86310b4a2b6c2cc8111159d336e3918800959f1694644805911fe250c0418cdb09222b3c66ecb0b0fc9336e24b8b8b08be15fc66080f0987330e43f44cd98e36261a66bc80919ab028c050874b0e3a1f6265fc7e50e821d0c26881f9197d334e47f8943003e2c2c5614c11803602fc608473f8e7e0e82668c07f00b23332667c7850dd52c2e47f89431615333617f815e9997168408882fb05fa2e74268801e9993020404187e5067a1ebc3824cc78d6e3302662c3570fe1330617987e4996f0bec3f24ca7808a261a645c8ff12862fbc3f24c71817e0e6a636c1c10cf12f8e631898297af028404f83f306da110a552c0a301421e0c3ea8c710ec62f5c4d5483d85a210723d6c2d1180904e609c8982893f127c3d6805900ba18b431789bb154a203c2f28cc10bca203c41e89ab136e028c04f86a517c6264c6368b67132d2f8e41c8cb6907b028c04f86a5137616642cd8491132e2f8c41e898a97c7166424880a3013e1a9447f8943178e32644c9898f10722ad44d98b73194226ba41ec9b7107a20e44c98c6d194d20f64db89b3107a322c47f894317c60444179801f043e082c1a0842306553306051809f0d4a20cc41b8cc11325330e38586ea998326cc65acb41131e2f1c650898b135e32a617a8b7298eb1c7c37f4aa58f5a26ec2f2880d0746203c051849f013e016402e87ad0c5a1a94552899318e720e441b89b3196a26da552c49f00b201743d6862f137617945a0898f05f62f1c4c58c73136e2a943f64c7386d22004655832a8f5b1eb419189b718ea32a44d98c73105e1c1c4c38993197b0d6c3f84cb18aaa2f22654c997064632cc4db4c758f5a127c4d1880f0146027c2f286a5134e31d465889b2994b18e461e4c758146028465243238f5a127c40780a3013e30fc4d98c75135e0c8c383871f132e26ac4c387851952269c29d8cbd0ffe26cc4cb853b130e1c1c3e082d1188532f6415899319730b443e04ca990521a92191c7ad187e26cc24f89a3101e016c02c88ff128601742f287fb102620a44d3862b195232e435b86ff0dbe1f940fa8323041d32e64a1808313562e2c2cc8cb9133d32a63fd8829134e30fc4a180830dba1adc35d8997092e1664654899e99771c2c5ba4cb988c6265c38584830a76128a63ac08100b623fc041805d0ed21ae43a1874109a6007422c826d15722bc617a87e48f5b127c040805b00b223fc4a1808300ba2bc43d68cb9136e32ec65e87b10e3e1b7436f87fb18ea20a4315847109a61f943a38cbf956a09b265ec08101061eba65dc08101061da43d747ad8102020c35c86b70f5932e65788cb7936632d64cb8cb38e2a1fa2658c63918c932be17c87e498eb020c02e801d03da134c3a34af195e21e6c4d58c75187f1dcc05180a1104e2c7e39187d895e31dcc24f89a30146028404f809d00b201742f28af10d6e1c7436e87d9104e20bc41689b71326269c31586390af219cc0e08c3f13052bc604080830f65127e407805900ba127c334868f163e267c5d785a30b56))) (q (ReplayFast.packedGroup 6 0xbc665496b80221ae44b58a8e9af314ec02284aa8df3197c2948663011606b43d886f90b3935de29487b11aeb022c3324d73805e00b4197466185ee1f9232fc661011a197a6b8c089010a19923e5c7c70f961d026b7c6c50fc935b60d681149ad71b0437e4acd959a29ca6b4c09d0095359e025813e9acb24dc4db806a951f1ae423884d10b021d044af85e10ed62a3a6b1ca570bd629625aec6c50d8e007a4a9c95316ba20226b0c03108e225fa5ddc57f031215ea4b5c80f0c2625aa5d9c11106852d7640583b113fe17ac4fe497f807e01041a3497b8086010438249778fca15f42bd82e5017a031c238831305fa23b24b9c6e312af07b44ab496f86de26fa4b5c5d30c2e257c035495392a620224b3c6b908e2258e268846092bf1d04148874892b707041ac841c92af0a341074953942a17ac509494f8d822eca4a5c8311775007e499801e928f247c4a749439236252a4a0c913128d23fe49d894291ef249c4a048f3926e23da478c92f11e523be48b88f091db242c47748e7920623b2471c92b11cd238648388e291bf243c47048d99246237a467c40116b922de47f88d8807b23f4467402b805600f2019c8f90065024601088b6809700ac0254023812a008a024c0950091008e01a8022809300d40244017802e024200ac0150121004e0098090803f25dc00f494f92c6007a4a5c95f003d251e4ab801e928725fc00f494192d6007a47bc97b003d23ce4b9801e91e3256c00f48ef929e007a476c947003d239e4b7801e91c7252c00f48e192a6007a46fc967003d23664a1801e919f250400f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d22de47b801e8113022400f403f807e007a02bc8b700ad002e45b800a916722dc4594859916e216203ec8df00f9214646f885090f7237c43d486191da2182429c8ed10a5213e476884e919723b4467486f91de21ba426c8ef109922be47788ae912723bc449488191de220243bc8ef10ed22ae47988e6915323cc46c48a791e6232a44ec8f3113921d647988748d6b23c435a486d91e221b244dc8f1113521f6478887c8d6b238435a486f91c61ad2178c8a905e121b645382f090cb22ac178407d90de01f2430c86d00f9015e432805690bf217c02b485390c2015a005c85300152146428800a909f213c005484d909a002a384c7090e1e2902625c6c118952ece00b8bb29a871fb453b4cf1808633c25d3c82f174d33fe35c8d428deb1aac37a4cd385fa33fa5dec36b19a52d5e17a8b56843b1b0c10e4ad990622ef216ac09905a9070e04b81c2838f025c0e341c5812e071206cc02501b1036e01280da85a702641694207804e081a102c0270409040e01b8102820300dc08042178072085a10cc0390431122601d8488891700ec245446b805211aa29ec02915b111b6014846c808f026c29e40238046011a29fc09b0a7d0126011804881af009406b4d5f905634726aec37310a92ba64158ae8991316b46444b8b80862e2a5dac0311769125602184948933010c24c44978086125a025c03d0095152e051854a8a8f028c2a3454981461522078c02d01e103ce01680f281eb00b407a42df81420b7a16ec0a105b90b8605082e085c7028417141d5813e07520ebc09f03ad2b460218ad0822b00fc08a4475806211d207bc02d01ed076604f81d884470104111420f805e083a685c09f1a15346e0168d1a973b13cc5ce4d5b83820d3c20b4d59831618c46abc06907e1355626785da9aa7133c3a34d51987a28d26a7c6a30d3a074c2dd4d4d8fa214743ec4d4b842211dc3804d498e721b7a6a3c73b0bc135163228a489a5b05e421f48698fda294a42ecd310f2601f443488f310ba34b43aa875300ad350e3b5874109e61b726a0c1a9073534fe3b2876700d534f63b8881c9a77098c1cc486790ce01f269cc29104dd34de27f86e29a6b120c6404d33895612b4223846c9a631804697c3c3101934b6405880907860f042ff80569a57033c1e183129a5305d4189486380ae237c4314d278c8a15542c34d258e9a202a691c5eb1491348623b85989093212400548bd91de22f268fc0c7062522ee46a88f3117534761e6881c9a3702ec0bd80f49a3307d40f983989a2f1f8c35c86bd04de0e6268ac5eb1011344e2f286729a2313dc3c04d0f84d60e62686c74d149d31c61818c709a1706740bc81d69a1306cc33b4d07890628d2682c3a31015340e6708a4e9a0315545244b898eee2e22460c8f1118133fe10f834899fb185440f8cfb8bba176c14e817d159601aa67cc1ab035e2b6a67bc70f0fd130763618c1c99eb1f743754cf393ce29d450a8b0f85a22c3a678c4950a32149c3e94cef8c52189c0354ced8c4618940354ceb8c7a19dc674c50b0b0d339e219842306813396033806907cd338e0d7840e99c314ec3c2870b19bf1d343dd4cd7865e0cac0c380f299a71024084834299a328641d58a2c95a72b4c665c0310dc12dbe0208b6e999300b4018857e996b1c8c3724c9590361f640c5829507cd323e2d2857c991b25ec0484c6b83561682433c8f110cd2e7622c84d4961700b40188580959f0b9c1884139893e04e430a899b156a183c4d38acf135618fc627899682732e744d9849f1616182c4d389bb156a179409c85b3130631ac3fc87f30c7e32746464c6b9376) (q (ReplayFast.packedGroup 6 0x1da43a0881b103a2b2c7154e3391920e02374cd8f0dd2291c4f1891d133a258452b89fb14b2153c17385e71c6238b452e8af514b61f842b585690d621acc46485c90b9619cc06a80d3019a118c427884509621ca40a28ba91122216c0fe81c3075a0b2c1444e318e46297c714cc3d146d1ba66c786e91c5138be23181fd175138b635c87691036207436e84ff1c57062c3154e298ff61ff41b785b88dd31ba44fc8e219c42389e2a685868dd31c7c3748a491472313c53346e98e3e15543748a711c4b2f2451d46e98aaa0b9c3f386e90b0e162408f8e249837034c60d4e258aaa00ec2418a350bce23043f046e98e3e1c8c5268db314fa179c61e400b9b1e1ba40058a6f14f2282453185551c47387c58387fb146616cc1fb83a51ab6275a70fc71f150209fe5e48a448017363c00589d913fe27f44fd85551c3e27d41fb85870b1238844c4894d12121fec3fe85b3069626fc4fb81c101fa11fc339841b082e17b42f4827f058a2aca710c71f1402120c4fb4e1f960e1c7c5008e19979227da005c37b05ce002c4f38a6514b2155470c8a29074a0d343f08acf0d5233cc0fe8e1d8ee6386e39186de9c33269c4938dad14e62bd46e48a709c2f0b441a684149b671c7c51e480386ee200a005cd8f1b66278c52b800b144a0fdc1a683a51ab610544e482d10b66297c6ffc7230ff5002e4cf891f05ce157c6d68a5d1c2a15742ad8dff160e1e3c4b0891d0e0e1c8c5ea8a5f146e084c29d800b0ce21f0445f85e9045a34ca70acaf51bff372452d4db385ce157c6d989e51bfe289c709c3f7069a38461d283130706356c20b81650152063c0a580d910ee22226ffc9a3124636b45348e110fb637fc4f2878f1c261bac3898a389c27120c51c4e1195ea37fe6e48a669b670b9c2aa8db3120a25246ff89dd07ee0e943f085870b120e041c18d5b08a2079c0a281471c13213c702c883020137fe48389871b5a27ac6ebcaf513d2372638f8b069b671554173855f1b660fdc1a683a50fc22b3c18985870b120e0c6ad80270402029c01d8451028637226d9cdd70d52381435586b10d66382438f87fb0ffa36cc3b98dff0dba11c42b988230532083c707c1eb183a1bfc705c527092936ce39385550b0e1c7c54785550fce157c01d84771c021c0415d87af0a0e148c6fa85891b5e047c7058db31c1b0db45174e0b814a087c0204e099bae1aac354892b135628ac7048a7d0ee61c8c36e84730ff62c742b988229c131aac2aa855f0f0e161c2c48a3d0d5624a44b689a90d661ac42aa87190a7611fc3dd8db30e52051c2e84e058aaa382c70287730e461b747048b6d0ae6206a704ce0317923822705c5550fce161c2c48daf007611dc08f8e090e3214ec23f8483187a19dc70185ed0bd2064470087830f820b1c1668ab29c132884703ca3f122e265c6d64e05950628bc4d989331b59380e49589ab145636b453d4e018d6e1c7c37e4dff8ee630fc3918cb50dbe00c435b8b3514551ba66f386e91bfb27646fdcdef140d37ce38b87e89bdf27dc6efc71b0fd136ce0058845118e21cc2458c3d0bda17a46d9820310b51ba63748a611b9a278a374cd8f1bbe1aa43ed8def13de161c5c987e908ee277438386e913d2307437e8df31bf327b46fbc71513bd37be6c78ddf1b9e376c6e682e70abe24d44bc8def07ee0d341d28d5b06260e0c1c08acf082a050c0a381df04060b1406c88731be3226c42286b104b537be3ed86a91462374c35586b10d6629fc5188dd30b0e162423b8def1be211dc53f8c1d08ee29fc38086fd0576374c49b89b71b5a26d44bc89351be62a243d785070a4637d447980a510922114461848b0e3214ec61e87bb0bda17a43a8885a9be31c1c38e8a89148614ec33b87c103220b1c6f84df588e211826f9c7730f421b7c36e820f08e60b6c2a387d89be326d44bc89350e0e1c745448a43187a14ec23f85ed0bd21eec54d8751156137be3c187870dfa1c745444ded8d6e1b726f5c53b1bd30b1c3e04de7941237965468de39b9a27c26f0ca6113c637344fd4ddf9bae37764f28ddb9b9a29b26ecc3ff07fa2aca6ebc2e70aaa1f826eacdcd1461374e49b89b71b5a2a126e8c9e71b9f29dc6e6c3550fd9372e52f836d1b8a296a6e4c0d91b8f213c43c4dc58e421ff26e1c7ff06da0dbc4e14dc18b6636fe1b787fe9b7b051c5534dbb86960c4a6dcc87f020136de2d98da29b6b21dc42f4db385ce17b42f4885b075a0c5c56780a706a603626d8c53b095536be04d80970ced36b66cf86290c4e1dc458e881c9b57268c00b8013002a23626d4c587118323043384da788d6002c45f48c188a2142c2b58569019a126c27288c08acf159c18b4da585ce1f826d1c3770ffd36861b787fc9b3f206c40f83e10ee1230623588b911822114357848a9b3b126c3384d9b85fa088a576c1910286051c0e18aed0201366642988909197070c25e88cb1121365e5258a490c6a291a6cac8871535364e3f68d919b220d6c1a889d89b2327741aa89f49b1f363c532864514b1363e31c863f14ad363653b85eb14d9362e49a8a7712f226d454489d50ce619c40de81b71b1314e42998ab29b0f03bc1ed832c9b0b2e2403584730dc5360e1358d3f0e85360669f87409aff023c290874912be09b26bec5250a4211826bdc043007e16725eac6ab17a9332e0d4815e951f) (ReplayFast.packedGroup 6 0x1aa40a18147028a12bc1618a851c561da440e881b0e8e062c14782b70c5609b427f81ed0dc50b0e22988c90d6612c425b87291092211442d8a9b075a080c16182889aa30b9c6a886390c86190452489651342248c4d18e2d0e0e1c7c3918da914ce29ac51c8a690f1214ec3dd87c10ed20a0416882c7103a289c4338b1d11ca136c3ae4e2d9342259449082e70ff61ff42d6834b139628e4069831506262e7c1008203075e19b45e585711cea11a442d4da99342259449087070e3e299c51c86ab162e2f543f0847d0aa6395a6a8cd51149236a45348e2d0ed21c8c40d8a6b147239e62f28c3c9b5326844b2892105ce36a42d689cb14720d4c0698315062607f41008203075e39b442d8e7515ea15b453384631cef1c7c5d44e758aa2154c4224e6d8bf238d26d4c2e70ff61ffc383871f0e460dbc5338a6b1472272c57a853b187a01142b084ac9b4716b46d14d519b5239b46a8854f0bce2f2c6e185ad0ce227444e2853b1c5a39be39189d29aa3266c48d8a23149e38b46cf87231aa139b617383f7074a0d346ad8383159e0c4c20b8381082a2c040a181470402080c04b82d1058a096c451889f10f6218c06c85e90a9e17243f08453109a25c44ba87231c5936a67368e6f0b5a36a41a583530ffa271c4e287230bce39ce61e89d29b530b9c72f8b011b52153c2f387e10b962f2c33986b30286051c0a2894510e321c40e14da985ce2c045118a351b522bd47394da992ba36bc6d48e739b922932737c2e70ff61ffc737854f0bce2bd45e58e7106ee1c7c4e74e718e3e28aa737c36d144539b617383f7074a0d346ad8381082a2b3c5808099046a0b441128bd51cda16b44e389450a9e179c4644e6d8ff61c7c3918a7c9aa317946a88a509cd727844f2854f0bce18e473589ef0ad21fa433884a113bd39ae4f289e10bce153c73589dd1cde1ffc1bb8e6c9cdf16b4736c56b01a626f2735c3f7074a356c4de8e698b5a36fa733ce5f0fc215762ae884c9c9339243f54e6584b6228443c4e638b4a1fea6f3c9a912da2aca5dcc0c70afd0c8e1918bb91bcd391e36f8e47145139862d38ddb821a166a5dccbb9064618e44f28ddb13f9397e3588e5d8ab61f8272dc1c30cf1396617386ab0fc215742ad8e570dda1e44435884d04ae08040f44e57842a084c54e4e538b4e15ea723c1fd17a52ee61918bb91bcf279c53b89ff06aa1fac38d8a3a97730c8c0058bb91bcd37be54683550fd61c6c5224bb9977237f26e9cdef13b12ee65dc8e5313de29b46e98a3107ee0e94723834d082a08d45674dd3936a25e449a82e71ba62bd45218da98ab61574355878f05ce1c4c5ea86eb042a084c240884d1b52211443583ff07060ebc1d6885b1cab17a471a4e538fd23946388870f13bd392e1a887ea9c8f0e941fb8937136e27bc706834d150a1054567822517a938d629a867097732ee471a83f71c8e1adc5c983a513de392c1a68773159e07f436f4e47874a29fc4f48e4706a22f4c724c235082938d65dc8e510d6e2a3c72489b713de290c5188dd31ca62a243c387190a761eec338874b0bca38d436e4e538d6e2a3c3b98b910dba2f0423987d9163a0b6c67788229c9335a43f487ed15e60d2c1aa89df137a1c542d3810d13da166c09e8b911c91394653f8dcd13d1393e37086dd1c9b0a6c1074bc19782151a5dcc70717720fdc1d28e470e3a1fa4725c9ef1c2e2a22724c1a30cc5391e53f89e91c7f0d543f54bb98e0e2ee43f48dd314611ba6374857c97732ee466487071c7e1c743f489b7148628c4544853b0f0e19c43dd85e50e9639162bd8e35904611cc58e4e03821a0d0a5dcc7070b4e2ee41fb83a50fd2356c4ea4bb98e0e2ee471f871d1c6a380c3f489ee9c07157c3f48daf126a27545218a89008a14ec3c386711c061eec2f685e9117e1d4402b4e43875a390610183109c7f1c1c71ec7e914fd0776123824503ba0862701c6710bd234ca5dcc7071c061adc5dc87e915092ee63b48bb91036127c6778573005e1b8a191c00b0b4a1fec3ff8723064629e450489f115160db41b78a3313ae0e94640c2d112b50c8e2d287fb0e3e1c8c3838cc9064618cc2cc84771c7a18e44d38a7514e238343c48c8114e538f64d18a6b14ce1e247068c8114d138363b48bb919de206a191c5a50ff61c7c39187070ffe0c8c4ec89ff140a28044fb87890a761f041688dc786da27d26d4c55d0ab6051454e432385ce16943fd87230ffe33246d485e5064633bc13b8bb91c1a19c46e38a6b0a7628e2706c34b06f60db451483a519e5371e1a582e716021c8c383855f1b5e19c43398de109ba15742ad8e3917aa00e470683a5038206fc1898acf01b207746e34e0d9c7614ec7064e3b86da288271cca830a7628fa5dcc77f0d72207414c828f0dc61d0c3a384710a462ee226ec7e10b92172c57a86ad09ba14240a184bd07d6216a6f0c71f0e4636cc29d8a7c9b5316943ff834b0ff6323c374c57b018e1b5418983a31045002e6c7800b0dd229545378a79141225f449c8a630bce2bb617388c18a9a36a43f046e98dd237843748d8f118227e44ec89ff140e27f42a685e70b121fb42e5867306be0d6c57648c19b1e1ba46ee88c11ba138de1aa8d4291830b9c2aa87e10b0e00ec71b87ed06aa278448288c09c6f00ec5298935118138d63f48a6c9183179c4604e2b8d72)))) (q (q (ReplayFast.packedGroup 6 0x23f45d28139103e0e8c6fd48fd8e9623e447e877312662eb475c4ebd903a206c1d183df02720c4c55b80d3123e368c4814e319d4e080c100802705ce170471883fd07ee244c4c9899112aa21ac54d8cfb1d6e20741d18313019a3a64755884c9c633a9c2e08e311d7a244c4c98eb719f53af61d28417082a025c1688c450ee625d2718cea70406080417385c106f6207440d83a30272186c189838307020f9c06680d302960184445888711423b0c0fe8417082a025c16882c5044a08d454d825b17aa25b44ba86b70e3e2b52039c30b05ce2c047168ebd00e60ffc7578e31159e0c541d180d3103e20742f281391d6e230475dcba5123e3afc4814e3187fe01dc039806d1c5a3a9c1738b0103fa08047638e311d76207c1d1831307060e04066818f0ce637c62fc856310b637c43f04ebb8bca04e475d4e3187fe3abc173881b027238c2763c2011d5e01cc0368e2d1d4e0b9c58089931d8e3adc3b48773103e28b451783a31d560c4c1c180cd031e213442f85f90a7219d2763ceaf1d8b0b9c7624ebd8b820c2c7598ea705ce3af47638bd71d962b3c1d1881f1d922072765cb0103fa08047188daf1d92207c1d183131d762e9406685f90ac623e442d87e10ed22114358892e9d93179475d4e319602207440d83a307be17941898ab701a600c447c89031b861b9446085ad1c613b1e1fe85c11d663a9c17389931d8e2b3c1d1881f1d6e2072763c95513222c04762874b0ee628bc6c487bb046a1efa762c9551602207440d83a30bca0c4c46080d31d872894760c9c31d7f16b46e14ebd8b820c2c7598ea705ce2c0475e83a3159e0c4c1c18201019a034c0a588891116221444681c31d7e3b0449f8139109a206c7558769135d3b065d2820103fa3a9c1738b01006223e447e884d10a615442fc87e11d761aa43714ebf9322214c2fc86729d7b17041858eb3103e20742f281391d6e3aee5d28773126630f448b4eb98f7a1eec1638d889d6f244c75ac77f156d3ace75382e716020fdc1d28d5b082a2b3c189838307020b4416282cb040203340a588891116228412d8eab109a25144ba836f1d631c8c3fe4eab8aa23aa635887e08617261c483830b0c7e278c755834b0ffe16b44de834f1d513aae48389870b820c2c321863319f62adc13b8eaa9d5b0e941fb85c1159e3abc7568ea08617261c483830b07fe3ac4754834b05ce0e941a78383137a064c3ff85ad185e278a758c30b07fe241c4c38ea91d5f0e940dc84168617241c4c387e705ce1704185805304ee0eb455b881b1d5a2b3c18b80cd01a63abc128876913d53abe1c3838102960fdc44488af06c53ab61d68907130e0b9c13c8381174a0fdc4ee4eab9d523a8675382e707ee0e941c18381159e0c4c0548ea08617241c4c3830b0bfa36544ee8ba713da3a8e61e89de9b7315343f04d95837e19ca185c907130e17041858ea9120a261417383f7074a0e0c18b80a90296222c4298e6d13bd0c2e751834b120a2614173830d061636544ee83f7069e0e0c4de87ff0b5a278c2a68c210b12390c0578db89d47241c4c38ea71d462b3c1d28ea9974a2772753c2e7075e3a9606a83129d470b9c2e08d9513ba0fdc1d2831307060e040668ea183be052c4448e9f912608126cac907130e2e92622c2e707ee0e941c1838106261054054814b05463652191c00b064631146f24e9d802e004c0204e9b8e66138c39a4e4d8dc21b740f58e4c9d33221c44e825b070e02a40a54dbb8d6e1d846dd4e978d721db43714e95808a12b2747c6b71b771c7436f4c459b763112746c1c30ce936ee30a8b0b1b763a3c1aa834d1d193a4e3b48b9c9d231fb45184e8f8c2a2c2c2e08e110fda3a365188e8b936e2e926ddc615103e206c585837b130e27bc67d87ed1b222d361f08b1d159614042f08dbb0b010c8e00585c1064629544f88e8b169a18fc53185a50ffe38441b68a32969b29544f88b4d1d170d347454e2395161e245404b4d94aa3a345318e111466388c3ed8b070e0e1c8c38f8a8b148a2d345404e1185ce0fdc7084e8d8b4a398c3ff87070e461c7c5458a45150214ec3c487c106da0b445194e8b86a6275c2d98dc29d13015c46e860886470c8c622cc4513c1384e1fb83a505ce0c4c1c184151ab6105c0548165058a036443b886a99f7207c67d881a988b246c4cd82e70b822e947098a2286470b9c30a881f19fa0c8c6224cfd8c2a207c40d829d161633f43b4877d00d605f40c385e10b0239fe2908b9c988b185440f881b053a0e8c1bd8059188a0f9c6fdc5dd17ae05041c14dbb8176332a191c3a30b4a323c3ff80c71b75002e191800b13b239fc6fd4e858532083a73fc9f913fe27f42f386390ce635443fe836d12de07044fa4d518e4627dc61e8a04801735446e883231aa2292c532854f13ce002c7428e7e9d0f09541c44e8586960d4c3ff85ad139939fe53c82e71cd22734069856b0bca39fa741c71f0e463a06538878914e939fe1898e7d8746207a73dc4630ad939ae2f38e2b8a9e2f2a6a8c323001639ac7158d509c8717f42fc8ab09c5b0b9c7214e2b9b9a39aa6a8cd5114aa29bc54685e70a9e2f2c4eb85ad0ff61ffc6e1872306960fdc1d2841505a22a2a5f8c20104062fc26d4c59d0b36124424686630116088a6a8c2e706f63544529893512f226d4536854f0bce18e43f085cb0b92) (q (ReplayFast.packedGroup 6 0x3ba41fb823b132226641b687ff0b4a267431f8dae84770fdc1f985c11dee08a401b803500722554094836d0366110c3fe82c10e0e0912114c3b105ce0c4c0648d2b018e38b45678b0107ee0ff41ff8c99101617fc6e88ee3070e2c0469585ff10b6219c320889b10a6220c2f282011dea096c3f0885d0e9a1cb42ab844f02061454337852f025208a411d86ef146a323c6e54ef78b823bda77cc5a50b66272277bc3b1159e080417383131c5a2c041fe83ff193234c440585ff1ba2216c429889b10f2036405687e1070e3bd6395825a9de713242a34dcb9b962892778c4f10a8d3bbe4aa895d1b6e2512776c9c71dae291a774cc991a6217942ff8ee89dd715f45294ee99dca0b9c5808e2d10a621e41d88313018e2ac41fe83ff0fda294c4bc8a9b0c8215f42c08463148614bc77380c9008a3b8c23c84a49dcf294c06c89d5015a029c2d3858914c13b963f689b49dc72b3c7168ee184022a9a76fc559015e162276dc4710af537461738e2d0626214c054888b029532560e18cea84970b9c00583b1192a008449289a513ce374412580771db60b9c1d88edf062632641c180d30ac6064c4e685891cd2296276fc2e707623b760cb8382849737444f389a7134a24942e082e707623b741508edf069a0d4c51489cd1b4629642a687e10d52326440583830702180c302874b0e560924125885314e62aac445874302961d1c052852311ee0bf45de80149dbf26944928ed89dbb37444f389a5124a170417383b11db23b6e1a68353145227346d18a590a9a1f8464c880b0702180c302872b03ce09ec43188a304b53b6617383b11d4e38b464c83830c063b4c442885a9daf16b46ed4ed385ce3a9c1898ed1819a052a64ac00b07fe0ff41fb8c950042279c7698353139a3b445144ed588fe373a769ca2905ce0ec47698bc513993b4e4f38ed1934a24944b48e69160e28ec52c87071d061c8c38f854d14ea29c42418c990c0618146e7886710b63ace3ac8e49859a1ef26e7c64d0b0d325664a802113cd32566e780218bf63262005c00b0042262c5048c9519fa27e25a6c6151036207c5a68cfa992b28244ec8e49140e3acc64a4ecf940a1e245004ecd94061e1c5024e2181a204aa64ac98b12160dec5d289f5192a27fc1ac89bf1b4239a44fd863f1c4132564c5890b174a3ad467283a313ea105416082d1140a1dcc3918c951d9735342a34eb5903e3ad440e4eb39316242c1fb8ba513e93926504898b12162e946c94e1d8c7e30ba010c00b004229e44d38e1d19fa292a70ec9e705ce0dec7598a29074a0d347248313159e034c0fe89cd1cd229642a687e10d5238746794ec98d6e1ae475dca710f1e29ca724c9e71d6628a41a683a507ee29dc7248bd29d67269c4938ba4864729d43c38a728043002c191802113e23acc4eb8ebb14663b1e1fb80729d772bcc54680d306a60b9c75d83129d8b390c5e585510aa6212275dc0d307463aea761c4630dc13b0635c86de9d770db458387070e461c7c5228a8b150214ec3c48b9f1d761f02582c35301a62c1275dc1b30582111275bc1f304d93ace4f88eb306aa2a341a68eb714653ace4f885c10fda2a3475d8a3307ee3abc7594ebb8fda2a3475bc3771b46298c31f854d1c3e1ff2010c3230042002a039c3a51ab5008601080731d6e261c48389ef174a364275bc07300420d541a68e3114613ab6748821f0b42196c74e4c3385ce2ac442483ad18653a4610f84931d3901ce01080730fda38c2745c44d0fc138c649b8e8a80e700842e08aa500e537ee2a980cd0ad5119e2a884670ad130ce05783828acb1fb44bc89b514c204342d08477148615943f085690d522eb623186e28acb009c5f885650a6a129411d84a2954b3a4447cce2d1d4e0b9c58083f7074a3abc20a838307022b3c18982c5046a077c06687e9029625e4185c889111621344508eab04b501ce75689dc80430c2c039834b069a0d4c5d682e70616008447c8139154a206a47cc2e706160084552881d10360f7c55b8ec3160d00861a9834d004218fc75d830d930632244cf4021869a0d4c010874b069623e440f83a3061a0c5c0638dfb013a027c4c18137191230ca6fdcb071b8637ec2a68587174a245c38f848312550c361a9834d004e08e4100820304620c343de8e31187e26ca718cdc31bf636bc610854d0b0e17f42fc8e430fc216242b6803b08a2216c02b888f108a22fc07f846b0386126c33b48f9869a0d4c2f281391b8637ec2a68b4b1c61008640e881b07be179409c8ab7001a0084007801111f2240c6d189470c7e23025d6cec10ffa2894510863f0a9a161c2418e7080e70c2c0398bad1d8a3ada761c71f0e463b0a762caa51d893ade75b80729d7f1afc3a14eb786f63afc1858bad1d8a2b3c1d183a51d6e207a762c81d07462b3a761c9330f1224aa75fc05900b604e41f3881e9d7b39c43918789145d2eb601382e71d7a2eb41ff86431d8d3af65528ebd0c7e3afa552cec3174a2a943b489b30f0e26ba761c7690ee624bc3c389329d7f206c75e85e50a9a38c62c3803b11812eb62e08bad0c66190431f8e30975b3acc76287690ee623f65168787145d01ce18580730c862eb41738b011d4e38b456783a3074a207c40e81391d6e23f45d24dfb974a247c2d68902975b0c2c101802700e618fc32086430c660b9c7538e311d7a) (ReplayFast.packedGroup 6 0x18e42a78953101a172c2e4828709c60ed41bf80570fc223442298729097a142433848cb93fe27646e98a07119637aa637c3ab18dd37ae2fd8b411aa227d26a1c98b0026005c00a88ec919727fc31f89fb0c82190c2fd8b4113ea20243a5880d076a0ecc4c4894d1212350c5588a9b11962c1c4fb87070e4637ac50248cb8f061e643ca878d1402280c50286bf0e42232a6a8cd51160d350e3ab8eff1409232e3a087cf17223bca114c4530ce619c40e18509111a232c3598844824304840058d4304520d4c1aa812100163ca45328a77139a37047978a4a9e5308a41a9812100163ca47988f271b82272a798c22906aa002c0908f2c9b5304341a3834305fa0bfc6d4897e919715a4339867109ca232a691c5fb1a453cb66c68c988453048400582291a87279c79389e48453048400582291e5a350c7988a4b05ce0ec45678e2d062607f410080c71e6729944d2892512d20b9c1d8837b12a632643a584ef0bca17dc42f8c8f14b215543f086a907061b7c0a3871f109a1ab45384f319e5e2992796ca6507ee28a4796836d1e5e292c58387ff0b4a363c52c8a3b0aaa1c7c5e48a709e5f17c464c4f2d87622b3c10082e7062638b453b8a65134a24944b4837b12a6326427785f710c6228c474824b1dc6397c64b875a8453048400582291e4e1fb45368f271e52157c77244a590be22f425242299e523cb4793855f12ca26846e0822913953cb679387ed14d93cae38386de9e5300845248f278bd6326278ac193015e052a252cf15153611fc2528587089611b2252c52f08fe129278ac1990c7a2a6a788c1951ba1092e05480ad070e1f841548ef48243092c2e0800b0242279c5258f111e4a0d541a6835314ee3c545144f25934a2494791c2e70762326440584ef1c5a3c8611d8f1f82d60e0a788ca4b07ee28a4788835506a629dc78acdb713993c461fb8a291496269449287ed14ee36dc4e68f0b85ce0ec464c880b09de38b4695823b8c0e214c46d412184961704173800b0762048411d89e1130a2414788834b1e2a3264698880b07060e042ff827b10be214c43b889311163c6c4f78f1f137a0d3c4ee8b070ffe16944f189df1dbe052c0c9818f0b1a19dc241853b1e153c7e2d987fe9e370d5c78d4f1d802a238278dc27b1e32036418b81df04093c6600280a9040a0c5a78ac34b0c7e278c7738b2d13dd3b9e1ab8ee713793c46482898505ce0ec46988acf19320e0413c81df0bfe3c3e74f885e9ddf01dc12d423b85ce0ec411d8f0f06960d541a683531e220e0c1c085c105ce0ec464c8d31101617942ff827b089e3bbc3ff8f098b663be46d789011e11113e2e0893512f226d451889d510be214c43b888b1e2a113c5304f17862e02a406c4f15936e24dc730885d191b197432d840719193c4e00a88f29e2318fc3778ef90ffd1bbe37789d49e1f08ec2e08d311dca1562780c71f1cc53b9669882e70762326440585ff1c5a347c5808acf06260e0c1c08201015236bc558885f10c63b9268fcc990bca0b9c1d8863f16023c044ce8d1f191d3c3607c81289e0334c46da4ee59ba2235443b88a31e0115662e082e70762326440585ff1c5a3b942ac8b01159e0c4c1c183811562216c42982010152374446a889b10f23c0603b80790326063c06c825b0e9a19dc09480450a7d156664c86330c7e19b46da8b5f123a3984480423b8b820b9c1d889191332257411d8559069a0d4c51189c71b46291c31f8c991a62202c1c185ff1e023c2642d885310be221443c844f9dbe03640a58317032608042c68589089e21322acc9991232170417383b10ab234c464c83830bfe37440c9818f0252011451a4db58c860b9c1d88c990bfe37441c145599332246417383b11e1218fc7168313193234c42ac85ff1b6a0362784c9c70b82291c6d18e11144508ee6e68a528243092c00583ff07fa0fdc11d89e113ba3c244f7836d160e1ffc6db85a5137a278c4ef8f0f1a6225244c281211e1a2a6a71ac5ff1c69048631f870708fe14bc25581210b193c3e4a4898505ce0ec47878a9b1a563c3648289850762326440585ff1e1a2ac2787c63f0e0e11fc29783130956046c2c64f0d8eb21c8c4f64f0b93da1c844f44f098fda0d2c1ab83f71e0b0ff41ff83f313c226f47738949120e24144c282e707623264698880b0bca17fc42e89e319d621d455882851e0921762d3885c9e0727a467b89de816316342c380b102013b9e319863f1cc2278a737c2fd05fe25fa11dc24b001608ec7738f0306a60d2c7374f07818e0c5a737c3f71dde370c3fe85b31df239bc4e24f05862e156406c4e6f8c7e24044c083f707fa0ffc1d88c991a62202c2ff8e6f15623bda737c7591cdd3c0e11d835307ee288c4e38da31e06291a2acc0a70ab21622781c63f07ee288c4cc89191dde0ff41ff83b1193234c440585ff1e022ac4675c87f111e2a6c0e1867719d6142c2ac81010b193c063ac8a511dff1c8c5834efd8f1e29fa773c00b049608ec5ccc35506a6294c4ea86ef07ee0ff41ff82e70762326469885e50bfe0d4c1aa89b512f224d45cc8a431dee21d45588ee71df7080c18b4ef7911e2a6c0e18dcb8a5e19da5ccc35514a626d44bc89351dd6031c2bd8a43062e118c11c8203046e2ac4256852f15352176086834317320d1c17e82ff0af6115c02046ef8c6618fc7308a608477))) (q (q (ReplayFast.packedGroup 6 0x24dc49a8d69148630f429d85e51c8619dc44781c3031a06441b58c2f14c2114c72d810d080e346c75685dd068a196c17f82fd18af005c4794c33911e230c62b848a976f26d44bc893501a60c540fe86b710e2118c37086e30e0e1d2c3b48a4317d22a12438c5710ada17e45f844dd9bc637343f487ed1bf2364216ac2ff0fc908ae005855f045618cc31c82d513de2a345368e890c2a28c437785dd105e045c7a38a890b02118c521853b1ed10b566f18af3045618fc31c863305ce0dec6e68ee7137a27947a289e284570b9c005822b05aa27bc5468a6d176e30cc53f8871069a28c44178a8909ba1c343c482cd0f8214ec5214871936a25e4546855f05ce38b426e882f14620fdc1d28eaf1c260e0c1c08415159e0c4c03d8143028e080411a822501b22f5473244dd93aa26d44bc8935151a210c54484110e1a1e244388af50fc2362c26e8a850d5e1ab42f285e910b6218c79c884511d21d741d181471d720ffc1c148718fb615543758a6108ee316226ec7e11b16172c26e86af0d5a051c0a288710ce930ce4f7800b186620bc51883a5069a2b3c0fe8de58e3a1adc3b986de98672edc4ea89370016210c5448c3314c235a46ccc5a706d604347ae842d027930ce2088c3314d9362e2f68f6c992b2ac442d8a9b108a1e2c259851498670b9c2aa87e1136a25e449a85890b0e1144521853b1caa3ddc23f86770322070c446888f10fa219c08083fd000a30ca62bc07919292f4e33986710322070c29c8d98976f002c7638a31105e2a244f783531c5a232c53689b5126a2edc521896b8abe011429d8e5510be22f469942d59bc608ac579855f001637344f28df705a921ee292866285ab0b9c4f6882f13ba36441fb83a517a60e0c1c08415062609f40a1814705460b5406c887b114908ae6f2800b1ee6157c2e089ef1d1228c44178a8912d627541bd8f5714c2362c53f870d0f12315c521853b09061f0411586f298af1c344da8979126a17042af8a430a76120c7168c571e5219dc0c8858c9d130d347084d8b936a24d44f785c10abe210c5448f751b16290c29d8c3d0f821eec16684ef1d123dde29d8c3d02e219da794ceb91e523d0e2778e889b170dac7ab89b70c2a2c2c3c187871b162a1420486bf1e8619943f282fd1afd315e17383af1a52315c1894d8b936e185458587830f0e3d8c542496b80163dcc4f785c10abe0d4c7088a31105e2a244f78615161617044b58a7f0e1a1e246c5496b951227bc30a8b0b0b820dec7ba896b1b172a241a98e2d1196045c4da8979136e24d42af82e71b163dda4b5ca89136e1854585878712d63d0c5424f779eee3ae43a5882107462c741c184db1ba1362e5448117136a24d403b81b71b1619dc29c8e8892d72a2430a8b0b0f061e1c4b58a849eef2a244da8979136e24d42af83ff07fa362c74484db09de2c7475c88210f0e1da45424f75976e27ba7b9cdcd1ee53d5e30a85a70afa0384075857b1616398432d810d0b3a115c7ab80429ee72e4c3f489dd1bf320bc6fc45378a6e1d3c3dd4f438c2a176c7b384c90e6e3d0a7b8c2fd0d8e1f927b7c2fd15852fde1d18bf69edb050c2e54f6b85ce0c5c06c8007028e12f42e84f638d7e18542298f670fca0bfc17e8f6312f53da638c8e949ecf1afc30a87e50bb60bfc17e84d112f525ae35f87e505fe0bf44b5897a9ecb01142544df79bee1fa27b1cd7f09a23d863328f5f83521782746cd891d193d762d38da89eb7070c7acc86111213d5e66582fd0bc21f943638b9c9eab19dc27386729ea73a5427586709ea30bfc17e84d112813d3e11087049e9b03e40934f4b88a2161a7a4c21b06813d1e0bd80bb01e114d655881c30a6a19da7a2c5a71e793d0e58e88209e8320843a58eb89e7f00ec01a8db112b13cf630a8b0b0af615f42ee85db018e05ec05d815f08b213cc189808d00fe0e8c26a8771104134a61738d289e77398452f4ddd8c72377279cc769104134a61d78d289e6b070c6c48676913b2a6c44e825a9e6311dc2554dc78c7e18cc2f28dcd05ce24dc4db89d514c204342ed85dd0b42050468d845d0a3e35a424b8dc71cb628c4779c3a50705396e086836b026e10b42294dc7936e24dc1f983f708a60dac5184d518ed21b8a465c2e7075e2f622b2c5bf0b35114e0868343068e334c17f822112fe3ab42488b228243048411bc09b012e19e2091cddb13a9048631f863305ce373454689d514c204342d08477148604841d780d51d4e0c5c1a68239046e28c4255882f0a762a22090cdcd13aa2a3431f863305ce048420883a5069a210c567831303fa1dcc2b241218c82190c6e68a8d12f228c4521882f15121e3429d8867111a396a005c1210016114c4fc89ff13b2232c6a885ff0c023bcc091419b8766202c13d8380824727e44c4894d121237044df8dc70ffa1ffc38385a513f627dc0228f351e622ac442f88771e6e3ce454d80fd036e066c0918edf01b53ce63838723140a14ec6f4c78d1bd13cde1ff83fd15353cc61d9880b0eb23cc279ac52f1bfb11fc2554d51968227d46fe8d509e631c8c5024f298ce619c40e184e91b3137f631f8dfd13f6368c4df4ef38bca18cc31f866d13f6169456d8c8f0ffe03e4063834b025a04944df4dfd8c7e27ec2d287ff1b8f0d2c6e38deb87ee31ba465c1211bf9114e4c4890913fe0dec2fd88cb13fa) (ReplayFast.packedGroup 6 0x2b3c1c183811c5a06fc16280a90402182606c88731136211472f825a8ab3002c090882710563b1c5138639145e26441a98e2d11960b9c5808a210a6b1c644b544dd8d522bba02ac1b71565014e090855f0016170402980551d1228cc41a84dd13ae0ddc5458939137217042af82e718ae05b429a8825148a14ec61e87bb1e860ebc78f45358b66200454587890e3e2a0226ec5c106a6232c71684dd151624e44dc855f18ae15642d28a630a6a29122acc5590bca2914022853b187a12ac319863f08ee166453145598af6118c522853b1d29137654587830f0e1e245438a810d7e1f94545893b05fe0bf462b897b148a1344022853b1d2a2b1425540558b8204842af82e7001620ac413861500aa3a245178aa509ba270c2d9857d0af6031c2d9836f10022f4c6c58bb7062d13765528991122217042af82e706f60d4c4658e2d09ba16945128a210a6b18fc29d8c3d1e861eea26ec353022e18542be857b1e7a031c7a383130bc20e8c2908e93104101560058121104e20ac2e0855f06f63a2451780550f1216cc1b78a2b04571c7c4004055845628ba029c12100160fcc1ff83fd07ee13741a985591466275c41a8a8b18ae014c02a816d8c6618fc42540558a6a0b9c02a83af062e05d40b645358462182202ac82506a6275c2d98939137225f417380550a69209616686099bba1f0229ac35313ae16cc5198939137225f41a58d890f8219d41608231036610ec1d18317018e35a409f40558b82157c2f28c8d0afa031c5cc4053927226e44be85c10abe20943c585351e6e014c02a88a90c12371e61e8a448ab30d4c1a583f707fe0fcc173837b1056209c30a8911132225544e18a2f154a16cc2be80c70ab22e646c5831707460ebc7a04d8b84621f04619c53b14412e6617383ad1df515664c989130f061e1c2ac44dd801604841fb8b99146620d41b68a8b18ae30cc319863f14c6137473089d698670fdc51989b912fa38b41738b0107fa0ffc1f985c10abe30cc29a8d8b1b8e0ebc189816d82da19d46eec53b1489371e71682e7160236247468eb90f8219d444782c103662ac421d874f07460c4c56782011d31362e71682e7160234a4646cf431d7114d64dc897d07ee0ff41ff878b1e6e219c4468a451eee14d2619c9b912fa38b41738b0107fa0ffc2af88cb1b1230cc75c8f430ce1315e5458719148930ce4dc897d07fa0ffc6c4878b1e6e2ac452287191ea52e661fb83fd07fe0b9c41588270c2a28bc5cc89c30b660dbc2be857b1002031c5e9c313176f0e8c36a8820973318545528955132238b41738b0106f6045c4658d8904563ae43a5882107460c4c063858108c63a545104aa58e322882115c9130c2a1e0c3c3822a90973b5c53145598f1228b47b18a2a89bb20d4415836d1516298c2d28599100211dc3838d791489113e6478f470bb908ae3c48a2d14561afc7b387e505fe0bf44a08d7f09a217840d48f47191e1992114cf5f0bb50486090822b0452294c0108a76845308ac09082291e590b0e3b086dc845308ac4f781210016201441f822914ee0d4c377855f069610441d882e7193234c42f285ff0586066c2278382858708ac09089ef045229dc2af8b98845329dc114802114a508a653b89ef04523c9c536422b845638dc4f3422b82421fb41aa822b049b00844f0422b8fda002c0908805107e10442af8355120a26141ab834b07620b9c64c8d31101617fc115819b07060e0442f887711263c6a115c55f1e0908a6698855f1dd21562090c00b024229e44f38a7706aa1fac38387110e2e29c453a86b70ee620bc7234121801608ac26e89ef151a294c161834b069a0d4c51889d5105e08a431f8ddd1b8e2984090884b18ad08a65448a53049a27545188979126a0b9c5528a6d0a9e179c3f08d8b0b92172c6fd814504512a965448a7f0f12315c530854d0b0e120c52148f98dc6221e4ab8746849b294c1268a6d0bce30f4521424d8dce275451885c110962984529824d0bfa0354610484b936e24dc6f18c8d08a509364ea8a53136a25e449a89ef05ce29842a68587185e1f8422880f911f230cc4438f15154a0eb41018387062e09344254aa59c862f4a47cc53b1ad216dc5bb8676858708ac00584dd14a626d44bc8935151a27bc1738ea711f23774536854f0bce1f842e485cb0d5212bc0a3814505862a143b4874712ae315437148f9801608ac26e82e713de2a345298e2d1d4e1704552882f151223e43218641176e275431f8a610c66371c0908c571bc704341b589b7126e378c22985a1177a0d142038e909bc7043417f82fd0b4212444794bb7936a25e449a80d3176e0c5453f81fd040221c438687891d8a118c75c8a9b0e9608543718d1b8d521bb247cc9ef14a61704552882f15123a9c1738d1b14fe1e246f189d518ae23e45304c5786d62a244f78a7f0e1a043462b86a90d562a143b487e505fe0bf44798aab12ae1c9436f4c57936e1bac3768477042216841a283470cba196c17f82fd080e315a47cc2e71d4e378c47c8e2d136a25e449a854d0b0e30bc57a848717a62a142f285f91c863ce442d8f37074622146fccf150705378e4da8979126a034c1898315074621c42b08bcb15ea179479c8a848ac32fc42b085390ce1346e4f78a530b822a944178a891d4e0b9c5db89d514a627bc2e088f9154a3a9c71689b5136e)) (q (ReplayFast.packedGroup 6 0x26844908ab1111e25941ff83fd1e69159e04d80970ce914d61bd8c991a62254c2ff85eb0eb224844d08dd888a70ddc79389ca8327002c0908053000620d40c9430b87620b9c1a98d3106262c0464c80c7019217942ff85eb191e25944d08d631dc6155c7a587e083273c9c53540038242002c41a84110abe014c1d88193193234c440585e50bfe159c3ac836d061600ec47a893d000600d442f88bd12b211b429d8719094d0c2e1d8880b0eb21d343a58c990bfe179469885c10abe0b9c1858ee507060e04784857d018e0c5c0138239044e08c410084530f121bcc37687c10d5a026c299853b10be23144268edf0911114e2f2857d018e0c5c10080271002114c6f087c088a709243c1878d04b6228c43189ad1d7e26a2185c3b110161d643a68c990bca2c2c2ff8d3105ce0fcc1ff83fd06163be4229857d10ba031c1898317047208c43e0878b0f1214d2185c3fd07fe0ec417386090afa031c1898317004e08c442e82390f821e2c3c4830a90bb026c6c446098b6636bc67589011561159e17389311362274c2d983770afa031c5cc8313062e218c11c822711d21d6c5ea88010e3e29f22b0c3870402096a29acef9100233241d88c991a62202c2f285ff0eb2114c38f8de688a7247442e8900861736bc1fe83ff07e6218444180b108ee2004664871f14f6259c35c8e6f0fc9064e2e08121001620d42af805307620b9c1a98d3115c22c041898e2d19323b944058201018e03242f285ff07fe0ff46478daf1ba2216c1c3889b1dea096c3f0874d12ea297c2ab8ee282db169411540538242002c02989f1105627741fb816d13c2064c319863f13c601cc76b89bc832720ac41389ed032627942f38ea2832727741fb8ec7137a0b9c1d283810706252448285c10326278c18585ad06963b5c086865d1ad204ec09e818103b10c2e17383a507ee0e045678eaf04f23a820c9c2e70a9a161c76f8c2f0fc211440c981e71c1105b6090805313e20dec0b686330c7218fc4f289e30c2a169456d85dd0afa069405f8f4701d6057a0b6c053001604844f8882b13ba209c4f689071d8e26f42d9816d13ca0dbc6b489df0a7625ac4f18e611b5204342ce8cf910f505b676389bd0b660b9c1d283f70706050430a85e10bba15f42bd84590a4203845ce8f7111c1014e090800b00a60c2c4be89b914aa05b45198841069a114c31c86430c823a9c6224453869a0fdc03989d7074a24e44dc897d05ce1c8c7168ea7159e0c4c1c18381082a080405482c51be2230453181c386de2ca20b6c835151605b453786390bce371a0b6c835151624e44dc897d0386291429d871908a605b44eb445385ce0d4c06988cb1d2a2e7c18a84690cda2fc45e541c3882224e44dc897d08a6275c1bb81c31ad2291429d8719187a39b43e086770bfa0b1c16681b315623bdc0c88c2f154a298a0e1c9d7127226e44be82e70f061e2c3c687870f122a1c54086bf038635a4522853b187a39b433b85fd03663d6c0c8818f185e0e0c1c48a63075a09242d688630e9204f445184d1020e096c0ed88fe83871e343c589b912fa0ffc433888d03862912229c939137225f4173835301a6232c18a81fd10e2118c2b087e10d521b8c370874b0e0e1c7c5228c9b15010c2e41588270616114c4548a23144e18e42f38c3d1441114e1738a5114d625d449889b1145e18e42a785e707ee0e943f086a9070223242e48249150612bc3b487468617170429a830b1152288c4e184530c6618fc76b8a2488a70b9c229860906962b14510853b0e3230f43e087bb0bca08f4118874b104212b41d18566958b270c4aa89910f161e346b48a210a7630f433b85fd03663d6c0c88c2f144a2a9608685ad027918264aa899112220b9c7168ea70c12288429d8719187a19dc3e087bb0bca390c163874b1dee20840c783a3070518264e18955132224443c5878d0c1235a4510853b0cee06cc0c88c2f144a24ee08685ad190d114e4e182e707e60ffc1fe836f08a630cc4aa89911222288438c8c3d0f8217f4166893a88a7270c4aa89911326244c3c5878910c2104c51588831122231c2298a250a9a02c40e187e108a2122a49dce431ded182654d88611c862244746430b85ce29444ba8931145e0fdc1d2834d1d5e10541898acf07060e0471682c5015208041858ed2838714ec33b8f77038514d617383530a6a38b44658b011d8e288c4c8895501a60c541008ec50c12190c3208a9b0f1a0b1c510853b0e321f02304c0d306a62c044aa8991062a21c423181fd06260e8c2b087e117961aa42f286e11e7239c42accaf5145914d67638a2e80a70b9c2af80530ab225f449c8a6f0a6a28cc1fb83a5069a2b3c1898e2d07020e0c76384150402050c0a382c50c1114d6029855914de18e449d8121001620d4545853513ae16cc1bb8d69148a14ec4b58d9914c525ae2aa85890cee03e45bb4535906a2a2c31c893913720d4c4658e2d0a6a2912425c353119620967168ab08ab3157c090800b1056209c2ac8825109622a61fb8873874a385a425c55f1056209c41282e7144e270c2d9863910560dbc4008707115235a4510853b0f821eec425874b018e25ac439831692d71c1c1128e710de6120c23b8a97144922a62d9836f1d7a2002439c3a31cf22082425cd09027d20961738a6b12ea24c451783f7074a0d3420b84150626) (ReplayFast.packedGroup 6 0x15219ec6bf0a7626244a6890913f63ddc61e8e350cee216c2fd81b310ce27e40db8191137e16343f283770b6611dc09e833d0e09323629d8719008a3a5461e84ab088e18042fd846d88da22f442f4c878956315e23b8e0087670ecc622c759101530ce3aa880a97a7014c0058a09173220ac4138a0513ea2f4c4ff4c05820216225e9c9d905a227dc38c853b180a1f043a587830f0e1e245018a010d7e1d0c4ab871f0dbd2ede1ac81c108352e6602989d9140e377c5cc4bad8d5e084c3764b9980a627da5bccf470b0111ee23d858696bf120c2514ac58d7234dc5624b138a7213b43dd4aef83fa2eb2562c6b90dc61b7c3e3896b953211d24b3c47b089d24f6063858088a71adc39241218b4e15f2058c6150af9014e0058121000624944d289e700a629e4058883514520fdc229893d1495254e7ac81c4927b0d341d882e71d4e32641c184170be2180c0c78dd088a7157c1a683f70762269449282e706262b847168f23018e07f410085c11e6502c6001800b0242014c53c89e7108229d4058845314960ec44d2892505ce326440583830702066c2f886030c0a1d2c3a6824914ca214c4318a731247222c45186b915561d1c264860903fa0c5c066856302961f8403b856783ce3bd2229c4530c66248c1a58353139a16cc7308d8f07620dec64c880b0bca159c2be840901c203ac0af85dc9247114c2af83b11e4a234664c85c385ce170c1c144538abe0ec44d2892512d20b9c64c880b03360e0c1c0874b0eae1d340b5823b10be218c02b8a7310b6051c2e288771146234435c87e103ce096c422807b0d5a29c438f86df03fa2b841a98f6a8163002c090800300a6210453a8a7913ce0db42298a4b016222944e686330762269449289691932202c30186050eb2376476b864d14b122961d8856185ce14d2058c0030242002c0298a7905ce0ec44f38a4b12d224944d28535139a0ff41ff8c99101617c430186050eb21d3442f8dd911021e2c1858d6914761c6429880b10f822964118810d0b5a0c5c063813a816311fc058430b90c6228c1d882e70615114e00581210006014c420836d14ea29e44f384530ac23262412c7570f7515861f983b10bca15844e685b31016159e3a682d314e515864d2892512d20d4c2b086490bee17d44128f368ac30d4c2af89a5124a3c2a229c1210abe002c001805310820db41f98a7514f20ec44f389a5124a25a464c880b0bca1d5c3ac874d14e628ec12689cd0b660b4e35c857d0af61f9407082fd1ac109361fe83ff07620b9c1a9884b1a562b841898f370476217c10080c90a62213423c8c9480a7279c1bd882b104e28a41d2834d19e5000e0298003049a000c02988050242002c1bd82d31e4e114c4f6883507d220d44ee89e50abe241c4c383b105ce38441a5834f1932202c1c18381137a17943a58141049216cc2be857b1002031c07587cd062e07f414f806b09e61782229cf2713ca24144c283b105ce3264698880b07060e040cd85e50bfe1d2c3a681410492217c429886313d6224c44588a30d721d0c2ee85e10a46114c78c814a88a7063403b866504b6323c0ef8f0685a7000c090800b07ee277441a805307ee27741b683b1193227b41fb83fd07fe0fcc4a48905130a17fc300880b0eb21d346ec885d10c627ac3c588a50d720b4c3f287c105fe0bf46b087071c9d000e02981210016000c2298561106a00847938e891445158601085610ace18fc3198eec8acf0ec4173887b193234c440583830702066c2b385ff0bf6348c3a5824910be294443b874d149e1ae45558747099218240fe8f168c1311d437145619e4e0d4c2b082e71a620ec443d853515c238b464c880b07060e0452882010bfe1d344318dd111463bba229c3f708a60084511453586a62f12229c8350a6a18cc31f8453193217ec77644538ac2114c010895c8ac326642fd823688a7326432085ff0bf6246422945358a6a15822b3c9990bf6159a2b0c3f707fa0ffc1d88c991a62202c2ff85fb123226644ae8a510eb2214c4488f348a6b0b9c1a98d3107fa0ec464c880b0bfe17ec2f58919133229443a6875910c6228c185cae11e221582001c053100a048400580031082157c18585351e4e3a244e185b31dca0d2c66d453587ee270c2d9836f19b512963cb8b128617157c1a9830b1e4e3b92185c3f712aa264448883530abe0ec417383131932031c2f28c8f14420c2c512444f8aae161a185cc990bfe01141fe83ff06a634c4716884b0949064e0c9857c80070484029800b106a000c31986390616363c535844f1cc2272a227c63913422594490864106a634c429a8db4861720d4185844f06da182464c4861800a02a45cc825a8c1318fc77c88710c66218430486410c860ec417385e50bfe1804335857d018e248c189831704621f02491c3b10f1a1e2454d880110161d645bc8ab0889f18fc319844e91eb2e2c2bf487b804a009c18b48718e0e2002430c9451cc22582304c9811cc22672227cf3b13a50c2e31c83531a3e32641a981170c7e190431985e50bfe19b45af830b08a6113c4b0445390963cda185c44f1339064e2f28c988007104402983b102420b9c005837b00060c2c0c98453193234c44a985ff0bd61d6449089a11396216c442860907063c542d985eb124620046b48a390e3e36645338d6309061632304c5ff0bd6))))) (q (q (q (ReplayFast.packedGroup 6 0x325c64c85f114a5362e1fe8e2d05ce2c041d88c971932202c4da8a530c0a180c3a6830a9a130ec41738313018e064a658c5e50af90a260a3814301b108d638d8a408323002c1448191046a27c2447c1d30d4108d6173823513ba0e9444785b50b5e26f44f0892b869e2f12447c82916c208d44ee83a507ee0b9c4148313082e031c0d9855913c2034c6df89bc8ab320a430f85830d4e1a8428d84f90a9108d64148907130e0b9c68489eb046a16bc2d489e113c615346eb423590522bfa112c54d13c10646144800b0322223c112863306f620a465882350b5215646c588a914491566307881b103e339414e83e702fa060c2ef86a30a2e152211accb1105218cc1bd892b16c2362c6f18829046a37c42a78bd315fa28ac6e182e70a6a0e8c57d85589be32f4c511423585ce08d45e98a24846b20a411a8e629bc72f4c5134d8b8c8a22a45134cb185ce28bc1d28cb11ac316d42d78d0793a614d45284cb1945e20a4319837b125629ac3228a5f10521fec1a683a505ce08d452885351cd2274a495c60f0d42206c40f8183053a0f9a447c837111e24ac57f4b4d9bd22a6a4d1c60b0af924ae49c89b912fa16d42d785a913ae2954374ca630dd229120e3c0d306a63a9c0e38b9e911f223c6f18ad90b5216bc41b82e71256291c6b08a5d0a9e3852495c8370c6619144d18df10f0e2c1c383871f169a2e944958d35122d2d3651c8d3514cd2b6641b8afe911f20dc4d98933111e16a452f8645174a29aa447c63315b224cc4d9894a83230a24005888f0322089654588a91465064611288a9122226444aa81910b6a16bc2d489c31446289451086e9808a1534069835305ce1f842b68127062a232c7168469089a03ec7704191832208921d6c625103d06464148d6305ce1fec3ff870706962c045e98e2d122626444aa8dc31ce238ec75e8045175a08d4511853501a60e8c5cf81271d6a2bec0c88a27145a397c2a78e59096e0eb211ac61f0dd1089641482e7145e0fdc1d2834d159e0c4c20a8235044a2d342da85af1b152d3649989b31b7e1fec4e9871f01a629f45288bd519fa3834541488f8512002c5a6888f106e2bfc2d785a914aa298c2a68e1f160d223e41b82e7111e04e46b185b50b5e260c4cd8e7d0a69223e6f1883705ce38244478aff0b5e16a45238d6114ba296c58bc54f15e9223e7048de3106e10441738669160e2bfc38385b50b5e32c43c3888f15ea1aac58b854d1a0d223e71b8a3d1252273c526853706a6223a658ca3f1be232c453d4e09906e3722447c0d31196212c6178b9f111e03f40e34de3906e378c3b4813910352d3641b8a8b169a297c6fbc5a915fd2d36173837b106e2d3449989b31a122a0c57a8dc914f90a261448cf993de25be6fb89ec8e5f196432b8e9c8c97031c2b64289997a33e46d4896f1ad2002c3978633047a24dc4db8a431c6229847048a5314c2359438c89b512f226dc49b893505ce34245d28a8514da1e1c324864b0a9e3aac3f082891d4e1acc29b8dd91562217c4268a9b028e3a1a718c6451c6229b2722c0d3173d38de04d80990f8138262d18e0915b22cfe3be8b3e9c23074c1b5843e9347027c05189a30c1e1a8a6f8cde314d224bc5d2472f801608f45218df10e5e29826b2c35318ba2752397c719136a26dc49b8935082219a46848a850f0e0a2429b872f0b56168c4ea8a5306a6232c02280d310962e7c093888f0322071a397c9b7126e342454287870a6e2e9453682e71cbe26d44bc89351c6e3594529854f0fc21acc70883ad10b637643978845028e0e226b2c9b7126e187c6c48e090e961df43bf87bb1aca14b40c086a69c6f26dc49b8ba514da342454289b512f224d429884b70f761d2c7048a530a9e0eb4709c6b30fc1382630f8e449be3002c11e8a430e3226d44bc89b7126e24d41738d09174a2a1453687870aaa1f8472f82890d6614dc6f88e111bb2216c42281471c120e22708c2e7075e050c1c38e098e5e17426f8c53108fe12dc28a4deb88d2128a6f1cd091b6b1ae43b4802f00621b8a6b1cdb51ac5377601680311236187c2c14db5813e028c40786a69b532a245208d9986aa30b26c5c9d301a629426c4c61f0af931760e985ab18b9358e04f80a30d49358648f899f174a295a69bc03b006e162a68fc04700ae235a1d6c5d10b92051c0a185ef154d0a261d68203059a09443a882889a132bec1f0894a969b24cc4d9854d0aaa29445a68a6a99f3002c67c8cbd99d632f45e98c9714612f4e1fb8bd2997b2a245178a410e3632f267cc83112dd33ce2d8860b0bb61a7c26784c90a9133ae1aa834d14612f4e1d28c5e9733034c2b6496f951a2a2c11ec355192d002e005805317a62e6411e883513ea27fc4ec8b410bf627e464a89bf0b6625bc66d4c9b89061bac3ed8586992b0d646f5423d97a6014c4c4894d121227fc4ec8a05047a190c32089f70e3214ec6f48c8d90ce0ecc552885b0bfe1d5c4044aa58c0225de1da880c867b0bf47a4423d80162f4c402884100a628145cc89ff13b227dc38c853b1ad20ecc19e87c10f7624244c48757191a26fc3a68a030d7214ec38c8f77187a217c2f285fb100e22f44fc8d330b6608f44bb433d940a0ecc4ff89f70a7626244a689090f061e343c387890f16280c500833d00aa26fc1bb89bf0cee06cc55240558a7630f471a86770c02) (q (ReplayFast.packedGroup 6 0x1d61d882e700f216d42d785a9023608e4118887b1932202c1d9838107061d5c3a6816b10a6222c03a8353138e27242f88d8a80eb0b9c1d8887b02d6218c451885f15c20c4c10080a904b601dc03a8dd1109a17c42e28a4708f628d2118c2e7076208e41188353128a24044e389c91aca2712118c2e7076208e458082308473260429a899884630ec44058757076632646948231193217c44374231938e257448c8a3510be376438c8045117a14c4699411b87620b9c683407987620b9c334884b1152046c43d8c9910160ecc1c083830e961d5c3a6816b0432214c4318ab110b608c444588a311aa223411c85f100f2092c12d8e7500ee1e3415387e10296001c06686b50e1a1bcc5a68047093615b2125c20103ce0c5c2b187e080f301e403d8861029508e6454888d02d6086442d82e70cd2092c11d870d0f122eb411c423185ce0ec41898ae1040207f40b5887b0cd2214c4318ab110f2228c46a825b00ee01ec3c682c7054e37442f885c505121f8435486df0e0e1f041228045008d046e425811b06960ff445483b105ce326440583b30eae1d344468cf3043208c42fb8de310c6216c3c588a310e2092c5d6825b070e08e60a385c5108a1ab43f0423191520ec4405821919e622343a687570766326408d83fd07fe08e43028df110a6218c44588a30f160d2c45482e710e2092c5d6825b070e052c0668317044e08c4379850b0f8108e6454821919e622341a582e70cd208ec0ba816b10e2092c3c48317175a0e1c11c889c84970d4c1a5824b1b8508e6118822704720d2c454878b0f82142c3798b610497200441b8e70823722a408d821995b2264208dc3b110161d343ab8c990bca0ecc4548cf3111a0ff417386691a523764429885f10c61e2c43c889711462b84189830b0402031c12585f1109a03642ad84b3049a1f8422886ad0a2a08643db87b9048a046c2c58a35191e2b645124cf395b22442446cad912a921be1d88c9910160ecc3a68d290eae0ff4185484b87620b9c3348975126226c40e38c991016066c1c083831096048e1a68122909705ac277886311d2217c1d882e715c20c4c3ad820101521cac4268e671d5608ea0e3c3f702472b64517404b8322002c4258da9047a24d44bc89b50096048c44681c706a627542d585b114862984529864f0c9a094e2a683b105ce326440583b30c0a180c3a6885310be2ac44458a9b0fc20e041c1825302963c54003858b090621ba446c23d024623420e3c23d024626d449a83b105ce19a479185351db2275432785ab14c1048e4da8979126a071c091835313aa16ac2d88a6114a6220e3268e14838f0fdc1fe83ff136a25e433486490c8a219c530888d0b56168c52189d5038e294a091c9b512f224d41d882e7024638543268d08824726d449a866914a616c478589d4809736a411e89b7024633cc67588830c8a012a441cda9047a0d4c4ea86331bb62984327864d14da33ac1a989d503a626d44bc893507620b9c64c880b076617943ab874d0d3e2a1429688830c0a214c558888b169a08e418b8ed1070533ce0918cf311a30ec44684cf39b5208f44da893507620b9c3348f23197b3b7476c41239b5208f4091835313aa26d44bc89350762326440583b30e9a2a1465e85e507ee28c44da8979126a18cc4418df10c9a376c5304123824636a265eca6d0c92378a441ca531dd617747a381d319e5048e11e86691c5a26d44bc89350c660ec41738c99101634a43ab88531bb2236c324864d0c0e298429a8122909706441d882e7001619a465e88831b5208f449a8979136a212c64c880b07660e041c1874b0eae1d340b58ab110b621fc4428e1f06a627542d585b114c2294c6eb8d8b9e2a30ba425c23d136a25e449a884b06a627542d585b1148629845298d658a9a161c23f8e14909708f46c585a30b62290c53089d50e32011442585311bf9212e4da897910963cda684c53514c216ac4ea484b936a24d41d885b113aa212c3ab880a910706441d882e7001619a46d488831a12326440583b307020e0c3a587570e9a359470fc16b05ce0ec443d8ae10626325c0fe8201136a2a14558885b10a61ae446a889b10f21b7c12d870700ee01ec1638de9054e374402382450be201141444d099a1235961aa89b7009729840258d649a130ff41d882e716020c4c71680c7192e326440589b50bca34a43ab874d061617c47754883801606446d483b105ce19a4684835506a624d44bc89b51106326440583b307020e0c3a587570e9a09240b58ab110b62a1443f888511361ae46eb823b1e2a1d0c2a6858f0e8e148c3f0845103ce1ad412d86e705421ec26ebc555028a051c3f0810103ce163c228884491070ff41ff8d0906aa0d4c4da8979126a0ec41738dd714a6153464c880b0766385430286030e9a1e2c42988631116220c4518c050be2387c18b4c058a9a03346024e1f85ce08e4100823104b61f041c3850b1e2a163a70acc99076637c630286031bb1375e1f98d0906aa0d4c4da8979126a0ec4173855f1bae29b464c880b076617d42fb8de310b6214c3c5889b10f237c418b80d9000a092a6f8c23904621f042988a429bc717d42fb8dd89baf0d541a989d50696182c405874d05a62a12684c3b105ce2c041898e2d1a12362c64b8c99070626d452986050c06158c2f8885b0b12221478a4d8b9b16) (ReplayFast.packedGroup 6 0xc6c030805f05f60db41f34d338006187c48f800d0022003c3078d3311b134e63228c4e9a67246c2a687e300620044007800d005e1b8438f891711c6342624186450b0d341e09f813b033e076267ccc3d003d33ce2418d78997b17ec5a04c2d8e961b8a5ebc3a317a717ec4064003924e0044007800d05e60bec4768003121d2e5e0d9867296e312bc2e44b618a4217825a6c5a519912d260d181d89607168c2be4adf8eda1dac0354add86ea2abe076832c927b120c38986f092470f8c1f2806a9207207440d83e307ca2b7a46ac81d10361b7c0c58b7091a30f541eb8cef00d6140440d489d87360a3c1d0488d854e078c12c488398d20e7c15a8d3890f70efc0dd841c86231f7418845598c3e206c40f829d0ab201ac27e869d0d4e10c4438c1a303a915660c181870ab121be4d38015002623da434c369068121861d8831290971b0436188f08333066454d40c981920bac18947b9906a3bfa374c57d0afe062c5a442799b0e2b72126c6ab155d064e36b86d90a0906460c88123001609e40c9837b100a0fa441c83f31b9a24dc4db824d13aa16ac2d881d306d635a45298443052a0b641f7818b030e04dc0848105193217c453684790a86194c6a74479802a005c01f424d87620b9c29a866914a6168c5218a610762202c64c835305ce0c4c46580c908f1064e091800b06f60644402827907d220e46b183f303261ba412689d48dd3064c091800b06f60644402827907d220e41f98d691b3227141b581d3088604fc14a818707dd064e0c883b105ce14d40c9427987ee0fcc091800b04f21ba451888390f711ba61fb83f30246002c6cc8a2110721ba213cc279114a06423dbc4750dc909e60c881230016212c1fb8dd507e620e43db82790b4637345218a6106a60ec417388cb0626032464c83b10cd2202c23cce2d136a25e449a84ef04763b8c6ec855508f2373a425c3f71baa048c005883907e6064c3dbc6e90f6e30b43dcce1113a91ede1a58355087e074c4ea46e99c22271235ac543172d14562ce85251715064e1a9819107620b9c18980c7032609e2144c527171509e61a9886883230fdc09182e7001609e4419828914660f8452a8191074614542da85c38a6a275a28ac83315fd0646144883307ee28cc1f08a55127226e44be83f303222bfc2d486e887c316bc57f428987ee0b9c28a83a3051211442da83e10a6a270a1f0c5b5074620cc5eb83e10a6a240a1f0cb1d10661c8c3fe842f17010a2628a883307ee0b9c14484510b5e16a44cd891b1446291c5d38b071b3e0f8228ac833046111464198dfe87c329243908a4f0aaa2bd452642798246002c13c8def07ee373451883e1136e24dc4a5430b88e63052169c09b012a12b44ca42898c3e188c307849f12362c745114279847237ba129c463127909360e9836b08860a541f781871acd092e2a286a6847320b4118c7731039086616d844083cf153c2e541c7817203c20c8ca3313ae20e4708414785b61f52091c00b0322011c4f68123028e157c482898507620b9c64c880b07660e041c185f10c0618143a5874d049227944298863124627aa0a3c905130a19a40e389ef0a2a051a0f0c1df04f2096a0a3c9e1129224144c283b105ce326440583b307020e0c2f2816b0eae08ec429886310be17140a38879112a1f840f38205109a2b8418b8451018e0a24647811d0b1a278a0e3c905130a19a41d882e71932202c1d9838107061d5c0b5885310c608ec43c88950b8a1f840f3820506220c5c1ab8288824727b44a48905130a0fdc4ee8cf915b216bc2d489e113c6277c4418d64823711fc2c3407983c2081203ac7eb009707f4795404783220b9c0058669009601d403c8123008e16d42d785a9023624041a98b0082370b9c1d8823902360d4c4a289c713922714169864f0c8a094a08dc2e7076208e40e383b105ce32642f885351392193c76c404782360d34679821902360d344468353046218cc1d882e70cd2326440583b311a2180c302874d10a6015c558885b1116235c126864f0c9a153454d878d058e1f841c0838304960a9c0a580070d6a1c343e086f30906011a126c30b049a376c51242318f6e170c4cc8991046226023dbc919122208c448045c38cd214561d882e71932202c1d988d107061d5c0b5823a8237145408d8c9916060ec42f882e71979046e581811b0a2b12cc4d48afd106e2f4c4c844b38e1a1e2471b411b8cd2046a091c07900ea0ec41738669024616d42d785a9047212cc1a989c7128a24041698e1489670b9c1d882391602071c16983b105ce14d44a28e1485a7193429a89c8838f0b9c1d88239138e291c3228f0a824701d403c81230c660ec464c880b0bca17c43a68ad907ee28b451386b90fca3d442ed412380f201d409183f706a60d2c18583f7038e18cc1d88c99101617943a682d3106e223a169c3f707e60b4c516412380ea048c03c447b95b2289a091c3f70432223467983b10cd2326440583b30eae34a4091430b9386093641b8dc2838f2b645114123847619246ec407980ea25d449889b100f2048c2da85af13a629441a9824c824726c44988975038e048c126c3b11932202c30186051c5a218c474875b05ce3aac18980cd1dc5071e52881c7069a0d4c51789d3046320dc6e041c78cd226c4498811b876232642e18f2280f30ec41738d61038d))) (q (ReplayFast.packedGroup 6 0x250404287cd06a220a434188f30642268a1a8c003010a20843e6881b007a00cc4bf432187460b94063832111da0d44189497f8006021404488430cca10ce2d28d7a807b000c211843312fd00ce019881b104e00f447947cd8bba2b24048c17d02bd00f600188b7166a2504043808917261f3447640339ace000c04486270c2a134c46c88b719de179475788f7166a250417287e3010a00fc0218033007a02441d183d5051e237c3a388f10cc618e41fb85a1128e15547194d6780060bcc47688b7166a25045e188271acd1f3600182f50fc61dcc75c8cef0c2a189c31483e3041a134c56a8bc30f9a1f2c13a829e9d73000c4108923064211cc2c04eaf8c3e3a9e416881a8463000c020803f04623a9a751c28d04d937760018ddc97d71f8c001804100861fa454887070e02238a118cbeb105623cc118801f06963a8a5f5c00317d608c41ee8087103a0a5c16f4ead85260b7a753c2f306892fae00183dd116e2fac59f881c97d70f74752844506e623cc5c38beb10393a961ee8185103d3a8e64b88e09cef06140eb4e6582fe0582118c82f07ba08c20ccc50d03312fae1798003116e2cfc40c818917d60cb26eec7830f1225ec4714dd581fa193c2c447998f321bb21f0c83707c136d635f87a71b51346e0d2811499e30b746784ccf8906017a616c1130cba166a5a3c5551a1124de10880f90691191e07e8647185d24be497822292670ab4221492f85763992489c5551225249e28c8496923f03e45a3491b8a861f3a092c1c10249245e0dc8ab2922719142c447118c72318a031c6390ce501862aa86350b11017e2aa86350b0d00c62fd8c26805f15342c5402d8bb600462948740801f0dac0868b52801b04342d58b64800700c40178711126e018400189330ee632d2001c011001a003c388893700c6238c0308db5125e00c4017878500061b943a5805f0ffa20ac016405f805e00c400186e50e9601846da892f002200340078711126e018c471878506da00b6470890b1225000e388893700c601846da892f0022003400788e30f0a00b4476870711c2245c001836f06da1fd4473891305a21ef43e0874b0a76249c6ee881b01a63752001c00f0e2224dc031805f169a245c008800d11c21c1c0308db5125e238c3c28003068a06ac61689270a76246c4158cb91225246e355802d0ffe246c2d6891e923706ac07c8011001e003447088ed11ce04541a9891a985b20a43ff85a90b6a04525a6c2b90445018e018802f1ced017e02f891300c236d44978031005e018c372874b0022003400788e30f0a2384485c2d10e1a1ef2031c0611b6a24bc008800d001e238c355805f12261c4449b802d11da000c38388e1122e0d34031822306820d241b788e7008a242c089891f923e120c667490b8022003400788e701f2242c08a40639226003c0068011005a23b41a689170e0e000c045806306820d241b780f911ce045448dc04512172d3448d813181a6049a031c21117a9017e0308711126e000c02f800f001a0db4415834106861ffc3fe871f0446022c1568443026204542d481d680c3003c00680110e2224dc01688ed000601840188063005e23fc751801f121630b4383871f11c2238c3c480471856237c4a0836d08020d041088d1b0dc62dcc3c04ea3801a003c00888ff0e2224dc01688ed006200bc3dc8cb5122638563a58aa0805b000c016802f06d20cba485c0610062018c0178e148e230044007800d11c21c44001834b06aa242a6a8c6b91aa13a8633c850d0a7d2a9e2328aa6985b0044007800d18593a661e98330985b1d3461686b911e13a4e2f8880c9d1b153c2f8856a9d131e243794e8785a239f629d87c09c830edc720427d84fa105273cc5a70afd39be2fd8bc69ccf09a41d04e6585661d0a72dc5f1178d39661dd84149c8f080c7704e3b87723a92718c60b0b01372e1dd8bc48c7b18f46e54e2d8bca2f1a5d5c79310cd1c463f58031005e1c1c3888baa88a71b9422986e29c3f02a40a44c458782311270ac6e50f02384635c86e09bfb18542c048b590a622d26eec011001e00344a185af1bb937c630188089bdf0c140914de3892e16826b9c0d310c1242e6b9890a9baf0f1c1cc4dd58022003c00685e50c1e305c46c416f883605bc20a44e789ca139c613417782ee05cc6104dd18c6a30f2616c031005e30b26d4c2690e85241e3f488f280070044007800d05e623b4008800f001a000c47987ed0022003c006800311e60d544834d8b835e06a41ce4d67972623ca6b0c5a9161720dc5b44a8f85a22eda487c10b03b1000e008800f001a23bc585890f0e0e000c5a687e30022003c031800d005e182438f87230e96238c470801f151e249c6b38aff0022003c0068d6111c1359e41b8d6192260b44664c7890f792a3e008800f001a243c391801f0e3e238c3838a8e9617243c38380030022003c00685a9122e249c38f872311c6007c547c53b0fc60044017806300062d34304874b1909243e3f18a8e8007003c006801105e623b40018cc91236243c4738b0b11fe0b94470853507620bec46f4d338d461fcc34f490f86de000c2da800f001a004417988ed0ffe20cc17d8123121d33262d78cc89617000c1728011001e00344148d331616207c48d83a31ac21ffc2da88e705e623b45e28353120d35962418c829ac3000c4148d33103e) (q (ReplayFast.packedGroup 6 0x1ed418d89bb109e30e42a680a3013e04e435189970c662f244d58c531326048c795c37319231c7c3fe41238106020403f8d430142027c1b681231922110a629c9830a9a265c3198bc91356020c03f80811e56350c1a7898705a20114550871f18a53cae2088633010201fc795840f18521622795c17115e13ca60b883bb0756262c578898e98a7265c38c81710e961b7c0fe8246987330e44db883318a605c4040807f0106350c0918cb7131d3c961ac89869e47034c18c4f1f8e322df6022835916f9314661c89b6909f260c18d89bb0146027c040807f0106267c55a8c51136e16a4427869f106619444d98dab0a9e17c478f87070e3e265c4d589870f123a342b48bad1d6611a42328bec9e3f05c4783cf070ad1324e18088b68a270eac405450d8a1a144c3dd431b863620a44db882d192532b62af85850b75314e0b88cc0893f13442ed431b9e3e0c6c4db899719661dcc4d9431b9ac616bc4cd85a9133e153478f80a3013e127c351863300fe020c3338c19132e267c0b88081010630fc3b487af195a2f244d58e01092a1ff422b87e50dc20c6c6294cad8e3e32b278fc81b093f183c24f4c939062264c4d98c931e2f0d6c4c34f0b86962fd277fc32f01722c720dbc1b70ce5117e22f8496970f20bc5c34cb985021052651c615093d303e0da8416927f05741cf4135826a03da0b8c171136e265c49f870f194524fe0b88bda908f17c46504171932e303c4d98eff134e14ec35b89ab0d7226bc3c2870b00ba020c35d84d5197204e4354893f012623ec42384a51aca2f5467085370f761f043388677133e26ec3a58751054a05c42d6881b10562ac44c18993036a2a6a77fc6b713561ae402e80830d76135465c8139010201fc2d785a91336267c2a68eff0906161c34185db1e15303e35c86b70146028404080830e463c5c4d38833181d3c6e2f888089e2f1adc35c87231e2e1d2c61f89bb19723c6c4cf85a517fa266a78dc6b70d7226bc4d586a90906261c3c787130dd53c5e05180a10102020c78b4eff8272028c04f85a90d46267c3198c4e997304e465c899b0af6116c2be80a3013e020403f808300ba1adc35c86bd1356125c26a88b7132e02ec05c85e10b3a36ac4cf8555179218cc31a8efe9e2f1ecc3e94f158bf6328265cc6b90d6e3c5405180a10102020c65c89b3104e1c8c41989bb0f661f4c4d3874b17f932e635e86bb116e017404186b909aa26bc78a8139010201fc65c89bb0e9a3c5c4d388371326202440585f1075636ac4c78f1982ba178278bc6b9135e32e44dd86b7135633844cb4cb99e2a20ac4148993134e261c4cb853b0d6e26ac38586b9135e1e1465c4f1582721fec6b189a70d6e1ae439186c9135626bc4d9881b132e33844dd4f11818e04aa785c6451b55213e2d48d6285e3213c1784f0999b21fa2783c4631e0b2e3c4044eff8d3e269a77dc0ed0af93bde3b5846f0e82149c2304aa388023bd40bd8aa29deb0d941964eef87a60bd41cc4eed868a2d341a14ee983122ed4773c01b01e53b9613587469db30cbc19581871db13b8617a832b1dbf0f3c1e8806a9dbb0bdc35e832f06561b7c37081870a023b6614e806a9da71c5451e4ed1901220343ab83b510b53b1635e86e29d7f16942bd4eb98a06062c035455d8ab6157275ac2f5155d3a76719862516c62b54748c3d5103938ce40f881b07ae2b52706c43307ca207a6d6c60b1605367e02b88eb0eb52d865b085dc9b0b260c00a80170026239a6c1c5390bf2308a6c0c1bf0bfa19ca6bdc18701e1240e1678ab2889f111c22740038006240a468c00311a109e600182789247000c491472f80061cba23cc00308f12cfe0018b3e95bf000c56f4d3d800634f26b8c0031b59235600188d48dd3000c37445598006156267dc00319f5359e0018eb49743000c5d04d3f80063a4267cc0031d3933be0018d8499db000c6cf4cd7800638325f5c0031b05021e00180869787000c6b84ba780063602042c003010900fe001803e8113000c0444041800601025d2c0031af5010e001804292f7000c4bd4b93800633ba5c4c00317112d8e0018cec966b000c69f4b1d8006335a56ac00316c52b260018b349573000c5d2494b8006252a55bc003163923660018ba6901f000c55b47cd80062b523b8c003157101ae001806a8867000c3b843218bc2203c2f14033831605fc1ce402b800600cc01587e30082010c04488b70ee61da459f877d09aa0c84479803d128e23bc2a487cd0afa15ec21981810daa176c34f870111b223dc66788e28f9b000c019832111e623bc01e894700561da44788773003e22dc59f87e30082010c3e685810daa1c04471897f8e1635923e6c7e30aee03bc0c3881f0fe6393a219c003011200ac3b4877d09aa22dc59f8033010a35ec2be817b0bc2199a190c02b0ee62fac00f403391de000c01588b7102620645e1801f0c3e23dc30a88d90bca00cc6e889468067000c01f80430b4218cc61e402b8066007c3e6803d0056251a01ec003086500ae477802b0c2a236430f88f70c6a17940198cf88057000c019801f007e010c40d8821007a250419088d9159220a44bf88f70b4218e44a3855511de161c00187e3008200fc021802b090614ec47186770e0206cc0e087f30fea04f44734ac98066007c3e6cbeb11e50d4627984d28643000c40d8821007a) (ReplayFast.packedGroup 6 0x1f9464581ef07ce0c0c45b4083936626ac385808304262e2c04e80a1014601fc02e8ca31036210c4108471134e14ec2318b5f133e1694647817100b601642ce87e5191602e464983e681030c043f2407f80ba26cc4dd8093135e028404e88410146269c4c9853b19aa26dc03f809d134e19dc0e08dc1130501fe09c809d134e18fc5f68f01133d0176109805d08ea116400d809d134e266c05180a1136614ec0b8808100fe020c2518dab15d226bc04989bb15f21f9403f8059184a0c8257cc09d1042207409c884295d301fc0408083013a269c10989b30a76266c051805d08ea11642518dab003a05c402d874704da1f941cb8320894718e42f38670859b06e45f240a393662ba44d7874b013a269c5c289868143084c04e89a70102016c041805d17fe128c23a80a10e960b3457486d513661e044d787af0a7620ac731849517cd02865ff80a301422be439188350fb12be6109805d094611d45ff8463013a269c4d9853b15f226bc04989bb105636dc4c38f691305024e3a6809295f3128c0b8808100b6020c57c87b11e661d0c0fc88b7060609b257cc4a317fe05c438f86df1e66016c57c81ef041d128e5ff821302e2020402d8083003a116461b84a31e6620d441589b31376024c3a689af15321d1c3d8826d0e3e0bd410786de986f084c22b8bff013a269c04080830e960b3457489b3135e1ebc29d8be79c022f9a58fcc091b55128e00e8bff042605c4040805b01062c7c2518a990f621c7c3fe86df06e6083a251c09d134e2ffc58f89b30a76084c22b84630102020c3d78e0113561c2c25184ad0906267c6d18ca713052c7e05180a1163d302631c85eb0ce12ffe78489b697db05c404080830f621d0c628874097cf26ac38589b317c31e143dd4bdb808a0d641234213842602744d381710dba1d2c1668ae9136626bc29d89870e322f9c4d9422d83d61c02109c7070426267c60189b70e461c7c4d989871356120c04e89a70a761e243e084ab045a1bca574c74b0ed22f6a109c21318f626ca55ac2f3021a0d9c1a2430d821a0dac42742cd8e961dcc5ed42138b0a2ad465989b71d7e1c7c5f082130696266c4c38585013a269c040830d05e632241ac8be91326082c57482231dda26ec62d85fb065a339c64e42138e0e32cc4db871f0b0a2ad475f8be1013a269c4cd89ab130e14ec18682f306d232240228e9508d211945f481fd0416091c1218eed059a084c07c8bed024d2fa61798b1d1dfe00647764be1933616144c38083010201fc6a18f35013a269c18680d3173e01140e08127132603e41b68b5300a6263a5edc09313752e563918af6970b1c645f440938126266c04e8bfe8b7b03b42de42538762202a049c9870126094c61b89b684a7261c049825313561c1c4cb871913661ee44c98b95170a08aa5cac09d134e261c0b885b313060d640e08cdd130e265c4c18045027211c4788858084a71c4c4cb409397b6261c62185a5133e094c4d58c4908ee2e54238871f02e21bf43c18701042202744d38997190a260c022855f183a22dc0528c090c7e26cc3dc899303820d64550812b0ce6090c5f08092972b261c621825313561c7c0b88c4908ee1bf43c18997013a269c5ca8bdf136531264c38c4304a626ac4cb8c851306011462489b30952118c5cac1710e3e1b746428983010201fc04187b913262e543e287fd06d22a846a14b9586b205c438f86e103fa265c0228b950dfd31264c3809d134e265c6428d791305094e2d2899f013a269c4cb8c85130601142418db10b4a267c7968997190a260c09c809d134e0d640e08483008a04ac12984a89887261c621822b1356312466d89b2989302744d38997190a260c02281390a763a54255846318923afc4cf4c43930e265c7a187231366310c04e87ad134d3d0e04e89a7132e261c5c289b30a760db45f789929813027460489a6970b028c050808101063d0c4c9883515fa2e127a1caa106d2262a642c08100fe020c61a85b31a8632144d987231e862a844c94f43906a200a642c5b3132e02744d3853b17de264c1bb88010e3e32144d548b587a620821e2c8b507893d06076858091f709ac3a14093813a269c04988fb0bfe1804429887901b53cf62318e949b6336c44d94f3b803603c279ac35306193cce0b887e49e5318fc7134c51813a269c040807f010618cc31c8dab18a21772792c281050e107278bc4ef09d219e2628c4d118a1366e17988689ac718e42f3867298a301fc02c8c51003209ac0af4c518102016c45b815d04d90c6e22e849682471d8c40d409d932e31446cd898f1ac6048c1fb809d133620cc4d9831b13760eac4c382d110e610544c58f25186a260a6cdc171196d358e0918993106e26dc41c8cd5996626ca639c7b10e85314e00c815e824702744cd8d630b5e314204ec123013a16d4628409d813a264c6398d6298730efc618c6051019027604e8c39136d027e30184690ad1027604f81230b6a02742af813901461a7c3198cd506ea04f407c8c53186133561b7809f013a016409f813d017203d2656c36f1001314e644812298733c5c3f649038592240a427c3431b360d1a091c84f0146027c61c8c530d4618cc09189b3063626ec6b1854d195a265c5e489ab19aa202c7948f2d8f72264a629c55f1872358c4278585027216ea091c84f1872358c2c2855f0b76)))) (q (q (ReplayFast.packedGroup 6 0x2e9a7dcc2f50e861d9459a8c899cae32227dbc1ab034a0e827daca810be2299a62dc06700d20fba4a5c83918b50eb641883ad12953ece35b859d0b36149422f4791842a1e44376424b9072092a7d8c40708853ebe40783df0c36183c467840102b610f4220836b03ad3eb61f1877b10393a6617a8e989f572d845ce85e0986f1f541558c369eb301ac7ab8f589f532e2c2cc4fa78fc60cba7d2c2f905ee3e427d1c0ed1cf1217642e841a9b7b050c6de4fa185fe3e7e17e802a9af3275c5458d7914f13e7602083489f333e641d04f9b821a0dac1a34f9985660d227cbc57f177603c27cac6830cfe15ea7c9c0d3141621845194f918922010a7c7c3bb082d3dee2498409080e3dea7c6c6a70cae15227c5c40107353e262a486a69f0f3d341a442cb855e1f5213ec27d0596091a710c1bb1c413e1608885a09f07102412182f306ca101c23c83449ef700547bd47d78f4e1e9423c42978fae1f3c14b82dc9f03224c42f4f7f89a235fa7bec74d18553dee24884930026010a7bcc18303a93dde00b8013002a251a7b9c74d0f793db61108d3f0b413dae0c480f29ec73d8c0c48d8901e53d8e7b180f31ed301ac239857a9ec7019c0c08f629ecf0fb4033818303163d8e2a4869e9ebf35a409e4f5d841a3b64371469b9ad204ec09b869b0b6d335632a8cd49bd70ab416f40338a0620ac0198441087a06141bb806b05220e741cc8d0b033a0c0c30781608067140c14b806b02fe00cc1cd82ab06020b7c3b1826e97571e545d544e789ce37aa7adc36b16a53d66074832c8b9f17c42e74f5787b60f640354f538bba176c0ab84c900d53d462d285989a770f5469d48718d4e21c434e4f4b903a206c313892284e30a3c1384d71905635c27a4c81f10361de44914f4587462fd27a1c74b17bd3cd63f0837d0e653cce6f789fa84cf099c00a4f2d873e069c0b04f1d87960f240354f1390423c461eb83d500d53ae640f881b07ae2cfa74ec82d1d39382e37f8e0b0e0132e6200834085070a1c65c427d850609f202cc0591d713b6602c8ed89dc301647704e9d80b23a72719c0591c653b7602c8edc8007016400148d180b2234213cc05904f1248e02c89228e5f01643974b3f80b22cfa56fc05915bd34f602c8d3c9ae301646b848d580b22352374c0590dd1156602c855899f7016467d4d6780b2359a67ec05919f92e8602c8ba09a7f016469f4cef80b233ba676c05919d9335e02c8cd697d701645f54ba780b22e9a00ac0590029004e02c8012802f016400b4b9380b22e4a5c4c05917112d8e02c8b62966b016459a494f80b2253a56ac05915a92b2602c8ac89573016455c494b80b2252a55bc059156d236602c88d8901f016440747cd80b21f32568c05915a101ae02c806a886701642194e65873e0e640d38e649e1301641098013002e005402187029e03016430b861300d53bde0768ef1830a15f2720c36701da3902772c34f01913b7e35d86bd11e53ade02c80171e253a8e35086a509f6152272bc0591dbd390602c8aaf065e09e470fc2991c1b062c1f64df5853a0a6c1994de780b2005c78e4b5f80b20d143808b5f0dfd372e0bf8be69a8306bc6a04db1890214bc2554d8980b21874310806a9aff1d1c3a082b704d935ce02c80150026005c46f4d1b80b2186430d89231a7933e602c8e0d1035339e0c4832c99bb18fc5e44cd98a3e11742694cd580b21324035861102a21772659c1110691329e00d811497cf06945f34ca38302075264ec74d1405322e0d78c8a99271c7437f4c8b834e1772644c157073d2ffe0d78bfe990b1aac3984c7b9126081a62dc1d30d49065e2e785c9032e387a628c2db0889312602c87d10f9e0b6c2a28b63156e208a621c1ab0189145e28b8ef0987f002c4f94c3785160b7242ec1b910b930d62d48598984b088437f4c058f1e280a5ffc6531a852fc61b6834097db01943184be7817e057a23cc059002611e25f2cd23149617c4532412581a60d3c0924bb3830e0fc25cfc3a103e6088a5b7c059002a005c00988fe96bf06ac5684b1d8576084a57cc1130b35084e02c821283230c140c84053860a014a4d9c6c513651eae17f8bb28f531ea404787aa95d3034c602486185ce2182562c02717e126ee3b08ac4936f00e472b49b3897e3bda4d7c2e71ae526ae4948de6934f0d3c6e5499f869a3902185c7750615266e2948d7e8333026c0cc49978d8e3b924c9c5a31b11159e13d8566931f1aec6fa498b85663ada18dc51f0635261e0f68ea290971afc425498380b20054009801711c525ee02c80150026005c4a048b7817e346a190c0590026005c00a897a848701645b74213802a33e20b8ca551c3a298a09cc3cd103d028e2fd8bca80b301644cb40a18032082c58e409d8252247c12140938bf61534783407f818e2e7a02cc21300b226ec04e89a700fe17ec4cd847102e2337203fc0a1132601fc4c383590126260a03fc059137602744d380a113262f1c4c5880d16820e8c4c782f50126260c0e0807e81273c244db8059137602844c98bc713162d044c782f5101a0e8c1098463186a0dd44cd832d0107031c2b8407f9e1226dc4c58987008a04ac063805d86d20cb202cc059187e26dc3f48059187e33644db405b8c7217ac61e40598426017423880a3014202740b8805b00b201fc65188211036210c041871f0dbe) (q (ReplayFast.packedGroup 6 0x1854830865b204e1c940d79051205d41c6383871d202d41168359045101141be52a854d14c541861c89061003611641c9506da0ba309c799506b993241a65028ca11405419e1218704a0cb06240c58330a0c30e4427f85e520be182c2b9861520c2419436c90670016286450f8ca11435419e13c900ca0cb1c943839017998e405a830c39120be1b64383871d0e46182c83184ff04f24182831c00b143a36664ed89f31b322832830c60b0c2a15cc83085992091418624b808d0a3240ba82fcbb507213fb61798feca0bb283c6f789f8a0b737bc6a1505986ce40d282bcf7120ad354e13080150d8e354a82bc1ab034e021417f80c4a0a70ec41d589f4a0970314042502f881e20fc165c2bd059540364208b6a9aab0bf417f808887270e4c2f14c67811a069c5ce85e297ff167419d87e4872b1fa45298c2714c10e4e0bf81a702bd0e463838f6f17fe35543659015072a11c46458393201a022481787230e3e1ec43a1839116e50e4e2ee839316e50e5682581af1aaa2ffc36590151ede1c1c82783950a52005c633902ea097413c2ed50219cae0cc21cac745072a17826aad02108e23dbc6458bff0d96405436c84731aaa266c6b98707081e09e46a1902f07c2014a6aad01507e617742ed8d550282057c26788df02fa208447f840f04f22d3c6a14c678e46319a810cbff0d9640547b7904b035e266c00b9020a0972ffc3658f6f093e40826aacd5500254086827847500d235fa5ffcbff0d9640847d5502f8026241a806c0130a423c627f3c6cb196d3c5655d90370bb52ffe78a8fe71e2a403436c8f6f17fe11cc825871f080e09e41f090090b4a40c4817504b97fe3c54829904aa0ab260c7bb801f11e23594477504b8db211cc13c905498ef0be463b427985e60d9413c832aa08f28fc4f58a7b14ba411c4e8503f9fee153481f503b901a17ec5278d2514a140e632890489f871d345c24bff9e2a101c80686d91ede3f0c391871f044640e481d904b17fe4022825c36d15ce0bcc1958be9206a108c0978dbea077101c328865b16de3e0c81d4fc39e2a40342318707209641447e1905320a92ffe3298bff1bde35ca82ac707202d0c863d78320a0a71c1c78a904b201a414438e90489f873e0c32987e91f85414620387070cb6004c3f48eb6a09f13cc22c8474891b166c246859897c32f847e2504b9ede40e63659038a05b2f9c2ef50178fd2404a78ad00d0d96103c0478b9d1e2a20842f0817d05aa057a800ca1d140e0b9c1c14f15a01a103c7b786cb1e2a11c416a80869e2b40b4319900d081e0ae436c83f308c63c54391871f202e412c800904d943e37bc5045001a09a3ccc2a68fd10b0e400c80084831bde2832799cf331421412e573836905e603e481a832b018e0e8c8258a5514c629146278a80a097412c826458f94be3f2c2c7504d949e283c511900f14a1412e2b68c2f10163fdc81fc74d14b9405e15c8651202e2b9c81e4f15a01a103c15c82bd011e1b2c383904b1e2a40ac382903e9e2b412c816900d081e0abc15e808f0ca2409c41f87d50ca21c1c0058f151416392c50e504ba05a403420782af05720af404786d90d961c1c3f8902b0e0a41263f49042a08f120c7b247f18ca22ad4813883f0faa1fc41798eff06891fc61f9870706961fc2816d00d205a103a821ca85148629842148a7e8fe31fc4821504594321d3450d5043946229dc4f78a89151e2752820ca25144228ac4bf8a2ea01b02345ce900c9de70b9c779503f8fd2294c50e8a8514c229fc50382e7203540f6802903ba07637bc50c8a0d142e286c6708a14a077281450089f713fe338450150398fca17742ed80c3206f2e7422c8088a06b0bcc19750338b4640ba602cc05140140c632d801700262e92817c59b0b3211e4246c111091a010a816c08f173a176a815c457092940a6543878f1501409e27c8546a04b0f344105023989e2982810c3930fc92e6e1798b9aa03f0b9c6dc501d81222082805c0bb2015406e2a68af49f87294c5468a610a9a3f0a80bc08b011e405c2c98664a033019c03483ec97c31fa45448a7f14862a1453b853b0e9a2f822c8c5910929405e203833710821ffa132c26503f5405615e82b50e85404e4f78a1d008e281a808c8390fa9403e3a68512a01b06bc0d385dea01705ec0af50098e0e002c5068a11142e10a450c5007a0062812802c00b143d2d3e1738b4ea00728044fd8a0312fe27da800c9e9142e28ac4398a009fff0b443c28f729ffb04ec09e818101e93fee35586ec9ff3286c5178a0514ea01cc4e94ff794a2153452f4ff5949e1aac5264ff3941a284450b8ff19fd22f227f7cbd514993fb67ab8feb86ca0caa7f4ca110a9a283a7f3c8210846206a214c483163102063618080884b10a421287d49fcb0dc45574efd9dfa2a127f1cd910fe13f565228fd515153f86531863f14f13f7e538863f14b53f7652f863f14e93f6e36187e49fb32f543798a3f090629727ebc9e9151e273a7eaca63150e25fc5404fd394be3f467e585869f9f29f45ea8a829f9b29145318bc915013f2e53e848314813f265438bd515013f1e35e80809f8b1fa45464fc394a63ef453b4fc194c218fc53b4fbf9042206c1e688429f7b17ec2b44f1593fe28245028a031e2a27e27ddc3d700d5377627c8474909737743c487871096238a5d3c06b0992) (ReplayFast.packedGroup 6 0x118c383909d227e1fc42f283948fe30e3c04885d308b642740088017034644e455586330bca0cec38385791e021854131828f05160a34725883b08822f84199834b0fd61fc2725c38f0122174c22d909d0022005c30a8aab1e020a34145828f04c644fc2bc81a315321e0c31985e506761c1c3e5879b08822f8485c833297c343ac5468a091c9628ca1c7c091067643ec27f84750baa4184780860b05c62274181913085c70c0412f83a0812344bc00d845908b6024417185da812320842f082290fca0e3c048458f9fee163a171cfe7202e44bc22c845b005a2f8419d9141011e022c23882e30cca1b6438f8ccb06d24362665c71f20790b8e8a0845b08b2007400d846f011e152432887070e3e40743d485e11996019413982e3057e08447e790c5198237bc801501d8bc220dc665901d02f21fe43535141a27244f489fc65b0cba005a89ec01d0e3e088c6cd9008a27714a43d751398ca6195400b5041a08228b2887d10f14e544a61cc82ab087940e612e806aa03b34b46654bf185f62fc280bc72317c32f8489784590bb52f86897845900363f9c5f085e1045240725f0d12f08b23f9c22d802d06761c1c89490170e0e40e45f0512988e2007400d84590bc2332c032827302f208a404887070e3a44a400b87c72092438c65ec7e9143a2a345298a31197a29da3e3c2d9088210ec3e382bf066a412a89bca03149e28b4539812513a144d628d85290fa900b6114802d213a005a899ca7b147e297483f8b74a2632e945e14c1198221d1a897cfe721f51cfe3f185d90e7d343e1808d0e871b0c0c1c68c73810e31ca896c2fb16e544ae0c380c4a22b0c0488a51298c66196c71e5127807e01041a58346a24b38fc470512386022dca890c6bf196d447e3c387bc86430c04190511d947e33745394321810e02240428320a2371e1c61551199072353a879d0f314a1445e1dd8d24907b2a0c516883d13d5445613583a0a2270bd41e38fe4a2230b443c38f72a21f17ec527510d82b6442e32a85dea21341fc8848fd517aa349453e5109947e29ec52e84830de509961328014a20f265c04491058e8242743d850bda17a04526bac08f1ae9440e1108340a203428477650ffa11e3eac5ce90fd811a402a87dc9070d961c8c87d90b49fff276c50b8a1b14163ffc50c50fb8d96330287cc5b5161543de66687e4a1eb427c52650a3a146298a879ca8b0bf629d284fd09f150143c6198832b06ea03ca666c5e104523332877cb41146136660058d98a1db0bfc04350eb901a414c4f98bc7141542a682990a913e543a66688fd4a1cf042423c4cd1901a2024668874d14362d0451750e599ba2882871c6510bb543861ee800a9f433e843f250df85ce0e0286eca85163229fa86dca19150e29cc51689eb192a274286cc2f31c062fa2096c341025a0d2286bca0d07ee288285fc5b11df5408e85f8e3d9c7a1fa4521902314a543561098479068d434e2cd90d18a4a125a867c0c70661433650d8def1409432e50c8def1405432605f803e993b327450250c780162852862ca1917aa285a861ca1f142a17ec50750c1942e0fdc51550bd835a42f285fc7e91f8142f60d285dea1770e8c69250b986961fac5218a7f19362982016c4cf0059241e36587070fca0bf417f89068023133c00850b7852a0fba85ac7e505fa0bfc46f8def11d942ce26786530bb542c61c08195029542be5388b75147542b63e082810f7542ae515883d13d1096e1c383830552096a854c3bb141534b60be8d2ca14f2934852ca47179228d26d7cdaf1349428e52c85fb148d428605c803ea13f17ec538509d8e820adc3a3509b94c629545048b4513ad42662918b9ca12f0ec41c350958b3a02e45d250938d8e099c3a1509180163f8c50e508f8bb606a42f0508d86860d0401f821b08f106a60d4900aa1171e8c16c9010a11308841a45087943e0fdc519508588b632da841d08320ff41fc3c4878714f5420e3e08a7d2103290452f8d35150541fe53e878f150541f61b9832ca0f71d34517507984c61d1a836c7e91ae5417e3c3905b8e9a2f7a82bca5d0c7e29ca633c1af18cd412e36587e486773f9c19d50318fc61b1c8255021802a40c26b9ca85151232845464d5585ea40826a9d01504c60e4e3a18747099e1ec21c8c80f07aa359a19dc39109fe1b2c36c833b202a0e4c6b986090af23c04391901520ae33043f28d531aaa0bfc82d88de872700741c9899b035e005a6b9c39120be182c6b950638ba61d0429487b0a0c315cc5da4d738d9633048314bff801635ca212ca1d1932281a1c9c01b09a20e4a19dc6cb0722179423190610676115c23884250e462ffc83c867f0cf62dac83650798e3e33048044ab990562ae25ffc723035e18cc2f283f30cb6194400b8bff0b5a330420390779ff241d60059071942a30f45064425a0e21094813c7072091109619d9061035e0e4431986d90bca1c1c32d8651002e409c15a82af084a203c14f8817059641ce3f487f194862a2461e8a76884b4184328906307220cec23884ff20c21944318818b031206bc32d8017055e0af4813824320e21b6419987f1084a1c92828c61100d540be51b8a5914ba296c6708a5e867741841c886d90d96417c30585790ae640bc38f833b20120da481a433b8cb61f9424b833b0b3940be3839071209241c41c8905f0c16))) (q (q (ReplayFast.packedGroup 6 0x25ce0748332925f1ab43754393925e418c10d839291e740dc7808b78801b3b7c3b086b9208e067400686e3041a082c6bf84d1180632bc479442599ee2712113c0ef1eb100368238edf0ec21ed40ce870718062a345218a1d0016281c50e82e7076227bc53f86b90e4e06440068a6109062af44b98a07143a0b9c1d889b5126a1bcc1138317084a066c405817509de367a55ecabd15c1003600689d506a614d41898a53018e38c2831c1f3125d41561d890de9f8b0d541af89be92e71e0c4b98742837706ec5594edf8e0e3f1482a90471806290c50e8a7f150a27bc4da89350e0e4184660834b06ca0d9c76f8a3113aa02941d583f721ba2f5420b848108fa06d44db506185e6330435d86bd0d9a44047d3419d8daa067282ac707208e418482a87e913de281c50e819100160ec482186510bba05048005055a0aa418654689f11c7e282282ac5e50fd21092828cf1d1f1541261e482910731411e19d86c9196d3e2e17d8f8aa06f3c042ee5027948a408e51a85fb14754076522848314c50e461c8881aa02f10342058014927f0c0c49f5003916a08344074fe789a211843a08f858a4e44127accf010b013ade2ee85db02ae13140354ea38bca2032654ca8719062a2a2ecc15d157622741cd85e31e0238f40c584f50c610cee392833b0d7236a46b9809119521764725815b035e445457881af0dc60b864ab82e1041d1766654833b0d7202443838af10bb139b61b88f588bb31ae46d48d7312e62aac3a385d91cda06bc17d83a09cdb005400991251a8532a619d8091180632a435c8d731b52392c371815b0d72255c55587471cda13247a989571cda083c035830103160e7a736c29904120e7c18188f29c97004c75b4da98f3e36a271ec60d20a1252e2d5894a9bc7005c23c8de29ae7133c3ce874099973d1c1d0433b8676409a619c3c118650cee383833b0cb619743f48a7f150a2f5410882fb196e3b7c659840b00250cee19d90268b7b15ec2de8580997b08346aa433b996e1aec35e833b18d33e145914bed8996005a5e1c06917d92e8653f8a53148629847e08c4e964709d42d049bb98d20e7c15a826e8f93051c03547c79dbe1f922c7c29907e10e5618d85e302ba0c8219dc31b16aa010a190c275196d0b8614c839c84eb1aec35e803e8123067438f809081eb14ec51b409181ea024419d86cb04ea3c0423890fb05c2175c5d082630f8d0b860488275033a11c487d86cb1e021c7407a85e320f20574190904a84eb1b2c07a809109fe17942318707209e11d400d84570bc605fc65b8be702be2c8c1ca426594620eec503419d8122067430782651fce43ec07a84570f92186c22c85e317ce168427f87230b1e006c0af808b05c20074046880f0db21b2c19d8463220a09d414f8923200e213c1b7800b20ba28445a289c0833b024427f80f504ca1b647f390fb08b21f24391801d00361b2c19d85e302fe2f9c0af806b0c620234045819d220a088c13a89bb106e3a8c3fc843f052a110a4ddc2e1053e2b9c1f447c981221f2430782650e0e408c0488fe721f611643e4861b01ea178c5f384570b411f267f390fb08b203d42f1801b012205fc0af808d0d96179438387c9220a41b23e4cfe721f6116407a85e3003602440bf815f033a099427f806b08ae1b642f2833b0e0e2f0c4dd8a9915561f2414784411f8a1fa45f0d0ef14392f0e2f1904902fe2f9c2d04907949614ec51a438d9faa2034404906905c60eec83d42e394062f1c51642658122182c1c686151e0215cc07a84ff06761c1c36586d908e2152c87d82e30f522e840ae85d702b62f0c24c89070a56021c12e830104ca0e6410883a322112f0e5e183012095241e3d484990a56005482a438d8e46241a171d07904c6175c26782e3113a0e341ce4bc3808600fc2cf4ba18bc60b8c44e8303206d241e2388906922f31341cc47c79e021d1c2eb8bc2871f0b6c78e829e84e70a3c3a340f597c203d432e865b0ca209cc1c780910baa174c31984ff0bca0cec23a86cb0e3e412c00b91051742203c3e38cc1122d2e8617d8cc119952b1e78e839c8fe328345078c4f142d163e4158ba081eb02443f8860f101e2b1c22d801d003635d430a861b071e09cc31984ff0bca118c36c871f20c635a465e827515722d24170829f124603d46b9836f026e03e483a858e9ae74104383907f20ee411c86090d707ee34d45084cbd81221fc440785d506762f0e17d889c958f02442ea833b158d1fc61c782730122174c27f833b0d961c7c3f88d771aea1d045e18475210a44f25e1c0910baa0cec2388f01158f43ec171889d06062f0a3f8c2730e3e1b2c1c780910ba613fc2f2860b0cf6194c33f8475220a421457f90e8871f1c8c139c09104e60e3c30786330bca1fc248bc00b20e243323f8c70720e50e3e3f8809104e6203c1c78e3d227e0a8413b860f17c218cc2f287070e3a2364601893512f226d453b8a8514a629fc5218a310d5612947368d81122e19ca3e3c3d5158d09ce5f087f1071e024427f85e51c9618c40c4818b04e61c1c22d86d9196e1f1c199834b0fd635ca3e3d0cd209a328486542739c9638f43f8838f227e024427f8be10c62062c0c2806508b6007419d8707196e09cc3e38cbc9c7b2f8431987070e3a38f2725c70708c602442f28651072a2f86238838e8fe30e3c22d80910ba6) (ReplayFast.packedGroup 6 0x7f419e8e9715be0744699c43f088a101c16f48a585ce28343c4848319e914b650d8a5113da22944e94393801a0db40ce8707140a3b3c4fb89fb0906320c865833d0e961db456f8e3d03a214b4699433d8d721b8c7f3839312ae1d1c3a184cf0f62101c19e90ed06811fc60058f33142a18fc3f84acd8f122a2a434ca1f14f2275c5198a090cc3421c039448d8d7a19821f6c19d15be46920afc48d001a0da4179819d044e1b247aa8f0100d63afc3e3857b0fe616cc0af83ed0656082c776803f098a42f20afc2f306d23d54780857b0b661f1c75f822700d614dc10586e309ee057a29bc2f306d23bb429b81148d931b343648e308a6f0bcc0458409044621a2265c60b0b5e15ea246d19f159a2a1c355919915161e2400689f10a6e0674383836905e63b5c8c789d701421b341068eed022223fc2468a790dd611dc2658a33210e2a3a566c00d0a6e46641b482f31dae463c050820d1dda0444566848d9dae0bcc1b48d610b5212347b38f6306592b368cc919f20fe00341b48707207e2b3451f902319412b363839199001a467c1b4853720fe40fc1798ed701423bb4088803f231e0834366819d1e621d3440588090746179419680f302f6177c18d84cb19c22b32798ced70e0e28644f5910f14e627445a08e39008a28b479884cb85e60da42cc84610fe6132c2628f8300d63d5c8a7843ea07f0bcc50d8a83126225d44d88a5113da43cc8c58a748a6f467c8cc8fd5233e00340ce91990e0e170483f90810a6e28d45068a37147e15343558f358e9a3cd229bcfd1210241fc1b4903f2326284448e8961148e278c52e86ab1e6a154c2a88b19175a32fc29b884d0902233425d51938906464c6418a18a327120c289919301f225fc0178a4ea3270bcc1b48eed2356028487c8a2ca07f0bcc3a5874d1c62293c52e820b207e120c8b5d1931dd9420683f9080a26702847764fd19fa245ac89951ab95ce0844126516ba2d63282899d13314ba1f6c88e4fd194be3fdc7ee8fd0a3530bdc05051a7a04620228d2c6b90dc63f9c106820b1afe133c8d28caf010d46963d89166a347292c52391a18c7e326a8cfc6b91981463e1b4918ea33b464c5a1519b93c230ac511501585e60e4c5738869035640542074acd93ce28a45668c2aa3331c8c00651978b4a09e28cac5b51b7d2c9e2da8b26a32703e42c54225844a278a8c8c2f31f0642326e5c00b218643aa13ccdcb0b35057e6e082790c26177c85e815f034e2d0a8c7ced717d146366278a62a3172ff440683a3065a031c3a98bfd0eaa2a9442d856b175a39d28c4c63f189d461e2d48b651b97166418d8dcaa30b1e3c527518385260a6422051578efa455a6e5c5db1b96178a6dccdb914c146063bf82090dc545fe407881322fb0834371517b8a4613525a8c581044e2cfc5a88820a2f32cfc41086e305320f9a8bbca73038227428bac08d0036132c0af85e2a2e70a640be806aa08f127c5e19046a2e3411c3b68e9722df0a34555504789a2127c8238f7ea2db328453d516ba1e6409c85190f512fe443a8b3c6b922cd32fe3558cbe9ae71ae46b950ef949a427c8774e4185e639028b4c6b9202a459e3a189870dc544be4d4912f1329443e8878a869fe328447f88a0ca2cb07443515163a0a6202a8b0ca81189e2952016c6c509a200b28afc7430fc60e82113c065044d310e47f8c4311be2d044a04107820e00fa8aed08f0b01216642c88bea2b7098c49f5159835a19928abc619103545562648f10a2a710cc4104d4782ae351c644515185e6376c55a8e030cb619741214d1b9a3633e26facdf51e0114b629687ba9c7738ec559514f8302060c196514d815a03628a5c76521d14526180839ea28f0ad41cd486f802e21ba8a2c89b1119450e1fb8ef2a2833c644a1513d942a0b9c4ff5131946e18fc51d512f813602544ce8483095544961298a1ca2130c6c2d050fb9012094c8615093a12600527bfc01d0d8a3dfa849c79f2125257e36284d112bd43be50b8b41145543a626489969887250c2fd88f68bb30c0c2ec8c430025322617a8c8900d5437e5e389f89f5f203c16d8faea1bb227481b50d7932e343c2648f1ca18b0c0c2ec47978f2e121c37550b9881a102c72550919e023d4a83ac2f51cae41d2842c0970132106a6f3c0131bcd3eee83a8d3b1f7541ee491882092ef18144bb507587360e640ab907492c71b144b150778c82190c54d8ab10c020efc406507584c601aa378c03b00721bc2839c80f1ea530c61e18c3082ef18140bb880ca0e3278c31f89e6a0db229c4615061879a208a821c17903a93cd679a8d249ebb3e0c1a14f5580d23d721aec35b06ba26f246cc25314091f1e073858086770cec106880f1e710cee14c87690d72082c49184c91afd0036006872484fb19542ee400d801a06743b9833b20e209f435c86e3041a082c4078d7f1e721324491427d980609f226ec63f144909f6838800d20da1dcc19d88d90e0e24d44bc89b514fe28744f78a4314622a1453b904307ee1e3c86e8bd5175a11f410882f320c2137455a87c7069618cc4ea80a5008a2fd40e0884d04fa0ea47aa885ea0e300348368773067623643839090a0db1dcc3078ea6a0c71814301885aa08f178c0bf8ade9dbf041401f4e3185e61b8c19786bb0d7a440226eccc109ba31a2006c00d0e492af636b876b1db1)) (q (ReplayFast.packedGroup 6 0x28bc1fb8ff89d971b7c3728ddd8d7611d267dc0f31bba33ea708c3770b71377607980a10c32186c4078d67167e0a6446a86e50d762ed2688c0f3104e34443078c1910363cc456a4869904e359c3b9886910361aec4078299052a32d46ee87d89b9728447b189f29a2303cc41380a11a22209c67d4d118c32186c4078ad5103a0a5461fcecb0fb121a68ab877311a9118638686f288ab044413a87e481e711548c380f2867b282c55089f281e703cc1b680f306d2372c802417b987e014c7088a0e81e7115405088010ffa0cf476e8869106a408c0798a8115162914543870b05e646ac8c78de10b2a00fc106827502f61b74688846081e702843fe8869106a408c07990f51a0745b453e40f388aa02843fe8869106a408c19e8edd100216b42c28d03176229d453982f30e1646ac8c78de1041a09d46508d250bca0e8c1968fe701e6177c033904f0f021b72811d19f0679340e22a80a10ffa21a441a833d1dba41fc179918f1dda339c6f0820d007e09d481f8d030bf6328471c87bb0e961b740bdd04f08de3d5c035832d02f606242ef4d039a0628d2673cce70e261c2c4f64ce794822fce38689de90d3028422a833d100216b4179902319cd0cf605087fd10d220d419e486988aa028440085ad17e621a4708d047142a42f44e64bf388aa028440085ad14aa283c5258a2313f2271c82985c383820d3c5f94455814211542e18e11205f20dc5954e119ece170c70891ad233e40ba8d6c0a108aa170c708919706e6468c5388a7514761c2c8cf8fd0a34715342fd8f070d52466e3f09199989a2afa8cbca4d231729448c58a349dbb082c76e518b8f121c2c8d14e118142115457b85c28fe313fc36e45378a6e27fa2e1c45501422c1c41b87b90fe1162e61e8a3c88ab02842c58e1108aa28cc50f8a09074a0b9c52a858b014232b42e189f088ab162c05084551c230da417990b5195a2004811868f0bb911562c580a11c2232b48c584551382283c50589f3069e0eec8cb86b91d87034c5a28ec30631465e50d8d25143111567088455201f37bc4fa44558142162c656918b1c22403c35c82d51bde280450289f9121225344c489bf0a9a144c5a0874b0eae1d642f286050dba1b7c42d849f08c623b42b681db03da032c4228747090a1ab42578454995b16d4656500f9bde28148078a02a32729ec8078a7ca0871a8c82185dea103274c4e88f7d137938462c580a1106636843fe834b227a462c7089080a317291c5088a2513f6269c4e44e119c2228845168f2113b938467088a0d1432276c790c4830e262c62708d0531e42384289ec6b90ec21b7436f904f110d3c862a69053227a3c844fb8a0313b230143898d34a27b26fc173913c9c2328d44fc89c713c2120c3898045163212a45678a4f08c607f470851738b6a1fea89ecaf513a143e614987d88b17162c7b3ca811ece2952813c74b0f753d563c187c08b17409c0508dcb0b16381642090b48b17162c621ca15142218fc7f9458b8142372c8b885c106d20bcc40085b9022e37e46218925134a29645148a3b14e6153424190f90a262d0417787530eaa1814627858b10a6193c7024c438bf6310c71acb411449310e2fd80a101261aec35e880d227a310a6fcca4b148e288c51a83ab07ee18fc66e87df1eaa2a9471a819b1bf145c635c87610dba1b7c827820d041635fa89ec3a301be0cb287ccaf514e543ce1058ad2a1df413c876d09d130e1d1a673cce70bb942f689e9053145224ac4ff4ec383fa3b0a85dc5e50ad1200e41b85b5100542d61b487fc9e430b9c4954e0d83363c82673c5e3178613d47068ce70c61420650b8a4d145628044d389cea08f17ec8755027a1de2a02811cfe7065a0cbc80c91729fff0a640354df99232266442d88851446428c31f83f72146409c85384830fbe37e42c64fe7817605ec0794abf85ca1f7c55f49a785ce269a7e6ca09168227d255fcabf06593d567aa8a0e9ecf298c7f08c4f148901ce519807314113d8e5e689c09eab29545a08a229e67140c27d87d89c633f847e640a1801a028471888290c1e306440d8b3f1e6305f42ee4e31814234340064de182223bb2686cab90e461c1c64190cd0a5a33d63c4800b13b6283450a8e871415337e6b391571245320e0ce80ae914b43040394537a31227da296c00b142d0fb64138fad101e3d22057c3690d923302050c00d014202bc50b819d09960fb40298a0087db003405780a1033a132c5388de123322a0453e870707da29ec83f8cde87db0674050822723320fb2050c0af014228048cc80af1bde285a050d199015e2a0453e800d0e0e467c53d907f0e9a14b44f48c2b145643e46b0837305e602847768537017242ec196452d95021d343838a710f760e4e29d8a3c82bf34348cd40af801a02bc8cb815f015e00348cc9187067b30fc029903d0d72411c3f282fd05fe237a057c00d033a057c8cc80af0996402435c9171216902be0af9199209a46640af87f1033a0cf4383905d219a3ccc0578def1ffe276c5068a0b0f121ae41a683bb16ea30ac3a586e303fa0c42057c54d13e63b3c4ec89f513ee24244a6898920a60fdc2898b41090633d43ac87570c0a1f8442f858b175a1ab41c180af10990cf60068393106e4654296836d033a1c1c82e8f33114a37bc4ed8a0d1382120c06983530a6a320c18a83a31432) (ReplayFast.packedGroup 6 0xbec5cf8348974343d45e3498795ea0b8a318c08b02b617742f184f51ab22f0c318839f0312176449984d5003a09ba499c4d104d602121f6c373106e2b641798f8306821a1449990d4858702fc3198ff30a6e261c1f68a2b1502144c3a582c323261ae480a49879052337a1f6c0bf0ca618cc1f686ab05862e844c38c4f233e29725d0c7db21490fb605f86530c660b0c8c78987189e28945318a5f0756144c692874b07da29724c3ca41148a28841d585131a4a1d2c51f83eda34a1ae48279104858720cc39190b4802300445d041718d720b0a008cf8907da05c43548ab90a6e00445388a4d14b6427c540803117fa118c3a586dd0e464694681401187da3e240b88ab9017e18cc008827f14c500467c483ed02e230a405f8d77157235d435587db0d5231048518a5d10121d2c008910522ce2a643a184c9130e1822620d197017e18cc6208c4f1475310605f8d771aea18cc5e4911d0126469c0ce874b22cd30a67c483ed02e214dc61486ab15721f6c35487231882428c7834c418e4645c488e4c2998823fd229bc0bf0c6614dc500417182e2293452d8a171402153455c8a810f7229f48cf8a7b20fe3cd20b8cc2915722e546868a7915162b340b880f915ce0844376870d13e1343617980bf1aee2ae46ba8373232e343452c8a5f21462ff44068ca10e960e8c52e832b0d7245fa686d197157202fc319854d1c4a38d41b991a2985302fc319853793f627e42a68e1887db02fc7c48c2907da1f6c05f86330a6e3fe2620c72322e114de1f686ab017e3e246208d7519c637e47e68d0d04f23fd452e853714e53f3642090b51c6b1c1c8cf8fd11fa937e64fc8fcd140634346214c41817e35d46718c410e460da46cd8edd044531064fc88691f990fb605f8f8907da30a65388a4d14b628046ba8ce30a6f30a470e43ed87da02fc3198ff287db02fc7c48df907da35d4671853713f6297c6cd878904221bb43858a368a6f02fc6ba8ce30a6e2d0c07c8c4099bb27fc66e89f687db02fc71a83ed001538d66ba8ce30c663f345a180f91c6a05c453c4e35968603e46178e349f9b27fc50485fb1f9937e67c489f91bf20fb48c54df98b8237e452a4f89a062060c5298a7f143a44a432a86531c9600347c490090d562a146f7883905b21d843cf87d09f13060c0068a1d14a629842a68a7f1b4a1aac35686af150a310c51883f7074a0b9c4bc89b5126a2a342898b4109de18140cd9096830740c431991291fe2060c7f94e0d8c1e20a43b4881a8307060c495c7b91bdd060e3ee86530c660c14706860f1052306440d83a3053a33941f3818310d2407c5268a2b1256273c2da8f88a03f20a43ed86ab203e152435385b523221da48b6501f8ed23fd2706c7dd0ca6195433485c11c1a407c49489a9130628ac54082a121822d0428986030c0a066c82a88631146159a80fc5c10c6619a470683050d56407c6f7516d979228fa80fc723227a29746278a3e9fe345b481886331fe240c4894865323022ae4414860f1036207c14e83a3060a33941f3818310d2463c2a486a70b6a407c8c8c2e7144a24ac4e4518f948e29443c48cbb146946068948def0f7246028c3c7b920b9460617386690b82383480f899d123a25845128a6316820fdc1d286030c0a1f842a985510ac6066c1c0831710be077c4264e0d85ce288c4cc891914aa0e945a083f70a2613bc706427f8fb609fa7fccff9142145fe4c38742a2db296c526854d1b4a285a89bc013002e44da8a8c013002e00544775137802a250a3c2c785149d44a6818863300a63fca87fc2950fa921a639188689c6b20148518e34a06302fc0508a7f206243fc1829012a1ff1aac54283052279425e42d885f108a224c0668313062e0d3410243f587ea3bca818c0bf14a6402450e40d581aa17f42b55009a03e2982768c71f201137861d98ed08ab320a42ac4dcf80323782364c6cb0d912d4684b8b50806700cc6af4cb38d8a40c22e7c54f0b9d2a8e17f8cb287a30f445514cd799fa335a5dfc82d1f5a2d8c7a443ad90620eb45df8ab69a8f351c03545d982ba1762057ccc7015d15662d78558890f121c6e74de185fe3782364c6b70d9142f61b291909377100c894481985ea26ea019c8190065220e17a8882808f0c140235097a2fe337a1c7c069071d414e2bc90fe8f231aac3c84c499072312281fc36722a1408e1739096983f1b0c60f4aa385e62a8a752c42d1d4934fe1108d3e97d71b1c5f54f638d7a4602798c6150af52e6e1b28b9a8b2314942c84ee98af23ba2185c6b706150d4622c835080b30a7402c4b13962611aa765c097013210726b9c7691d8134460dc867299f71dcc40d4cf58ec235ca079c0a904b502fe07980bf0142310e35c87690dba229687786de86773cc450d42798d721da419d86de817f02fc45285ad04f1229605f80a106de22941798edd1dda041413a8cc0914b33ec0798829188502fe67a80f319f620a44158d111d9617742ed84af221203e45f380bf02fa09d44108cc10e96229450b9023143522967988f63204629c451588a51401408e65f91369ec7273c65f89d09d9703cc67d882901423b2c621cf6318853fe65e48a0c9d970da47654f6399f603cc414800a9d9716e44004cf599ea33ec0798813101e1864050820d1d9533d667d80f3105220ac68890cd0016285c6738cf49e63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x350c4c388ec9883275c50481c11823034c0954c058d7237e43b0904f1b5230442f185e1227e2ed25fbca71145643047eb4b3d86ea2ca2556cb3d1479239e5568a2c8677239c05f801117ee16b42c98c0506760bcc1b49132980b00445fb85ad11ce02fc319919f18092fde6b48bf71082239c05f863300222dac67f8c0497ef2fdc00888e7017e197432d8c410b5a164c19d8c8399ba2b9a620cd6917ee239c0088cff06760da4641880086773104863833b20fe267c0058d03941a3a1c4ed4cffa07e04341b78dcf1ff933761218b429883002c5054bf791ce2fdc0084c058676002c50a8a0b141a2cf44e04bf7817e196c8cf86b90ed2310c3f29105033a0bf42e986e30ee20a6479c499f99ce29f44f487191479239e17d801117ee16b48968cb70d761af4473815d022203147768369133e062407b4bf7802232dc5f9c6bb0d7a3ecc0888ba497e307041ac8ba1808a04a2574ca2b17aa28b2556ca73150628fc59e89d09353196c32e9020933f057455d8f190cb6164c26a80c500ce03da473c8f7003e25040448087010a239c4778de3038214ec3198676930f05744408111081603141cd818701ed162e2c58a7c92d7090c1a248b9807e01041a248818b5a3b5c0868cb70cb6117c2ce40238a7631b2008c8b900462ae485187e700221ee455c8a6314be22046508a5c925f20d45834929899e178245cc023117220d439187fd1c221fea462cbc10fb122e645c802315721f9c0088929118a294452789e10e1a2f54108840117e124a653e8a7b150243d465048c580462ae43f3801108020db45a980f9185e18cc862832091731f9c00888810045220e63285e091031ae420082fb06da35bc16a8b53068200fc68c90d707962b7a432c2f50d8e09ac4328fb90f3a00540ad839f2296395a432c79f04d23ee223fc3d308fe456c020803f15cd11fe40788b50ede351a081c06700ca1e02011c02308fe040a42bc065041a1f32336c2f51cae3b84196820d1fce2062335c4f308de13fc8a0447f8e461f9c0088369100216e439183691dba32dc17a88651dd9040e3f380110046040c420847e8c631d34386911a89171aac65d447f990642d21c9c37505930bd472b8ee1065a0834074806a8207040c1e982f506d2320c76e832b20062cfc0ab888282071ae43b4900301eb1b8c04886de8047008c4fd8a2501ea298c8518bc681eb008c4348a5f0fce004452d885713f6289452c80f50726297408182c9146e1c2c73e4103948e28944348a5f1c52190432182fb12c2267443588811bf6040c09289c906de28dc3858bd504220d14226c10506410e4e17d86b90ed235bc1c98d031aa6203a07ac86914be296452d8a4712c2267448e87e7002217942fc85fd0726297407a86430c8219ac3368903089a2a6c1fc87bf17ee1062226c66b133a247472187510f7d03d648e899d12c2291c52c85fd0bf211fc07a8a370e16113207ac1b901ea19da23fca370d561c2c252439385f61ae43b48d6f1e720b548aa9106804734340118a0114561f9c008839308fe1e0c434907f0d721da43a087430992098c4078f12872729c41c9847f97422a021c9c86914fa18fc6c089a912da24a42a682fb16e629ec2c38d8308fe0e4c481848b07f218c46138dfb187a2304227885985d2369a318c6310bca105420d83a30cde2ce44104631869a27a21c9c1b9072619da23fc47f1479122e2a685871b0226a44b689291356240c4358751110223143df8ae90a7615b4227848a80471f9c008802310ae21643c187891d061e3c7648a7514e61d8467a86df1b521d043a1886f051a056c4998ba7060618c46a081ad225521663f380110046215c686885914661e3c75e8a2d0d72024a42ccd0d004621642fd854d1cde301476786b90e463c1a42cc7e70022008c42b8783159a1c8c8148cff1bf21d844b548578f0621a483f86b90ed21d043a1904f04c609ac3b84851913a09ba226c53b0899139e17d8340889b240c3e040239a1a008c514854d21c9008e686854d19ba214401180498e162fca011cd0d0a9a008c4928969134a279c1a68a3b0906313c5ba8ed509ce1bcc32787dd042a267c71d40239a1a21448c480490a9a34dc5a580d5048e277c42c912f069a0b445d685f9089a008c556856c848f1214497402390ae216c0118203048d1136226846b130e22fc175899f00ad21664ef8bad0a9a34dc5a585691bf6113445c40498a9a34dc5a580d3069e07045e68125168a04ac2fc80fb089a46240248bad1b4d0126024885908d522e642288b916252cde81386dc930f369c5d689de889b121422686ea90cb041413a48519a1a15343f3801110a21c1c43289ff140a21a470e8a0901f217ec6108f07018e1f8c35d86bd166e23b2432c8511a1a261c4328d0c930f39bc4f38713147521962a68c4090a334342a687e700220dec6bb894d121227fc50289d910d218fc70e8bad1412161c2fd8031090a308423180a71bf2214443289869aef35dc53a8723227a28ec69a8a729aef34342a68d76988331047184df98e4605c26bbcd77188321a47ee8c409aef15347378e309a1b1f9c0088d0d149934ee8ab8f109a1b343489691849a1b292c4f08d0d0e2628d2686c63f193628d2681cd3b1f76203c26490e91e32251a66fc1b90ced31065e48a409853209c71986190c363c4456a881c973f) (q (ReplayFast.packedGroup 6 0xdc01789608e2f1d4472447158e2a1c5c4ef5003838227127fcc0c71d31324e35b8c929feb2e741c643a7874e2ac27f8c71f0d6e13c2620ca411b3a3102483c90714a135965238a51146a35945264fdb94e2292c51d8c4f14b104ce220813308793f5e05e802a9d8b082c7624fd189d613943384fcd8d821b0c0434fbb841a3a5a7dccb790bb9223e2d8888e9f3b35a409b4f898d7a082436f4f87967e01ac41082990dbd3b4e21f90b708852a463f48a911da501ce53c8073143d3d4e35b844d173a1b74081838c9de31b0436180849daf2a2c4f88c2b14653b2636a80909d7b1b0433680169d470c040154e838d6e11c47e387e50606010273ecf1d073138ee17a8d55079e0a341cf4d6b88ba35aa71ac2fd1fb538c61a689bc9963031c6584e1983b206047784e1181c215fa6fac5b31df603b41ba8df50b660dd45498091100137e6367809099e71c346794de388e2393a6eec49509e136fe5698e4f041e01a423a4d7790521fea6abca0b1436276c50c8f7d143d354e5068a1b0e32276a6a3c44d08ba13c269dc7a70e9134368a781d899ff022c042830310a12db641a872116da38443fe421d843a005266ec28b04dd31ce3a58e8e98e3149429486fc9883297c7fb858690a321441d04c3585620ab437f4c0585660adc37f4bed8cf619fc3fd4a9f892630d24a3c2630ece1d0a49fca410f0e28fa478c4950df923be0338d5691c71c7c05f487189e2090c56886fe8d0b23b42ec42bd857a1eba020c04100861c02336c48f153d19ae047808d17da176a2eac7010dfa0aec3d7453794a21e1c52744f18e022c7437e444d8a46147c37e43ed8dfe149c3804395817e0b0e35b8cb6817f03dc0088651017e194461a85a9072a166a0c1c6ab0e6504d6476893f0602021a07bc0110fce03dc09a818305862e5429b413581ee1ee409a439387463a8a190c01d1c9d0a5e3b086b91b5109f6391883322e504d607b872300223a7441990b50ff61ff489e827d0c66194c32a867b0272102c3d8829718e204d214bc2fb196e1ec435d815d06423c6209cc139226d09f600880f710664654391827d0726023c2a182970a46410c30686111c7a2e243ec8293196a37743e64393802203dc74e827d0e4620cc85a913d1882102c80b8017002623c44c191511bce1c4c2148f7682733ddc8a88c4f130503de00887e701ee060c05f82c30ca619541f6853681ef004409c86530caa03dc41b8ad908020db4342844309ce0ab486a40f780220e4c71e81390cfe18442ea867b01ed0e5e35c826315be1d1a07bc2fb1b7e2dac3ff8b73113a03dc19b80c511dd0e4e896866d11de0e4c78c90b5209e02ba1c9c0110272194c32a8397072644b4336899f1faa41048038aa10e96113483f908105f61f9433586bb0ff223bc78c84d509e2019c438466d802204e41c986830cda0da45f488010d9a32da336c01102720e5c896899f1faa410483f83930caa194c803908115421d2c22687f50cd7004409c900705f6194c7e387e50d7619ac26a8f1911c519ae034820f0dca118c827866b1e322d144a3444d85f63f1c3f28eed0d7622dc23c85e1081623b4190c4d5113a0c821c9c011027235a41c94397905234ec40f43938b6a36fc1b7868b089a04f21c6c4fd0dba13dc03541398272100463941398022301430685e502720e5c7e3838d06d20e4c3364c73802204e4620d0c50f6130a66158a20980b2aec1cb88ef9f8e32dc35d88e391e223bc00f88e312fe251a425c70b16311ec67e382fb196e1aec13a8f9c872f004409c86b9072e184471e8adf20f2098c6a98fc7099e175c268915f218a021c3d843978022127c55d86b9216617747a98fc716e60e5c3b68c7289fb1b8414d86dc87230834198427d82b60bec206889d1c7a09f2190c06707e104e6414860f18320e4409c83d71e2213f456586a30d3a44342da81d4802305ec3dc817b1572212c0088321017e197432d836d1b9e40f485e8bff8d7633025cfc9f917fa27fa5aac0d3062d212e0bd836d00220c8405f865d0cb6467c35c87e505aa0bf4425819d17fe021c20384d112c6165c5aa484b80221ae43f282fd05aa05ec8cf87b906da0c8405f865b1002393c2c9904f220a1dac425840716ab0d1c1598b3785761d224c3d185149904d6181815d002603144768187026925ae4968971135a2aca440c5030f01212e32e865b227e45444c1886f003e11d4385853b10962cda190c17b08020db400887ab06422d4a019c82b006604e2434c10d06de25ac701433b881e43520bdc33b02f6004444080bf05e60da43918edd1002164c776417b867621a44409005002235a40bd85ad19fd23b68a3839e9103004444088ec89f713ec4a0c7d90f9e0ac416e488185ea1f9444083691b9e2fa40f886bb117123de3898bd491db351c602833b1852004417d8cb711da292c51189c713c229544fc835903820eec20b83f311ee05740888987173d23de35d86bd128523b600888ed0d761af44a08d0d16a923b60088c4111ee1aec35e88ed19ba2d560ae81112212178a47bc2fb002239bc53889cd13ce28ec539835901a61c4c02288f70cb619745ea886f0422102c7c348f798d21aec35e831b16aa23da620ca79141227c452289d7069a01146204d4791020042602c33b180a0042686c65d0cb60bec4bd89871281337632e865b05f6) (ReplayFast.packedGroup 6 0x6c00c839511722aec78c87c708fe39fa14dc5e71841004e2c18013116a1dfc3b483d3053621bc19d8fe71032007435e91a904161fd4569458385ea004c45a8e990da21f9214dc013116a21bc1e98b3f0efa03bc14d8e990fee1b6c2c148e1939e29f45568a70802721bc41482f507a6204c45c8e6500262e4c146832b03aa1fd43724013a03e07b400988df8d761f9245cc61507290cee17a83d306ea3ad4195832d072a03a406f88b9051a01ac19d881d0a06207a009c089010e021400948b985ea0f4c46f433b86ea0f4c75a8395105220ac17a832b065a037c19d81c91b1e209c07480c70592082c59f88b9116a1aec23785e50dba1c7c7ed90a71dda15c407c8c410b1238a246fcf2d1ddd21be17a83d3103a207c57d8b3f0efe05fc832820b10311e6659f86d712e511e65ed8aef1d290cee6b486a484630f8c40e42138ea6202209ccfd10ad1010e3ee82e905d621344db879910d5007e592800a802f1da435c88f8802b004c4708e4a802711e40098c831a85004e58f886f046220a45b7804312f6005400980170272007c23c82131bce37bc168834d11be0bec1a483f31cb108c61188f77008625ec58f886f002a004c00b813908f2084c6f3833b06de36141b7834d003e0b4445488df05f60d241f98e59082a23fc1d1881f0ab217945e6894287eb05141fa404380862c7c56c886e8087005400b801300863fc41188f77002a005c0098b1f10de16bc4a1854d22a2260c05f8d091b552c7e8a882311eee005400980170272007c58f913f13052c7e00a80170026010c7f84231802a004c00b80431fe22c8c2d4886f002a005c009803d128602fc6d585e70b5a36148a88139003e008c4bd8b1f11fe08c47358d42963f005c59185a9002a004c01e8139003e21bc8a8853b017e2c7a6dfc6b91e0d2e962f386789647005c0098015174904e63dc81391646344e41985af1bfd2c8e7098d8512f621bc0e08013002a005c09c803d1eee11e41098ae71a860d3c6df863f164623fc0158349081e344c7194dbf90de25ec7098d85038211e41098ae71a860d3c00b80150026209c5b78b2380a6237c17d834907e63e3a09cc1391eee3aa405f8015002e004c23c821315ce010c3918ae31b7e198c5914ea9802a005c009804321e904e600a80170026010c87a8585017e36ac32281389c270dbc19d4dcd8c3e048a19dc017002a004c45c82fb067523864708e1312f5238600b80150026238400b80131b9a42f46a14e138fda0d6c6f345578aae3aa2686c597035a13c2487c0d10ad51ac62d28375178203b489b813b027e20ac48746a586ea0bcc49d8e03034234320eac4ff066241942bc862a830b1a74352818503a919ae1798e6c84e701640c586c50dc613fc22c827300d5173e238858100b21b8a06bc51b0cd5001e2a78e93101215a4143817309da216c429805710f222fc47585cf000e035c1848e130d621f82003c00708d5173e2a7856909da11943ad8e1301ae02ac05487e10e52173a709c56909da37ec70988448a23001c05485cf03ce144425e5141995e12345788ba508e2420476d513f8f121c2c8d0513d9d92132a89bc5b3178237d47d18efb09fe18b2895c5af134544a6032862ca23719cc0e08a0a874f0ea41d350cf8c7229ba784cc63138d23c66b58ef1089a23c2778c6c31de23f340448f08a147433c09550218e2229ba680ca590a9a292a625c6451c4d072668090a3148d0106020872106d23b72020c6b70e42010488d883322522e341b48c4b1c02324c2488457091e08842dc8d690dba40840e48b889897446c41980410f8a312a680d0a31a0144a688d80410d6e1c8442b830b08e201ac36e8bbb01de1fdc2c0805905e60cb288ec9c914b2318c512511b8e4242d2886c5f11e0d442651985f11445441e04782dca1eb40543d08ff080831c8435b8caf0081426632c85a90b35312e3cd86b70e421b7484c87a30f42215c23780171ad201ac5c6836905e6453c87a8c4b129e044c0d78b42a1eb042487a41c98212072487ac0e9026d312e62585b8976722745d9839aa1a33c44751839a8a2b169428a8ada9f2f15fc7cb80b900362b6c868859c9c2316cc708442d927610b470150f18b5e35da874c20d00d5439636e87f310453a8e1818ea2a1af11f42408a9ca1ab2f945378a790bce2952863c81d10360f545b146b18d621d6a709c2e91c261d6a862c0591e9543061d18e92a16f11d424a85771605429622684d48377105420b82c503752cde4c58b36849b2a2453f824d1509428e2a7854d14ad147628e85290d49427e0778369171a40d419686d90316160a77bc3731b0d2f0607783750b663bdc09f42b1918a023c1588bc10f9d23166a688c4a12f0f74415881c9dc320a440e881b0c46248a14dc2f5065a3b84077829b00d5420635c8adf0dc608341058d7f09ea01aa7bfd16f1efd418e0068ec91d7e02fa821c6b70fc93dd67ba8a88a07f1c543f4446d9fa211b24a9c70b1485057e0af8a50831f083436f4165831e05944a9503d8ea61d5442f4ce993ba0d7c4e142c7858e219a286c50d19d21eea6f8c7571be140c623190278e0e1b92810c0171bb9057e0af8a54a03f4194878445d88ba125280bc7770fa5405635b871d0df940265158a3d1d0e27a26f0c3b320c63782802c14b070d21760b7885c9c930a34137402f8076))) (q (ReplayFast.packedGroup 6 0x23404587b28a37289c1fb8a12821f27ac4ef842913c503160628084807f043c01f44fb9f3a16e2158c8270e461dcc15887fd103620740c58295085e13ec03543df9032206a158c7730e46209c3ec87fb10361a347998c3e844b231415886de833f074c41c8444826f0bcc1a18b59033e2e9a06bc13701ae0892082c80d0b960e8c0a0839c81af04dc4f38d9108020d2c4ec8357137a0bec70189e301ae27947ad80f900c1035e09b89d906ae26f46c8834b0016276c17d840101ae04141a140d7826e364400589db08020d2c17d896f0d4e146c7c5839902ae056c5c483df1e06440c3bc82db04be00543d191271d7a024406b87d28ef3440c1a0821f04dd146e353813713ce36444ec800b13b610041a58357137a0bec701896f0fce0e8c78e83cd13e21de4405874b0a3613cc262808506161af400686dc8a371d2c2ed82290cca146c4c1c4730a091de65e989e08d4f04dc6c8800b13b625bc2f286a713e231346c881370016276c17d84010ef20e644ab898309fe409c3f449839b2204dc4ec800b13b6100417d8f8b02ae25bc2f289e706960d5c4de8e0313c618fc03582db172e10ea418c4710dc51de628180591c511a9e4178fae87bf343c0169126844b002c4ed413793b236441a58357026e20c44f8883913da37bc4ed8225137a0bec0e9828b07460f2478e83cb177a3d6c1a081050d4e05841ef877905f635bc84647799c7a42ca353c3a103e60acc11188510d7e2e0c63b43df9a4a27aa145c2fb08760e4c145839887270bec6f58340826f26f40e989d9026e0894221843f052a37ac1128def09ce276a112c4011bde276a09bc9bd03a604dc11283df16c508964de81d3026e17944ec89f1044a10fc2008c9913b508964f889bd072604de0e98fb10ef2089400a8409021210fc22182951ad204dc0c38f5b07dd08964f881d30a861a9c35189df0b5616c432989e3044a27844f285f10ad2304c625477983a63ec48c880150a861a8c2948c5113061de46018c4898a31dcc8c943df87be31428c9c823083e44d28c8c1d30812260c311877910353ec616c8fb097f7187c5fd4bb787ee2eda8a3c2f7228d463e1ee918b9062208a8c4c0f923553b8667c878500b23b828c2c4d101091dbe31f89fa8c131dbc30446358c6a313a345c8010ffa16a4420442d8b5a31e41ba82f31276043421686a50d16166a8c0c7871d0d43ce00e86bd21e5400e8018a20a2ff11bc0355173a1da11341a8517190523b848b383e5167d45be38f8fd29687318c517440f88ee2cf452f882b00263f2c35b8e010e020aec62185d5011a103c5a142b18562434e14982dc9ed73dac00d80b921a6425260ac6b718290be617b82f9010903a6074916d86ce0cb20eac1d51041000e437876919f22bec001818b2101459e40e881f0efe2d8a8b2c0e30109457e3bf818ea2bb3f9c1964e878e323a1a8adc7191855455e1ba91558b6a08aa8a8c0f91225453e51a914b968e291a8a4d0e90655451e17a82f91afe11640424e1b8d721d8470d5137830234ca304c6b90ed22bec40d818b00d60a641398608a1eb1ae4443476f8ede206c85ecacb09fe005a839c1fd013907e638f838c826b04d447681f920930c0c04250358d721b7436f90ed12ae407e1a885230e853fc635c912316e6393c18184710109036e7418e4e814f04a409580a701b50c861f687011c1640ac1904fd18f3a1e7c00a4f79905246527bbc9fd1e3627e27b4c2f5073d3cb63a185230e8d3c8e1dd8f229ccf102c7334f1996863bbe046808f081d11e6168871917de1d2c23c4ed994d629045a38a7c9d6b2d1c5154ea99472399661e8a6a9cbb28d45248a4b1ba2291a725ca4b0c722922719c617017d38a61cd904902fe01aa709c5af1b0a15f476d8cf581ca0212646c3cd07312ea63218c8c8ff3127c55d80848a03292c5248907181109d617983691dda022c0d582231b3504be76e82f3206a1404776812f0172428477f827508e21b82280c6b717521b7c2808ed8815f16b43fc85a50e3e2fa436c80ae974f453c0eb4aa785e624ce1b486c90fc917662a78e8d0ad2027c06880cb154d09ae1359148852f1ae467a8761052e251c3a08743002a2e9c4998abb20e606242ec4dff90724592356c6ad1cb9379e2108f7897c32f845464db58d8212446d5c5990cae34362ce8d0d0b3136166c48f689a971b7c36e820d08e601aa6a1c0ef0c4215f2641c78713a131de3eb87411b6a130c00a44f198e213c239bc9cb1226272227bc6bf09ee336439b4c6b8c7228ea620c40500292f6e537864514c52dbe7c88705048606bc635408990562caa043c787151102160428089010e005239bc7370df905460a885e096473c742028440963f16d45724aef94a617c453647a38f461e8400a45bb8b761a82397c72f0b412ab62d18598930720c455b843e92f7203454642df85160b7a4b9c3671c05250e2f587db10121ca42e448ff9e02457247cc0d31d19128e29d84a287af431c59f862507ae207a46ac719188e352c25448b98d721da440d86dd103313fc46a47c78b5235da3c2c81f0c4a34f2368c78514a1160e1b98b1a802711fc009801910de20a417a85830f8e2dcc36847c787a60bd400980bb00b91b4617a83d3073e20640328069052218ac45a4583802621bc17a83d301ce31dc196820d0fee2e4c2be447f8026) (q (ReplayFast.packedGroup 6 0x2b7c35c81510032006c0aa85dd2166384c3288655017e1c7c6ee41518eda38f435c8f6f010a127c26891391c2602fc38f8c051a7504d613581350caa194c56f81570eda38f400a85e109a20c04733413582a209ac56f874b1016055c1d1874b110606bc6328929002a2d6c09a488387461d2c1ce873b110505463b4876104d62b7c545815114f11a161808b7282a318cc0ab8151125217946e3415182ae0bec73380151a8210340c583a10e760542135cadf02ae1a14135818b0bb91a1656f815716420c043b687690ff226cc042805903121a124d9c7f9099e178c0bf815d00d626cc04243018602412211ac23513d92d2631c85ca952719a47ee42af8fc60d140fb8eec833b0abc7564093812629f4520819d017e29ac5a485ad0b6a2a4c52f4b4996920dbc58d8093033a02fc5358a411ef229f45a8840e9693024c0ce80bf14d6294454585f10a9e045c4d8897512622d225a8c10d06de35a46e786a51ff92d26003856a95db13cc7c34ad18aaa2bd255dc0eb0c2e15f2549cccf14e926a63838d34881f2d1c52f419d8b6606742078a931409103e0ce85b3081e297c5dd8dc111c2376c4d48b491ad224ea4d4c19d0b66103c52f8dc111c204341b78b5300a6286a207ca41012629f42418305033a38442d9836f10021c1c58c8a83081e43320cec5b306de200404988f114be067453585550c8a3f4a479c0ed20b123c6086851491c33e546ed487186ee21a62d98800902b18b427a85030e823e14060480f828a2aca207c2fb16ba1f9219dc81f0c5234f2049c80f140a455c40787af14ea205443487f30676024c420433b902a294450287af07ce297c19d8c4300563ca45359151081d21a64078a0506ea08aa40aca0506ea21a2407c80f06ee2054434c5b30455205640780938f5e20ac41b8a5107ce29d45458a5f0e3e1adc049480f860a0f9c517871f102a29444078a6b10d216d46bb8d6c90d3297c5358a510d6e1c7c1828a750bce309c23188691f8e393a434ca6b0bce297c322897512622bb450d48158b660dbc115480f872a43323d7c71f1b411eae1bb822a87cf0dbc2d68ddb152e124c1f381af0f5e1f8c43443e78f560f9a3d7c5ad152e124c6ed81af10d22b4417e82ff16dd0fb643883ed18e21eba3d8cf7b08121c0427887af867e3db223fc3db08750f9e7c8859719a50cf60d78870817302fc4008ec90af617942bf802b0ffe44f43918841067a1c1c05c80a11da226a47cb84071f3608448228fc8817310045a980b90f610cf605f88011d9215ec780802b0ffe0cf4391884107b20834603433da27a02fa181c0ed1a0d08b60df867681e329ec51f8b7514b9030e8b1833c805703c430c861b101e0ac401580bf072a1c7c35b877f0dba3e243f280c318e2175422b8bb48187030c22b91750ba9030e85280850186178a0fcc445087a068473b41f59432285450d8a0b13b6460450640f181e200ac05f86b705a903c601580bf03ea03c41ca90f7005602fc07881f9003a07d438f87e503de2b4a0fcc71f03ea02142f082290bb605f42788c711ace1244414866483eb1b04361808481e30ac401580bf03ea03c403384c5010a1b0c27981f883eb00ac47140f181e235ac77890a481e3148c3d7917b01163f346a3402b856218540788cfd105620a40fa802b1e623afc6fe85b30fe6423c257822d10421d2c59f877f01de039447986331aea44ec478907f11ce3214470422d80563cc40788dfd19fa1fcc41588150dca02c60c3829906520f9a015c0f119fa20ac30a90531f5602c464785b30fe61fdc45b8473005608b440a892302fa0f9c7c38f890fc63bb2116c6151f5611c441086cf167e1f940aa8f9e83eb03c467e882b0c2a0ac411690531f5602c464787f3208200ae30a847108e61adc7058f870fca07d40aa802a845b33f441582b1105228a45168a2f0c2a3cc475f85b3144a270c510853b208225fc35b8b51045903c675e882908fe18547c685a50b662aec6fe8fb91e8e35d45b0866519160c0c0788d7b00ca0e747e3826e8607185400c83029577185455d4f8d8c2a15ec55dcfab02ae2aea6fccdf910013c0e3858c9a957711cc59f8f12860705741818abb16c235d43328c8b10a13af667e83949d233ae45c9877f1d213a8e41483d69c63294463bca2318ee28d2714c669001643345068deb994a284a6b6ce5b151531de74389e098a32f945e347598eb23322624cc49138638c44df4c4998920d4c1a789dc989327d41ac89d88df326fc6f789c08cc7288c4e18f9313e914860a783a0863b2f2c50242899f1a1a8201ec2b10d721da418e871f007a02fc8cf86090fe620a406087690d720c6c00b82890e8103062cc859d035a1be433185210e8100f618e871f0b4a2dcc01e8ebf1f2e2eec0099080807b1c7c238851501820bf401e431d8ed235cc62488870b4a20045b9831d03de3f5c75180b12069221e35c87690dba35cc621904f0026221a624c6b90ed21b746b9847108b2310c00990f4974b14ec0e08ba495472a8c0424c139cd628125e9c7c109362c62116ca2b0d6e39c41588a2f13ba011438c8e950956118c23b86e1045a393a5cbca331446411c5144559856216bc2ac87fe96b3292c51a8a49149a333c523496f9b1e2f22462c343068235b400c8222904f188c55b48199472153c51a477993be278c5e489e88d4f) (ReplayFast.packedGroup 6 0x283c1888639195d0c460728a0f017e284c1588a1f0be243ac0c0c1810f72286a0c0ca17141a0604508848301ca283c05f8c4b142506065068181142a098641b8df68303039450780bf0946284a072ca1703020f841b687b9142a286c506853b04c203942d285d284c306043dc8a1b06da0f8450a8a17165e03920c0c63d0b5e114450d8a0b142e276c13086b9018628344708a1103020c4407a8b4714250c460fe86d9195a3c7c4e0418191c2284450689db141633fc4f9834d0c7a06044148a1f2152098435c80c3142e16bc2288a1b0f121c3437181fd06222dd2470c1810c7a16bc68f88f111c1347e67f863d04c216bc68f8f969a7b07f478f4d1f8d7211c4688c0e70fc933fe13086b90c7a16bc50b82f3171a427c506913d14262d1c8a08a1084c3285c31e85af08a2286c0c087891052287c50589db05a21c347b98a18830318f42d787fb227a284c5068dc10ffe2dac50b89db08a2286c3868a0b0f12347c6ab86b9168e28447cb847308e21b6428a818100d62c6c19c826101ce07ea31eca0b0c7a0da41798cff0e4634f45c64cff9a22285267cc1b3127518f650589db0c7a286c50b8a0d0e2633fc50a463d93e6283450a89db0562287c8548cf90b6616944e0863d142133e61588a1f215227cc39189db14160d345068a1510020dbc4e08045038218f45088f971e1a145231eca0b03820d34486898d12a218fc33986010bfe18f420b83fb19f12c6e08885148ba72c6c2e98a1f1812284a69ec5af142a1694508863f142e2834241891f16e6286248fc58d123e1bd2699c6bb010933e61a78aa11f1e3c941fc8ab299c7008c506433b8676431467c4bd39aea338c46245d38172028483180c30d72174c87680f481cb19a40724aeb817e285c5078a1305622bac50a85e71c512bae4ed89f3141e0ac450d8829232a18244e08a19141a1c34168878917a6034c5754d1f9a22285441491950ab1344650b8a1b13b61c3467fc7891a0533560e9836b088532ee17c8330995f157c2f380410e463fcc59e8af72236270245dc46b117614fa64fc643036d001e0038e8c829b2b7c6a5403f807e053406245498a92146432b8598992f16ac6ed4c85893615a2614ca790a762a2a0ddc35903752d461f38b50980718fc2c64bf78fce06425dbc34f1e452a560ac8cfe85ef0bdc54a40e985e603a24b9cc9f06011b4617d8e6685ff0bcc4b941619c1a00aa073c2fd02c10216073808482a7054c042414d829a02120acc15901090446088808481bb037404240e181c2021206fc0df010905760ae8084817b02f404240bb817602120b0c2ff0109029605280848037006c0b040198032058208ac0190229057e52686d102bd2df654589f114662df45224b21938e272c74989d68513179c68841818c422c0c0c08288959b29c4296ca3b08f72d1c52c440f881e29020bcca6b14ce28e489f8a56818705e43b087690e96267c0618a81159a3b5a1c9c9fd1bde284a061c6b9196e05e48cf874b018505e63b0876b15be04d48cf876d06da0f840bc83930b4a2eec36a88008727002c29680e5219904d63b4919f0eda2b7c3b587610e9604d45458a8113e22b34826870d1dae05e61b6840120a23c740bc8393087504d6071919f0e963ddc8cf876d15be1dac3b0874b133e04d45288a4d20ba278451a878918562f7c5118a4b06da20dc0e88f1d1a6504d63b0899f0ed2038c3a5813516423c6c23d4b9f8126274a23dca6b13ca299c4e587890b6a30ac23d4b218e96038c8cf86b901a63c6c4f28353196e2c8246cc9c5139a23647394b6f944e153c5114b5d94f228cc0e089d696b7044c4274b3797be30a2590c9fd10c2284a54ac20b03f52a466578d6f010926ce1798ef692c72fdc53e495385a22eda494c9e70c72279246cc9cd0c72272a441ca6b13ca272c51387a79e3e28e2384cfb514990676222819d087d04d686a880881c7467c35c80e30eda04d416ac88304ff0b547b8808481c71da4071874b04fe2e7c504427f8ed21d8409a904d01c61da409a874b21f505463c48fe102a109ae7f08a81159a05465318a4504fe32ea072ca0d142a44fc50840e38ed204d43a5815101c609ac3b0815101ca40fc38440e38eda04d407188830d721236657848c8e132a2453e87090fd11236246808481c705443b48761026a1db43b5874b01c61e9c5458a89143623644f6835b06be28bc33589d28f4f24a40a880e5001a1da4334813515be058c3a586b912c62a3449a89b5143a294c53f8a610f12254c4f787a707661eec2a684871e0e180c68f47a794c215343c4897909062f243d382150de5258e0728a908f4f26d449a864f0c9a219c6f040e382a203943b080e315121e9c53e49298eda38f456f90e30ca23dc42ee84d102ab055404247a78e121faa071c0e301ca054453f8c9713d1038e0a881350f4e1d2c3b4813502a203944948adf001a1db471e8513152a202c1298a310746281c17983651dba0cb40719185211d24a654a8a8c8f4f2a5450e40e59ee21db471e813515be1ae43d390b3110602140aa80e50bc216045818cd51d923772441c4d108e223fa3d3c1510eda38f409a86b91106021424f84d1227218cc3288b370f4e24a44b18ec90e0524a635c84d11a7611dc4948a531c4e2982494cc03180909ae1358a8c91071ae416a426ba24a281a0a8c76d1c7a)))) (q (q (ReplayFast.packedGroup 6 0xbcc02e45cf8fc6173c17c4813902618a65c983e30c51204e4098b3f01de0f942c086db08e232ea409cce301da270c409857b19da1b8c19489dd21ca28c461d8a2099db1af46994ce38b02204e239907a8c5318a45c98b3f041a204c19887e310620be2409cb93041a18a459f857919d9075674882f519c62e4c30a8813041a07541988ced8dc63d8c6994ce39d2222d43b9884299bf1c7c46a4c1394d6304c5cf4ccd993200b2657c8610059312e1a783128def1bdc248848c885b35a42164b7b995a16a46b491950fea04345bd429185220e725bdcb7b0b352fbe2fb885e976f17c45a04609800618225d7ca4d149e28d43858d648bb317c42ec4b6584920e7a5afcd6918b9001e2f8800695f3196457c4b4586ce2aba598c5a506de0da47cb4aed8b4a20045c6836f1f2d2bae3ef8bc895bb16945d74abb975e3e5a554cbdd20da122254fc5f71a5d286e6c4888e867f307c088833f0d821c1250cc6570cb2005250ac7d11a9a1eca509c0bf008228461ca8a0f801600b24edc2db1b11246e41c87a31236276a505c36d16a5276e3d1801505b21f424e0c407081200524cdc2f31eb91eae7c182fe8c7b03b42d98dc1178220cc683449f90723d5c21f843d03a20b6c03542cd878e0bd41e8836508022d4c1a082cd073a0acc0f98e4910a90b3616681a500310b3686481a5003507d6338867309d20b320ecc82d1b9906065af834081cb16ac54b402d83ea286c0728a0d03020f9c4e0802d13b61c7c59988d5141500b607286b70e3e07d450d8a15005a1eac50f81d9142623846508a1883b307d450d8a0d03b2128c5074181941a07d450d802d1422127c4cd8a11232a27040c08a1f01ca1c7c1d691710c79266e4148a1f03b23fa4507802d01ca243638f85d28c7b18f4505418183b2283c50880e50e3e2c1c85a81811415238607188e11efe1b7a3d5c1f514362834072871f03b200b4621802b1bd5174e35b8f06862316d46bb41f583ea1ee450541f58562287c01680e50822010487541d98622282c0ec89f303ea0ac42e9446d8b5e2b920fac3111416039438f81f5142a43c43d541f5943607d41888a0b08da2702470c6bf04fd1eae0ec89f30ba700b42e943118f72286c072871f09e228540168a0d0a760db418844f18b5e2cc224fcbe3142907d607285b30f5607644f9802d1416174c158849f0b6603940ec81f50d7e1c7c6b98769206a43b436e861515762bb224fca0b01ca16cc0ec89f309e2127c50f44f1805a2f1a24fc82915f911b60168ce286232cbc6118a1083b3039409d89c108da010418885af141a286c50a853b08c6276c6a98e9482770da417985b31b8203b44798add1ad204ec14c8bc115520424035843703b220a480c446d81ca28340208a1b005a11b42d785a5142a2f8c50841ab86d20bcc1a08ae70356329a223c36905e6087c223446d81ca15fc1798e350fca1b04042444786822b9c219c1ab02290c4638f8b8c805b276c072871f0622283c01683e1141610cc4e085af15ca286c46a8a0c886700b4072830f8e3e32b2016c0e5005a286c1888a0f086617940208a150562287c2f5830f142510ce35b80e4861f1c843f280e7086601941874433999a11642c0857b0b663cea187c7e501ce38d418784591c9d0c3e11488ff0bb6115c278402d942a10cc18785e9142617fc50f802d01c600aa016c0e5142a10cc18785ff143e17a4509802b0d7e1f942f2802c8867179407281630c0217b450f8a1300561afc21987e5005b00b4073430f861e282c1888a0f093e287c4158db71382285455c8a130c7217946768a1913b61ed4486898d141a354c29d80451d2a12ac2238b850ea211b224fc9db061e282c5068311141e03941b6816d142a17ac50985e501ca3f0c50c86bf04fe3dc424f84d113363d82187ca0d142a0c44507853b11c20c3c2d988f101ca1ed46a98d030f0e286435f853b13b62fbc3a5878d0f0624344c6895115362ac438f822b18ea1b7c13b8375078b07ac107430f942a270429d87b5121a26344ed8d5317de0d6402282d1038204ac78f895b1e4a0c3c40383c491c31ed450a878b1aa6340a188c0e50abe0c4433485e72186284c470802a91e3190c66f48e18e3e310a188ca1511c220dc0728f2b0621238650680e5142a0c440208a1b1416276c38f9157138223561ac80450d6e23547178f1e8623039438f8a1501ca0c4450885a90f8e36d450f85f1142619445b28a9f1666039408881130d86087c10e86ff1aa61e0c3eb8d5686230c445058635906e2c1a188c3110b6a270431a8a1f0c7b0ac450d89f3069e161450680e513b6354c02282d10d6e0c8410882448c6b27040c080e486230c4465680e51aee282c50f818113810c46072883715f906064f98b451c5e2eda072c1811416283407280bf1426283c50b83110be2179c50f8a1515d620a41b488f086230c4450d81811416283407280bf1426283c50b863d142a18d450888e116a316b45a848e18046270231eca0d01ca02fc5098a0f142e18f41b488e107463a4c50f882911e31ffc5a385a91421238631e82f306d20c4450d81811416283407280bf1426285c60381fd0416276c7768f1f138204345a38a108c7b060450580e513e62bac2e9cbc7143d0c4607280bf1426283c1588723143e17c41888a1510662b8c65690b51b950c4607280bf1426) (q (ReplayFast.packedGroup 6 0x3a32304c1c106b204a224ac373108111a62d28cab1575111e414842399ae1822191c1cf1645093e41b800a83ff0e64206840b0029075e415837307ba10f422281a11d4a075a0f4c359008a1c640e0853b02563a5401180c717f107761bb8b28833b0c043f240fb945a28fc539802313a101fe03f81dd06222a2c5cf802b033a304c58488fd084643c4388832280ff07744f68c1306222a2c21190f10646179407d8ecd173e2c2447e81c103d2297c647807f127d07a60ee8311151600ac0ce907f0f06315c69340fb83ba0c44545802b033a304c21190f1064618e45848a830f261e545cf89b1126225d40098b8d005a16945a18a5f127e17b42f485551226375407c80fb12ce219c54d8ae71092216c4f682110d66093c17681ff03d1108e60981dd06222a2c584802b033a2e7c29b8423216a20a419185e70c722d0a211cecd03ba0c44545802b033a14dc2a78b9f0846306c191442390520f5c866431183ba108c86683110a6e07745cf84231d9a034c1ca8e8d0339108e6098311100a0774049907f0f06380435b842308ae2e3c36e81031dce341402e442383ba0c44609880506d2108c3458ff714be41fc3c18e0108ee12548ce907f0d6e0c4429b8c131dde0e54886819c884741fc60986b706d23b745c682f3216a0c4429b81dd012640bc191844708d241f42118b25022216e2234c0c721422c943d88c0b14bd111e0ee809308d216e2188c80503ba024c83f8c130f060c4447e84f10f0e297c7ee878b06e6200417984471dee380435b812f1a96083423b86db110216342c080f9010a123c4cd478b83ba304c18888fd09e21e1c52f8fdd06da1e2c23b858d01f22d4c866478ba0fe1e0c700478798260c4447e852586da2cba188c3111d9a304c5c683111d9a10444028c130b5e3812188c41103ba41fc2e78bed033a0c1404987831c021adc63a8477043e14946938a5e83bb304c18881dd0f0e14dc43485b30ff60ddc43088408f0f1e1c609878d14ba1e2c400836f03b921860ee8c1319591e360ee83e720fd1e2e2af81dd0f0e0c442da893f0646443c5f141dd8f0e27ac609907f0f0e239c5398861205e23f45d38537190626b44b8878b0f1a1b9c1ac8b8d0b5224fc52e8719008a15346ea82d100fa22640ee4861974e14dc3c38c8306222a1c76680d3191617c45348395005a21841a989ea99171e1c1888a8705c61e1c4738a7320fe20dc57e878711ce29cc6418ecd174e14dc2d48bcd14b92e9e609878711ce29cc2d7880106d2304c3c388e714e613c447e8c83174e3b32643c3fb036a3e3a5d3c78706222a1c83f8c1315421d2c35b86df127e07f478f89ea91cf1e1c4f58c83127e1c6402287871c7224fc83f8783190d0c46609802b174e0c4487883231916067431c878711cd322e6098311174b0dbc43443118a6e00ac0ce8c13174a0c4419185e70c7230f449f4ba58056067429b8ba711fa1e1c5d28829064645dc6b14ba5990600ac0ce85370f0e304c3fe8ba5191629cc1b483d72195322e52e85e7179a0da47664ba598261fec5d388fd005606742d48323174a24fa5d3cc13161100ce2008032833b29ac3c38a68826f0bcc09b819d08122e9a609c71f20fd2f062d78b0a91c7289c2f58a3286070dd42d98bc106051cfe67686cb8d9615fa33cc2fb1ade32dc7b887f902ba1b442f08b61002a322c39f44698f0641fc2488e00837b347c0de805a87b71c7c6f641bd8b4a0e5401685a9002220142d6880d10120e8c3a581bd19a241ac1ed805d015e1adc77486dc837b16941ca85a900221afc471405b80b629ac2d28a491a3e32840de8a6880b71694657805b14a23a342348c1280b716942d68caf00b628d433c89c4958b031c67f46799cd63a344fb8469818e430402e41bd9a3e16b42d488d9195e27945358a390e3214ec74a8caf1a3e16b42d488d914d628e429d8679037a1ae44b289e5046e118c2348d2f13fa32dc5e58353158a2b840164d2f8d72347c0578f0495af2b5c25e48e38b5216944718010995f16a42d28a7508fe1d3453986b9195e2994008839511c7238c4704caf8b5229d423f874d14e61ae44f385ad139a16945258d2f13fe2b0465b8353195d34be2d285a91496153c53a847f0e9a29cc35c8d1f015e3c1a23fcd1f10110f6e1b683db011a044c4cd43db85e60db40088ba707b62704881801487b70bcc1b68395011e196c24985a11dfe3ab423f833f0a46177c7f38be707b6017223fc36d072a11fc38f8f532059347e2d285a917ca0e54016800b0b4a16a466380109a0f340c00548e38b4a238a681c6bf198133fe1d1805c99c71e6c3a1419d87ba06741954cb3869a0b141fc8e5897db2fb465b8a75145e2e7c04987e319fe338c6594cff9c5a0c140498f47072a160422d86bd02b932ce1ca8e2d0bba2d842f08c8f0b0245643328cb31739338e1dd8305100a3d1c5d983f31ab52fb61ca83050126132c305912b1e8e44b47d545cf9bde00b2292c5a5100a173c2d2859b0b3a149467184710a2a3ecc38f8afd067a2fb42be80bd10824264844801497db1c7c5f6884099c716942cd857b17761ba45f6862d00d2140c7d987708dd3169438f8f968b9f173c2bf8bbb1e7642822e7c471022103ce079820d0dd215fc196847105f103ce19785cf0665001606c800501e51f1672786e10dba07ac3e28c7480bb) (ReplayFast.packedGroup 6 0x27ba066c02100ee0b9c2a1883903fa02d432985290cae29b43e78a610aaa1f8454e86a918e102d62a18839016a353437282db08e636246ff806a816b1ddc5c48d891bfd02b62e2823a80ef0b9c1d88317004a2b3c002807504a620342778175015a03344298d9f111621e405a83570fc21cac1c08387032a02a403b814a816b00841d88acf05aa078405a89d485ab00841d88acf069a27ba0f0c1170762203412984ef05ce0c5c012817500ea033455888ad000a367c0568acf06c60476129802105ce1f840c8872b20a9033617383b1062e20340ba8253159e008413d819b070e065405480cd0be22d540a58889115e07841fb811c83c30ec45678079860a01e2066c3b1159e0c1403c80cc81b320e466a40cd85ce0ec418b825304f60e1c054819b101a05d4567802107ee033406c8875115a04760c88362819b00841d880b5159d02b617383b1062e20340ba8253159e008403a837b0ac602b406682770eaa09ec0cd8387032a17140a5888910ee03641ab8a8514a629b435c82d4819b02b42b1817509de0094429887901b20d5c05ac35313dd01e61aa80d680ef3a4c06c4005804201d41d882e704a620346928c4509de01dc2af80b50b8217dc03c8acf062e0094063885310c621e4451800506ae04746c68abb1226298203cc0b507621ed46928c45101a094c27780750bee009c43188a303c2171444a82e70fc2011c03c40b580ee157c1d8880d04a613bc6228075060a02d4066802707fa0d540058d2907ff19a411d43fd816a03341d8880d188a34941fe40f58d7203d205ac37b060a00843da901280ef01d401083ff126a1ed45298de1113622146188ab30762203412982e7008e02d403b831687ff2acc3da8c450762349440680cd008e0ff605a816b204607840ef8e9f113d02d60138253076220342778c451a4a01d4173885310c62294445889511461f8410281e1016a077c85840cd8762203412984ef188a349403a82e7159e0c5c1ab802502ea214c431888b10f2228c00280778ac603343f0807707fa0ffc2b3900480ef41545a780770acd2ace1d880210f6a203412984ef188a349403a82e70b823a4c2fb8aef12322574429886310be21e4451804705522b3c18b835700090aa61d8880d0bee094c277807505ce2acc56241e187620b9c1c1902305520782562c8a50fc12aee2f28b0315dd237603a83b104a620342fb88dd2079232e129855f0eaa0ec440685e509de19a403a82e716022b841898d290476031c81e8e5f0afa224c2d888dd00022514465820491bb13bc03a83b105ce237455987e091bb1acc3aa88dc953b2a743b08a84953b29b455d8a60901f25e449a8a9c8287008449a897900ea41545a782550286203a55dcad114fd237672f872b11b92ace2e2855d03be408a46ecdbd070d22961428f8100f10cf6638833c804300846f748a1860a403a010c0531a26008213fc7b9144d01de03b814a84fb1ae413f402187620dec45080bf04fa229446e80210f721adc53a8d2504a629cc3a5892b87b643bc07a48dd914a09f44508a4b0762094c3a580bf06f60f6c38f86b70dbe07f4567834b192220d4877903a914b09f441b88a11b9202fa13ec8a104fa2014182837b172e288c05f86e707620b9c1bd8e710d6e237451782531a4a1d2c51688a507b523764198dc5163e0d2c5e289c2914309f41d882e71142292451388dd1256272c29a89e4925720dc8ca48dd900a435464c48a184fa0c141bd8f2f230e288a439c83316191c2635f8ce284fb21cc3da8bc707ee2d3c0b58aa109de1d2c173819b00ea0ec4402827d16022b84189886303fa23a43ad8e8f1142157c2b180bf15ea1c22450caa110e61ed417383f703362f1c2778075169e05ac13e8b0110c623a43ad90550e56015c46e8607978e0fdc5a7816b154213bc17380530fc219a42e2860684fb21cc208830506960d3413e89e1189216cc66d427d80420d342088305189209f44f34873978e0fdc5a7816b154213bc82a82e7033601d41d888a1004a02a4431885f10b622544518877110a21cc567834f01b22edc2b1814b00ee159c3f0487383be08141fb830506f621cc86648a186260c5c1a6802703be3c3a03ac0751322026404b83b107ee106203ac075125626d203ac053156622844cc8995076220342f282530e9601c4037806d00a2013402782e7062601d406386a90d6e1ae458189ab12d626743878c0c95670d544c2407580ea2b82450cc990bf617c44d289a1114226d455980d3130216d42288dee9567157c05f83b105ce0c4c1a58ab322aa2602559c353130922864c285f104a61f9c037806d009a0ec4173835503220c4c82a8b4f019a158c0a587e1111622842b348cb86a60ec406488cb1dc630ec4ac444b88963a2a275c4ed09d620424e8c2f3156a2d3470149ad86ce3f9a49fc15d073d23f62bc857301e5239e78a8e7f0bc1230638e800c8a6714cc31b867091330bcc7f547818dba13f43c048878c523d0231dc0ef167d0a2631d8288832f214c42f888b109a11240cb4869821a0d2411088690029220688190e7068521a62d58af890c31ae407a8f7f1a2121665288ca1149d1ec66a28a468f2b1c343c8871715651e4e35c8d730ed2255c36e901f0e8d1e366138b4b1b06113c6fd885911811e2e38f88868f0f3934190471181da03ca345ce93158a))) (q (q (ReplayFast.packedGroup 6 0x26c204bc097136201b4037804f00e201340288095096626aa04bc09b132220d4036806f009e01c40268051012a26ac04b81911312265438982d3225e118c6d18469130239144cc419181362e544c8409b812a104404d898903220d2c1ac8981132a35a431e8999017e2684749835913020d2c036806f009e01c40268051012a26ac1d18c071a7226744e881eb1569064604d8989012a3b2c84283a307560fcc4c682f5180e366c0f58223011e0acc0ff412f86d204bc5c6418f8c7219d204cc8351b89025604c899502aa26d404a89b100fe1c6471b409582aa26d438f86b7056201044dc89890322063c04a8b1f08da2b8c4c88981133226741dd8ec2831f05544da818f032301044c4834b069a324441a8990831f0ac44dc81910082262415889b9195626441dd8eca82ab377c4ca4145a306083a04ac721012a025c401846d130230444cc409b87760d34765409982aa26e40a280990136063c0cf87e91369067e1b9902f100206464d28daf046e18fc68f899c831f067c0c889b48137264404d818e833f1c6c4ca409b813605544dc8099028a01044d889a513221afc4ca8d69033e26640a6830300ce26041ac80231d9642142f583ab07e6268483a898c833f05140aa89b90132026c4ca8041136226944c885fb0046260442082408323026402082031361026e4c8814501360d2c1ac88010b6a260204dc099132205544dc86bf1d9642141d183ab07e6263468782f3152102660c881551372051435f809907462e0c36f4099833e077c4d88191028a1afc04c809b03c21b7c3c18b3883c306440a286bf0dbe038c27b8748833f26240aa89b9028a1afc04c809704021bfc0f0819e84071c644ca42018322051435f8d4883c31afc0a28c05032207cc0f082631f1608043d28739163a1b940ac814f22fd080635f86fd04022b7c0a9814f091e0052100c6e50e82115c279815d19b107860f9826d0eda1b7a0efc1911b75067e4c883bb069a10720cac7610e1106464ab8989028a06440ca8171136106564c489570322051435f8099013608f44da83db1c9a1d2c37f87830f7d064636d87090d7e0654555819d0321065635f87430e8e1e941a841919bde26320aac145117205544c8882b105e26d46f989b082ab05140aa818f936a0d6c3f641759ae6457c3b486dd21da13cc8278b9320f505560aa86bf0ed21b746b9801304f245ca0aac7691ae61e4c4ab8aab04f9052e1478b62828b1c7c4da8707028a38fc4c441458e3e1c1c0a5871f136a0d7c0a2898082971fbc4da4145828a1c7c4da834b06b626441798abd177a055437d821f0442052c00a832f065a08341e38f5704da130c3a241558d7e1c143eb834482971afc37d821f0442037c00a84cd0e8105164ca870708ee025404d84aa828719343248a56823b3b7c06240cd8f7a143416340c98d72063a05ac2f31de901de750867280eb073c34a8fd12021009e1b8819e800b098c1cf4001800200840568253076220342778077050a009c002807505ce25e451883f720aa2d3c0ef816b10c6214c42d88e911b602d43f08e750c0d02d6142872b0eb502b60108005000225e405a8077004e01d41d88253101a0a1427780ad019241540ef8d9f0e5601dc013825307622034277828500ea216c173830511ba1f840058e7507fd032603b802704a60ec440684ef050a01d405a8001015a214c45888790042045c20882e7032222941b183130fc2158c8a640ad8042001454483b1100a0b9c182837b02c618040b58d2914ee0e0c1a5883903a60fcc769400187620c1440680010c0234a405680d68003014c1828669015a035c00040b5800a008405a8a8915e6274a05ac05300ee0014010807507620b9c05a80cd023a05144ea81fd0a6a294c1a98313018e290c0648d2b0296136c0a188110bca17d42708b0314da2984775858108e242dc0ba8a8509aa06545c486cf1e4229fc60e8155221637720cac6df1d1e1aa453f878f0e6105d63b080f482871d2c3a981428297294c10189790cd2009c0fe8e47029629b411d8dad102229842ab8d9e82971ab472f8a7f1b762a120a2c021023a27ba0a1cec11509047633483b1101a02b408e8d290001047618280d680030b9c03a8077004e0ec4406825309de22943f0828510c6228c33483130ac608ec0a285c500022574465825a815b01dc1298285076220342778027000a01d41738bf706aa2d3c1898d291b3e04742b180ac819b1c1c0a18e3f019a26f20a2c07704a60a141d8880d09de009c03a82a917dd050e01089d513de008403b88c114da1c1c03a83b105ce0d4c69580c90e3a050c5218a7f09d617d4022881109d2051424084a6828b008403b88c105ce0ec4536807506a634ac06481430bea20443a98203004e25e4100871d14fe1ab4426889f04b605144248a43008a1c1c79b89b7101e41541518244828725e40138e470e3a1ab453f40b5816a052c01089790a0e01dc013800500ea0ec4129880d09de0a144608a6d0bee37640a18d9e829701dc0138005004201d41d88253101a13bc14288c1019a25144e588dd0bee367a066c707198902d62a1808d107201dc0fe802107620dec0668253101a1d2c2f28d4d0f9e0b6c29485230a4e37fc05a86e500d611bc6a7814b0bbe314c86485a082970ec44028af31641033601083b105ce27540668a530a6a) (ReplayFast.packedGroup 6 0x67c5328d5f0e96108c5348a39170a2792431c2f51bad217e0c483e506590bc61788897042d217635b8e0f0dbd055655b918a805f1dcc417830b0e3a2adc0aa802e90b7329c0424853950229c44e789e9192a28aa09bc2b106d220ac09b484d905636da24ac5a502da125457e484993ea3c7c4fb484596fa275a06fc2fd01bd203e1d082b310a1200e2d287cd0fea1aec2388cc11f2d1fd607381111dd91c460428275194d0dd62d983750e210c0e6b483028ebb0b1c474875c8fdf23b411447d793da297c52081bd14f91f363e6847116611f365988f6f16351f1635d8edf055d1efe034912881eb038c07a47958d7205323c6c2f316891dbe047808b1bb91d6e21985ca8e9316042398f5683f32b544118b9305b607e22a3c941187e441c2a34739944227d44ee8713008228aa378c6f114751c8651b871314b51bee51d89e70e3229d2378c71314e11b864ec89f70e322812367c065202e0a4c3e6464d8d6e1f1231ec0ed06ce169c0794607a1d23fb22ecc0ef19da45f4035458d97161b72058c0b10dc5143e5c887a3184a0052170c6ab0f121bac2878cbe85230574473408780fe021a114c2fb045200520d3c1a702fa0e2c6294229881a2142043c087150906be0ad808b1f8e0a447809037045206bc14e858105c21314268806b04de061c6c542e19f8e1a1454a429d88e21a147d5429182b60a4423883010d0a319c44e42919f8e056c206889d0fc60bd417086e3053a0a422b3c6bb0d7a24fa2b1c3671dbe3bb22aec8651cae098c0ae8f688aaf1d543a982a28a1b17442e683ff0bda0aa2283cd8f0392299c5e48a3889ef27ec2aa89fc89d70d5415140cd93f627f45a389f6809b278c4f289e9168e277a006c00d009a0332270c04d1b3d065e006804d032d1376006804d0f291336006878c800f0034026800683eb003402681f4874f01341d344c3801a01345d444b3801a013486b44ab801a01342ec4043809a003402141bb801a01340dd4165801a01340b244a9801a2172253c04d1bc111b6026903c88d300346d34461801a01344814459809a003483b4433801a01346de4413801a01345d543ff801a15720ccc00d03310156006804d00a90ff60068e7487db01347214371809a00346ec4363801a21221afc00d10990d56006884486a300340268a9a85e30034026886a85bf0134006886685ab0034026841280fb0034026807c85a7013442942c7809a218a02bc04d00ad0aa6026885e8547013442d4279809a26da122c00d009a232211dc4dd145108de010802c84071c8c5c48d4a837b1c4c5ba41718042276207bc60b01ed049600682f081bf0d14219834080773624581403985f2037c196403785560b7a01aca6b0be22942017cc3f10460b6c5c9400d929200344bc802f0e362562017c245001b2564017803712c200d401d80390c8a18fc4b289690996118c2548171001900e601b820312c1003601b8961005e00344b6897508da08da017c03712c200bc4ae4037801a25b435b871f00720db44ac894912aa04943fb803712d220cc4148af91b6a36ac4ba897d07da34fc07387190dfe0d243c187d718561d344b8403780720db44aa800d12da0f9c4a28949006a00dc304412580720db44aa8369129a00344b683e7128a1c7c01b8afd1cc616a44ae812512d100e6006896d04762534020871f165e00e44b2839504561adc47081bd005625f211dc00d12da1c7c597803912ca0e5411585a912d2257435b88e1005625f42fd8ccc807300344b6822b0b5225a438f8b29128a2cbc4ae8959007200344b68e6b129a01044ba81718e32252201cc00d12da1c7c597822b0b5225744b485e7001a25b479f897505620264020897d12aa2f1c4a6400d801a25643898948801b00344b0823b02e21b9c01c803b0de21aa4355897101861bcc3c1878912ea1c8c5718225172a398c36e86df209e255c3a2426d8cae325a11ec6e10dca1f8c35e86bb17124594198417182e225e411e8171048b1fa44bc424188e2039a0b8c241129200344b086e7007200ec12289750e462b8c005802d0dea25c406181711c36255c35c874708b21a12129cfc71635091601c803b04a509064a48039007609044be82b104d909064a480390076090413c85e5001a258437385eb0bf625944ae9063048909064a480390076090413cc969106609b64ba82538f121182120c00d12c21b9c1208965017e169412290630fea3b247808fbb0171091600689610b4a2e32120c639048a1c8c1208974848b18e40068961167a25144a4803912b21c4c61e8bd512ea25c441a86b915e2255464a8950848330f44ac4201809a17ac68a880d0b92172c14384e302d2367a006c00d040108f63878958801b003411dc97919ee2562006c00d0dce00e401d8237047625d43c486f30e16256211dc873017d08de4b4863f040700dc01d858c801b00344bc872312ea1c1c01c803b1d1100be2c2802e801b1b9c3f3800d040325942aa8d3683c31dbc4ff41df811a07fa0d1c3dd1039067e53582b114d90646370845715a505563b98ab717f5026e30e824a812f18a42c0847308e2248c65d409599da1602038cced0dc101364c2804d02aa26d2037c2fb197101b617983dd1fd501466b485b30b060c0a027c5b31cc224ec0d18e18809b01b4037804f00e2013402880951356025c4dc82b10966)) (q (ReplayFast.packedGroup 6 0xc3c1ca4207840e42d4005427f840e08ec85a827f1b821fec62481e10776363c19a863f1df20704214c6330016105c01683f305f61f947e383938d76057486e4335a26241c452c800b005a0bec3f286b71fbe1bc4214427f840e42d45088d8e83d307a413f823b0a2600b20f4c27f040e08ec3198d8f03d2415c8918c650ff107a66c7839522623f7419a87fb0c7e3be40f489e2866b3f748988335222e27fc35b8af0866b29647ee897f1fbd09fe319874b066a29d43a68a7304fe0e4a19ac74b15261d3431f8a5d066a0e4e4308d8e866b18cc52e827f8646363a103c633040e363c31f8723152609fc3a5874d14ba1c7c050832392e62dca13fca930c7e1c1c11d89e30f5a28da103c2070e4609fa187c1af2122448c7e8876704c6257c4b98745127e145c87f427f94b218cc53a871f14e2363c51d897f14e62dcc0618972840f18cc6c7871f0141062659b8bdf13bd05e666c84970a4e1d020b2d0110a8615141918014829b118c25640af80b64032018c0af0062289c41a814d1472059441b8a6514d620ac537836d00b608ac5338ce10ffd05960578031144e20dc53281650c8228e441a8a6b0a7600b44158a6f1242279438c8de90985059605b80af0062289c41b8a65147220ac86a88351cc905360578031144e20dc6c7882b016e435453288351d5102de0578031144e20dc532882b106a02dc38f87f302f205940c4802d029a37bc4fe41898d721c7c57886851db611c440a81891cf21ba20b2c0af0062289c41b8835105629bc4f2827f1471053605780b70fe61cfc66040b7815e00c4513882b106a20dc51c8a6514d629bc05b85a502f21adc0b289e51f8629a44d9814c82cb02bc0188a27105620dc532883514de28e453589e507263f0c7f88a68816f02bc0188a27106e20ac41a8a3914de20044f2837307263fc413f409d9ad2013c5a84031815e050c537809d016e29ac391883314ca0594020864d08c62e941f38a490062295a0b2c0b714d61c8c04e820703860592103c0b714d61c8c5d2809c82cb02bc05b8a6b1066141c52b40b7813a27940a18a6f082202bc49087b505a221040b2820714ce1c3405b834d13fa28e45bd837514ae29240e487591daa2f243278483013e05dc37982a3042a0b7a0b2c411015e050c3da8841013a1e241878a66816f104405781430f6a210404e820714ce0dbc51c8b7b14ae120c3798211016e0fcc273851a816f050c53789e505a2104405787b51082081c533809d14722dec52b81bd0eb2120c379821504221f743ed8247175a19a408b89210f8230ac72c8415083605bc274853113fa0e8c0b282a315ce01741aa80f9018e02da103c30f013b02bc0a189e513960d6404e883314d60cd453387890e1a0b445378921175a242c3e08eb310f61d5c15182c7112a081c6438e5907f20b7c2988a38840f02bc4198a6b040e1e9a19ac9e5015e02744198a6b13961c7c46a8a38813b050c20880af10821c8c04e83350082193423884238d6e344219ac09d139627945338335001600b48968a690f1e1aac21186bd1472200c3898b7514ad108e0a1833514de27f470a8a67015e29940a1833513ca1044005802d225a29a4355878f10821c8c36e8a39008a1c4c5ba8a570a2a03e43044335882202bc0a188410e4629940e089e506b227941b482f31dba3bb451c819f81f22e8204ec9e513960d645328411015e050c42081c1149243545378e6f13fa0104533819f03fa2d0401682f51472011438983690139067e391812e828702bc20881430026146c4148a650fce067c4f28a8f1396014451c8e8705621f9c0cf807f0f121e2c5334143815e20a453287e7033e27940a182b10fce067c03f878914ce1c7c3c941439d0e28e2057c423015e299c35b871f192242d419083350fc902be2118a5713ca1f9c0a18a6f033e28e438c80af144e120c3c48e87163229942238a688847050c5378a390fce067c4f280af144e39a44e5842306d232445968d3d17d1108e4fe814314de39a40578a270fce067c4f2842310cb22a401644239396050c5378a390fce067c0578a271d463ae453285e50045050e4f280af144e050c535842300b62bf45b58a670c620e4c3ffd12d14d1108e0a180af08460da45b58c9102f2299459385af17d207f44414423828629ac0578a2713fa0e4c17d911716e629a20a1c0af144e1c8c6d090b5139627f42118a651a262b8c51c8a490392295c6ea89a7005a295c0e48a4913fa02bc51389e512422a845e38c3909de1ffc65985570236050c16f47ff8f6a248453484e11c3609dc7e3820e823732cc2ab811b05bd108e39189e5015e289c3348e6f149228e47318a5715421d2c11286a90d6e1ae45338a690e26303213fca6914ca29ac03f871920b502be0578a6b082209fa057cdc914ce27943f38a39015e36dc4e5842306e62f045968a6519e6295a211c7e7015e36dc21187e707c202ba211c7e70f6a29944f289cb1b92299c3868179147202bc73186e90a763cf2057c0af10ca299a057ca3914da1ffc2118b2b16d202bc1b991a90dce072452b848305e645aa3ffc3771b461ffc0e48a570b6a25ba211ca3914da279438984110846295c241827f06da29ac3c4839300de0844379442394da108c016800b16661c8c1c9442394da0984536842314de1ee402d8afe90cb3724536442394da) (ReplayFast.packedGroup 6 0x16a45b5417b856200ac018854f14be19148b790b482f320a42d78b6a82a3054402c802d056237ba0a8cea300b105362d4914a81b7016475180da826b17945e640db80b20eb406d412995ea28f206dc02d1ef220a44e180db005633f460c8d1b14460e8c4fa80d305ce312418940db944220a401880db10262dbc5b590b50b5239c46848a2481ef12e4258825109d5036e01689f505622282060c1590735024659a826302ba1d1436884cf002901ce7cb8d6f1635016603980c10e3e32b40608073012201646898a8b0e3e28cc06d8a44812301640488a8b148a030438f8073146632b406dc9f111aa275a048c07301822c7c02080910d6e1c7c1908e4d08c6426a060c0730182036c07b8d13233e413207bc0911502298c5228a55017e34e401840db950201cc0488a63148a2a1c06d8d1320de02fc5ed8bc881b7024480e8a4510962a2a060c09100e6036c5ed80c081b702fc26580f708e219e47b7829081830bec039809114c629148b08d1316e63f52039c09114c629147f080db150201cc17d8b73205227c43898c9a80e7024406d8a81203a016406089d714c629e409a9087180603e4039836905e63b7477640db80b203045ae809113ae291453c8fe10d6e32dc843867700e6010461440c18122298c02c81351b422e944208a5501820104326800b08c6287c1ca90d5184d03060488f6680b3024402c8a8102a203041f08a54818301645228a81012203045ed918c80b31c7c060836d160e1ee441b8a8b0e3e200452280590b6604a202cca8b148a27c438c8a790e3e200461486b70122275c2dc804502f601640a686b70e3e0f6c2c08adf01de1e1a02cc6b70e3e15cc2ba83db00b201743c340c1948a030406d8a79026a21c44eb817915021adc3dc8c2913e205ec65b88e082f72a2c38c8a87170a3cf45c741798182036c04881518f720544545413581221c8c38f826b1515036e89e84f0818302fc38f8635017e1c7c0608a0906e602445b68a8b14f21adc1ca8a5514c629144708a871ea627c470e8b8501f22e3c4cd8c7104fd030604880bf16da0e542e7409181221ee404880c10082036c4eb8a090d6e1c8c5718a79026a05e42d28c2d0a1d05e60f08a32826b02443918ae301b6275c0608041141200c409a8a5521aa38aa09ac09101821c8c35b8b910b4a34342488d1081b70f9c060c0910e46070c048872315c6275c060883515ee398c5048a55017e435471580308183275c048872315c628cc060817b0f9a2cba060c0910e462b8c53c8a4513e20304576851501f22fc2060c0910e462b8c53c90d5204102465228a8b0122030409a8a79017e036a09ac0c10e3e04d42d68b2915fa0ddc4204135951629144f88719018229e461489d7008a35e4256847708c638041ed87831e8504a653c80dba1aa433c61e40c1951629145bd89d701821c7c5998a3311aa27c2060c09114aa29145408e2316f6275c2d489f1008a03041828b0b14660d6471089f1151628cc1688a450e1624e44228bad1dae1f0414284e918f60aa2061c359024e04a462380cb036a09e2060cb7b13ae29144f8804501222954504835301a63d340488a550b522dec4eb80bf0062153c50480d31cf63ecc2ce8477148a2a2c540870b16f6024465481350dc609840fe8844812307a41f081e90a4a169404886bb0d7a3ecc85086ca81231c7c0f485a51516036c06181eb08e211cc0488179018107ae38f8a8b03d232dc06d80c30b4a3afc5dd86e3102a3dfc13e40db94f229142d289f1150e2e141b68d111ede33043a580b901b507a62d28a8b148a28cc0f48a7910822bf47118e8713e107a60f4871f16f63dbc40141e99ede07a473185a503d619fc6478edb017a1f920f5c1e9165e2b6c1b48de3022107a659786b70f9907861ca86610059040e0f5822281b711c476d87bf0ee102ee3ba87f0815b201431981e90476036c1138d8f00220e5438f86b71ea602b40f0837316563b7440085b904fe0f6c3c081030a06177c5f380bb17ce19b44cd427f80221c7c1b988010b72176c5e184ff0cd502ee05d8039086e13ea056c0db1b1e0e5401680ad03d1089e06d8a131b1d036e06d81e90c66363c0fb827f061e0c8c17c8471044e13f41c688fe86470c3c13f837303ee20046fa8ef71a960c8c2ba8577071a177c45b900b011a266a191c37320fa0cbc02c86db0b010c3e1b987e319da41f47d383d90da63d6213fc2f5078e2bc4676907c83ef1c7c0508d5d0d9a2bc206dc1f71b1d020604086b70e3e036a0fbc00b03ee00b213ac7e3072507de0f4863306da100465b82fb00de07dc35b822305660e841cc815d07923c0475b423b8c66363c07180f50d720c8c7bf87e5005a0be400542078082002a0f4cd8f040e00b40f49057233e002a0f4d071040e00b431981e9014202fc7ef8ba50d561e3c00081e106d20bcc76e91311dda09d438981bd194e2c645d68791123a29640528643096507a6103802d03d22014420804100a60782103c1e9100a210439181e9100a210411d839504fe2e94103834b06d207841dd905708520cd431f81c11391081e1ca8ba5047632dc400820703ee037a103c633061e17742f190370bca13d42ba8e3b040d0c3e17d88b702ba1b04776427f835e18cc8488fd1224601a44af87f90aba1794103cbc703c107a631981e904fe415c6c78207005a))))) (q (q (q (ReplayFast.packedGroup 6 0x28846b480a9006228a44718029001a288c182912305f6013c0394029806a28a451589dd0e2600345118911145a2ba4355878f042a12945ba880d144a0f0c68a804f0aae00a44e140a9806a28ac029802d144227743898d69008600345118305196e1aa40488a2d0f1e2dd4512804f1f2e116c129409185f606bc8918fd10cf235bc71980911e01010e5178805001a288c515803514522104510853b227e1c2c51289dd165a16946e18f3d166100d61828043016e37bc016912d144241045bd8c49008628ac05b80350b5e37bc016912d145a28bc4ee870d163211dc8208b7b0b3a270c07c8045060a049c65880a8816f344c01a4043806a344c1dd8669060a05a46f7802d02ce02dc89683110086445c49689eb069a0b44386813d19921d5c05487c1107a39642fb83fb07f20b4c154896b111622443248509038a2eb41ff85d11dca0522021c03502d2344c6f7802d060a059c8968e2d016e0eec04989d3150631240218177836a0fec20b4043881e1aac4f68931191e031c520899f06262c64252847d008505a601a8d1314fa27a4010802d225a0c4453d874d133e30aa0b3c5af0c16132c14e8edb1f8e057201ac00d017e29340b3800d144605dc3918169006905de0068a49144605a45288ae3229d05a600689e1060a1ed4318905d225a293a0b3c00d178e288a0a8c44d08b904f61678758801b157c00686b7017e04f401840db86660cac06d82f8801b3304006413d8d160032092c1cd021204f207fc0150a86195c4a540cb89da15a2054cca105c50036065803101521c7c07f800d13ee27ec5a38a00801b0034054871f01fe032c018812502a216d456c8e5b01c505464e489c5168e273a092c8f9006103fe0548723019600c4006855f100a09845bd8c49024a396c33182fb16e603fa092c0a90e4600345bd871f0e0e032c018890913ee27644df8a0514023b3c0a840a9819600c42f8800d0c6a02a4571812520d21ae465b90ea824b003457186351bde00b417d8b730249058638c8f7c824b396c07fca2f108e28b2054c00d0c6a32b405440e394423ad451240a9819600c42f8854f015227dc4fd8645184e2024231874b07b62f2450040a9815200c2065c55f001a02fc1ca809f0e3e00b470490a9195a032c0b88021121227dc50189f513f626fc1fb8b410a2615346ea86030eaa3b540dd40cb801a157c05f871f195a38241ca802d0d6e16a4328859915c606448668def0df207f44248170815302a472d89c2815317c472d8bcd144902962198124810730f451b84cd13ed00a664f82de801b157c0148031072a00b405f82070abe00340148031013e02fc38f8395005a1adc2fd880d07460ec4834880919a20bcc5c78373065a118c041409f817e1adc0714029801a17ec2a7890d001a17ec40486390a9e1724271880d050e172c0b4809f014a00a42248057117e11ac61e8d9d181229f410084a116310296006854f1f79027e2a7800d0bf615a439187b50bf6202431c854f0b92138c40682870b9605a43a5802908c60a8c1008cb50dba22144a181f10d761f84052837f029206dc003405b8152059c0a4400d801a032c0b083771476157c0bc86b914b202b4680809f14ea016c5e4803114e2038e1ca80e312550036065816106ee003404fc8351d6100360bc8a590abe34040568a731476249453a807f0e9a016c0188395005a027c0bb8c2f12ce129c1d98f3505521acc4f386fb06be03fc006417982c216b406583770abe08ac40080bf0e4605ec01841618196157c0b089ff06e605e453a81c3006202fc0ee8d0103c229cc3a6847f0455078668180be83bb157c0e18031017e032c0b089ff06e61c7c35b822b0b72347c78341c382f205ee02d8a7482f3032c0b08b9513fd05862af816111f227320b0c1790061032e06589ff1452157c0b08179872a08da0b0c55f18a1032e40280cb00821c7c70240cb8abe02fc018805b14ea1c8c2a78be514e228a451d892502c227341b4919b013e3a342b48809187220345a086af01960a1c0cb41618abe2cf40568fda80b705844ff805b0be22f1c5144161900a1ed402d884102c231e429687af14e105863da805b145228ec49289cd13ce1bec66f8a711d02054202dc05b02c205e438f8a710a5a002c007802c82f317c42a781dd0a5a174c53841618be2153c064cac10ad5016e2f88809194229cc35c874b101a0e8c2a7816100b61c7c1ed80c908c6451c325907c82c30dcc2f88809194229cc35c874b101a0e8c2af81610b5a14b4538871f07b643cc0648039228e11bc7364161947608ac2af80bf00622f942a7856b14e21c2c4f387b51d022eb4759855f017e00c45f289250a9e027c2b4880d194211940b982a905460d7c1f5851080b7157c05f8a651476153c2f88a710b821ed45a38a590ad62b041b98aa700b620020a8cbad1d6612aa06dcee700ca44da01ec05910523de406d815102f215644148669007a27dc770802b147e00c40b08a3d16d642d45d887072312244a0b0c82902871c7c85a403d9ef205ec4df89f9121205840a181c3007a1f1c2d48a030e0e1c7c4ec8a01008a2c6423b847d0902167407c80c2838726fc4fd8b471402337c4ec417b9ef220a4770802b00622dac1b482f30b5246a46488eed17d203e40fe89130e6e3c7c4f1417982a2016441482b1140a3b840bc8a5102f6) (q (ReplayFast.packedGroup 6 0x27644fa8b0f140903c660781ba819307b472440af81de33b4101409d8e42278a048c3210b9101c633886730a76400a030c301208500d60068b5880671d0454c84c7177601aa009c2fb16e600cc1b68369002600ac02c82fb01921f940d781670d7a1adc35d87cd02ba01842058035002a401c5b08e2d0051018635d86bd02ba21446ba8274806b004c01580590192059c17d87e500660da435d86bd02ba06bc2058337002a03145b0857919ea17945c4880d196a0e8c048403385f603243f280330d7a1adc3e288028067032400982fb0fca00cc35e86b70d760abc05c90a1006a1ff403085730521018600982fb01921f9435e86bb02ba00ac2c086130c2e3c048288e3b10822e2465a858f012100d635d86bd0d6e0abc850802b00b21aa438387231d92304c2c080f10bca32843eb40338b5e37e42654013806a016417d80c91f8e1f9435b8033007a004c04e8802802700d402c80c905f63f1c3f286b70562267c5b987a900fe1aec7488033002600f40188d8f0cbe126482080af00c20844066855500e2179440b86270b9613642a581410a561fba066c9e3146e3a1c52f407180b20ac401e807f200e0ac4820899f1fa602bc030900900e2043c1b78e87069a0b4410a8341147e24543e083f30e2e12a2057ca7314e2296435590ae80e340240c4810f0e963a1c1688821138a0e8c4ad4061933e3f3c7ec9008806b00d4896836d16a601bc20082fb00c21f9435d90c9101d01860f98d1907423edc1e58018806b44b401a82c3019201844cf8071010229f453d905f1479020601880710bd620144208dc1010203ec5414081900a00c44cf80710bd621046e08b1908ee03342d280af01021672066c99f1632013432f90410c620cca038ca75145229cc538863113cd018601a82c3006203243918ba500c23aec5398a3b14e201c42d2847a80e329c435589cd147628a44928b8d189227fc4f383bb19661bc40bb8ee5175a08da030c0310bd603243918ba5058601842d28071171a1454040c0f9010227d44ec89bf17e227da030c0310c7217ac0648723174a00d416182fb019a0da476e8eed01f2018488e40cd858600c42f580cd01032f1c0144035806a03242d7871f171a020201ac0c907c216bc01a8451133e03f44fa8ecf140a276489682d1193a1ef207ec0c90b5e0da45c686c9196d03360668a00819344b406440af815e0162064c0c900b200344f0839501fa046c20882610b520584166c00d10662b945b5803513f105860068a35149e294429b816084c3016400690d51c960034525841116a23c2208dc0c900b203f40068a4f072a288c130836d00de43541088ca114a224bc04c87071fdd03f61ca80c906ba01640068a47149e2784018831d01fa27e41668377221229441688a350e9a1c6488f40fd872a00c40648059039200343d8835d063a291c52780fd14a21d3455091091c122eba07ec3950062032402c800d1066465451a89c712260e5401880590bee00344f0891901f203f408d8a0b2211046e08d8aa0863b00345238859063a437c1bbc833146a293c02090b5149a261c4d4435d80b200343d881c921aa216418e8bc713f20104853431d801a1ee451140c9872a00c4402803d01920c741618acc863b0324896831d056201fc1ae8a47072a201401e8d97058629347818a3486bb032418e8805007a004c1ca80310bce363c0414229811a022c114431d872a0724402803d00260ac40188a51173e281460d8a74819300cc402803d013a004c1588395058632dc7e386bb02221fd47d987f71d7217940648a2314a2292c51a8023138d0326018854f01920c745cf40c98a9e03242a78639187a27dc5e589c486b7179c61e8913146d0cd62428468866711dc7e58f5114bd0cbe0168a1c864f33b404b4321897212c427543118e8e1d0c29181fe85c70bcc89940978b02025c23986db20f50b4e3b086b9059f1d0c3a08517186d0a7636388fa81d30d9c179892301d2452204ac62908e60252145c6bd0d6e158a13fc6bb106109f6175835e84d710fc21d882f006d096e29c882484a7082c17b832b10aa09c211dc36505e60d0211bc4b30dd5089e1318b6284273e942cc42018b463612042c0e1010a0de20f8c36716ae3f9c74c41eb8fa21a1c3e941e986d60bec44041dd880631020e6c9d1021a1eac17f8f7b1afa1682018c03114da27943f4871b147107163d18c92838737bc4ec41b785f22a42038cb2f0b4a3e5c2bf832700e106461b9816c82f73b6c2be857b01c203ac23986bd1f0d05e6239888682d32c5c529413d86ba33a2093c5f70bea1e241238bad07660a8c219889b07d60d542e882ef15ea096c25e88070a121eea05bc1d306ce0f1c200843f10720a2a054c0b7015229fa05bca7106ea02fc51e8a4d14ce00342f3863915020ac461e8a7c81531fb409380b7149a2a0400680a8824f29c405b8a4d027a299c2f38639024e29fc158858a827b02dc05f80a8824f0d6c4f440b786ea02a64f4835b14fd024635e87e312ae083c2b387be80e712c42f785c8809f0d942a285431382127a021c5ff042500a611b8035009e00c45108a2b001a288c01485a5144a02b40218bc90fb60244516878f16ea1c4c4ee404f806a003451180290b4a28945108a2b199e28a2014ca21145600d451480a9006200a46678a24805300d44028053005a) (ReplayFast.packedGroup 6 0x277c04e8bad04b602a401880af8bd6004c01683b3154a0aa458a83ff0b960dfc356843281531694008837301e603bc597873f228202e204ec0110c6618e40fb80308133017451b801101022b7402685a50b061252040c013005a27dc029804d80ba28dc0088013005a00f46b0804c80bb0044009802d00ba28ec01e8bc100990176008836d0cd2004c016805d157220ac4268e07006204dc2aa89f705ce04a4008882b1921017602e801106da0264009802d1bde331c4fb40718022004c0168db70276093a02ec011002600b402e8db7106a37bc1ba89f680bb016400887b91482267c4ef8585147a24541b68669002600b43c48def13ee0bcc6c38247175a096c759860700d211cc02e8031061e3c048cf8581064628fc7ec8d7523560844129871080bb18fc009802d0aaa17ac3ad404d800227da015c43300a1008600089f8802300840148021002600b4663801105620164015800d023500468cf807f0022024c663804d005602fc018805d0bce31da02eccc7005602fc018919f0022024c0268021002600b43f3805d167a39740e48d8f01c602a4338835b187a38e429c811f146e2bd47948c2705da0bbc19a405d998e1c1c01580bf0062467c0088093009a008402e8a3d146a28fc5a88a370c7e46ac07c835a80bb331c01580bf006200440498ca5009900ae07e8011805601640108cc700e202f4056919f060a0134009802d06d2214c17990db00221ce404e891f0906271464a89de8023331c8cf802b00e202f4010801321b61c8c01688530f1e049c0088fd904222b9c6cd81ab015e04bc45b8eef00ba456470f901909aa177a038c02b00b200348cf8cc70042267c0af884102c201c4010802b1082331c0098059001a467c4cf815f06d20bcc04090b517a60282038ccc70042004c4b1402b8562331c010801312c601348cf802b006218e40388cc70562267c03f881301ea043c0668555199e3f4c07d89c480e3467c158807f005601c20b0c5a516d5049e02c804d0062331c009802d004202b442985eb223a15546678779138a3254510411b817e288c86a8b4080e301340188639004238c42f388d900e22d0a028c50d0bd21732026c04d004227fc4f38a2900a229d40098864809b0da402640518562008402c8013005a01341b48050809b00840938a59002600b451483f7009a279c1ac892502c229c408d8a751d020b44386890b0f82105420d816f050613a41d581b50eba1aac3cb84dc823700840b08a71024e296408d82b100b202b471241618042004c0168161040e29d20b0c71f004228a44f3804d11aa28ea093c021145201344f38a3b024e05b438f8a4b001a016415888d514e9049e01089e7009a28ec5148013005a02f453a88a91e3e27fc0fe8aa7025d046e010811b14e21f6c0268a2913ce0d644928013005a049c53a82d10e1a0fdc74086eb0dda242c3e084150836085428584e9074e06d41a841278042046c53889e7002600b40058a3b0de202f452c84831632467c539411b8042004c01682070e3e008451489e714ea0b440268801023629cc03f812700b21d3437d87bc824f00ac018855511aa2ec208dc0210026341c0164051800227fa026c021005200844e68d690d4a004c010811b056201440268a590f161c7c35b802b0062244c69380f908ee3c642ea4051804201344e680bf006229c4216852c809b046c01089cd00a2013208dc021139a01640068a4b005203f6010830281eb0bcc1b480bd133e004c01680f513da28bc07e8b9f148207040228bf5074641cc60340f586d203d451080bd0042046c59688131081046e51180bf094600c207ac3691ad20084352801301ea277c4de853b038219dc31989290022028459740f59ad2008435280f501f627143c48e8681f7004c4a9802c81eb02f46b48021002600b45158a7113d229f407a8a010d4a254c4e740f5804227a45388a2b002600b41d2834d190242ac67c89ce817b0ac402c80bd0e46004c0168b2f00420da400540bd801a0084009802d1446292c05f8d231681013601080298026283a010c013005a00f40068029009a00844fc404d805200f400689e1002600b451183ab07ee02f45bd89c706b20134014803d017a16a416640bd805200f400689e11232288c009802d148e02f41ac89c7195a4654383883314a2455c05f8a4d00621ec40e4811a817b00f4006802913c2004c0168a2307560fdc05e8041009902f6014803d001a288c4f080bd06d2291c05f82e322a200c205ec03d001a004c01683ab07ee4654419804d98be2942014cd130b5e00f4009802d005203ec6f7804d219a070c370911114061ae409389a30c1603d476d87e503de02f2093c2d112121614009802d007a0eac1fb803109ee191420a834b0456046c500404d81f600a42d7804d024e2e3438f913d1db101362c285af171a1c7c89e804c824f0dd4009802d007a0eac1fb85af05a22e34383871f227a00c43228555082a0d6448089cf0237049c5a040fb82c2004c016803d219a05c4009802d007a00a401086e113f62dec624803d222203ec5014029823600a4018411b8b5e004c016913d1bde2e344fa4029944216bc08d8a250b5e00f40b089f500521c7c35b8db51a2105862d782f312662e3208dc013005a403c5a38e71171903f65cf835913d903ee689919f002600b401e8def2152))) (q (ReplayFast.packedGroup 6 0x1cb412b805083530b040d4803086e739fc5ce90fd05610dbe1ac80b886db3c2c02c43698152318c057435d8a5e02221adc05d066f033405c43358fbe171c1c4402b8e6a172412b855b00550cce1a58414848b0fdc17383811de6091412b855b08650c8e19184b90b910c8e3f081e705da10ca11ac71504690c86050874d013d090e2f485ed08c1071612181c483031b0c10f818085732ad415c82fe80671b1401941cd803a07320e4c6bb039101960328396863b1704333430f8b8218b2181c5c10c5d0bf62e0862a8033170400c401b8b82006a17bc5c109ad0b362e084d28063178401842c18bb600c2158c5dd006105760ae8030854b184c01842978c2e00c2148c61b00610a2e2eb803082af055c018415b82b600c213ac61500610996262803084c31864018425b8cba00c2129c6550061093e3298030849b194401842478c2200c211bc60f006108ae3068030842b182c0184207899e00c2101c65b006107fe260803083ef13440184197899200c2012c025032d07361b381cc83df007442e41e98a92152a04bc629012d078627288ba80e7153c039403f81ce00fa0ebc36713a1050e1e9814283ab2864819404d85fa01320e4c2f90515070e4e081e882eb1ae40ba41bb85f607fa0d7c6bf1a7506ae35e82f6834306846f340d781ae02e20c8c5df006106262f1803082e333dc4fb416d924e16820b4c6bb0d7a0442093c09f008202e438681268027041c009416780020172006c00d1df90216006808482c300340b4415f801a3f020a8c00d08a505360068564828700340ea413b801a3dd209bc00d17c104be00685ba825300344bd4127801a093208fc00d2171046e0068db8821f003413240fd801a16f207dc00d223103d6006900081e7003480940e3801a3efa06dc00d0d3503360068cea8183003437740bf801a16da05ec00d06f102e600689ee815f003453b40ad801a24d2054c00d14610296006884281430034542409f801a2a2204ec00d10750266006883e812700345464089801a290a040c00d14c101fe00685be80e30034529405d801a281a02cc00d13a9015600687248083003453f401f880e007a01ec00d14ee2a3452985fb082200f43198639006201047e88be102b6178c2ee880d09921cf45e18c8904c901060068a77151a010401e404d82262dfa020c00d14ee18e40188633151a294c2fd8b41052e0cba01ec00d14a617ec6ca89350e4e1ed4404880d0ce20ef427484e0806b054437e4029801a1fac126402186020302009c0dd0189004605984b909620292006c021198e00340208030801b00a40098a5b002200840068bc114e2013401e8a7d006a01642f58dd0808300a401e8a7d002200840068bc114e2013455c805913d23f0c8cf8a7a802700840068041015200a401e804114fa0044010800d178229c42d2858300b2004c04c804c8083004401081910019004e006801100420dcc009863300aa01045978f510c7200c437b80a080ab00340108011178200a402a8a7080830044010800d178202b40208d8e80ab0044010800d17820dcc0b68035015a0162014c029154e008201ac00d0042004441583dd005b18a440f4029809a00b40088021001a2f04044805906e62cbc05680290e2600f464d919f00fd00b60088021001a2f04044805906e62cbc0568029009a00b40228713007a297c48e8a590f1214ec6f48db11d660152016c05d007a0044010800d17820dcc0268b9f139a00d4016913f1df2200201ac05d0dce004455c8035012500b601e804d00521b9c5cf8011004200345e0805d139a24043c4871300b244fc4e48081013a00c40168d1480bb01c40064029802200840068bc100ba00a477c8b6913c626f46b486b08103003405480208053017401e8b9f002200840068bc1009a00a40188df5227e273202ec04d002200840068bc113ce00f44f6853b120a339c02e87db022e1b9c0408789094a326c37680930f8242b402c82a500a9017602e81170dce00f40088021001a2f040268081012601644f189ed13ce02a404ccc3d0bd600c2049c03d002200840068bc106e601346b8882b0112075c59687070582297c52c853b210502060088021001a2f041b98081157220ac5968d8e810318cc0088021001a2f041b9801300b202b459780a1125101760268585002200840068bc1168e2f2401880ad00832ae402c403d8f72004201ac03100532d1c026400d80220084014803d001a0ac441a804100b231e405f8034805b1d5c5d680ae801b00f4049805d00b20034014804d120e292c6048031013e00b202ec01100420dcc04483dd0f32425a01ec01100420dcc01e800d00b20ac4415808907ba036c36b9096807b00440108b950052241c5288021002200f402c808903ae1c1c16087c30e96425a01ec0290a0229440148a4b004201340f0802d949e3f0c4f040298042004441b8143004200f400680111616013405f8a4d029a00c2010c02901020174009802d004200f2040c3e100210176006803d00510136009802d00ba013451a800d007a002a02ec011009a28d40068059011236cc008804d146a003402c80890e0e0f741b9803d14760ac45208ab9006231ac2f388190f1215a455f85c90a66112c26f8b1315ea2b5a026c05d146e169448a8011009a28ec0408add06e6160c5208b2f00b21c1c04c8a3d0f12) (q (ReplayFast.packedGroup 6 0x1d443a785e50049002603880390fba02843a580090642027c05280930ea21d3c0804009998e1ed4041807100b200e405480b906b202bc0e087df015a002420b82871e2e106c162807f06f2028a03fc5fb08b2318a004c04100fe0834182808300e202e401c80a9015e016405080ad0e960fcc1fb832f0156002404940ab916a2d5c2f2814102fe0f6c1cb400987ee1f7c3a985fb1f7a15ac06880ab0aae11b443688bd0012079447b846a80ff020c0388059007202a405c8359015e07043ef87dd05ca1d2c7478041001a0734383808900fe01140f081bf01263ef45ba846301022fcc37141e1882e0e8c85141cd80e2016405480b906b207043a586e508c63ef404981bf082e0e8c85d8820837f02a41f983f703e20cba0dcc291072d03f60ae80c4817f05a41574083810601c417280bf0b4e04347d987e4817f020408b80af010601c406087df011202fc5e4804105860cbc173805d019705e407440bf822e02bc0418071018200e43a5809301320c8405f805d05d20bac12f40bf8f1a23cc0e483a3101a08942f286d901f902461068546810700e405487dd05ca02bc05080ad0e96020c0488093017e179427785e70bfa208440d9043014a00343da80a301960fcc1fb832f021a32dc7b783490d76088c159817382ba0e82065c27b074602a439a8283095e0d2c0188141070a0cbc1c58e02817f02440418039015202843a580cb017e09dc140828502e61d4404f87df0e9615a42318c150fbe15a4231856b0e960a0c183805d1d8a075a0b9c7df05ca0fcc701810d05fe0d2c05c834904220f142b49031047d032e3ef80ca81ab09247888398817f024c08b80a90fba02bc3a580d5004a017405f87b5014a04064378375065d02fe3ef80ad0ebe028c47588ab037e22cc2b58d8102e6190c320841708320d441628360804b024c3ef80af015a1d2c17382e905d600943da80be804b0cbc05780a501c62074788802504c1035604980a905ca02bc056874b07e60fdc197810d05fe0d2402e821101aa1ed405280e3103a0f5478883c509fe1b9437187070d6e2f5402040d58fbe02fe06a80a2804b03542b580250ad1020e08b80910106017401c80a10126057c04087df015e1d2c2c480bf116a04042f28c22817f03e40578081039a024c0af855f01521f743a5832f07ee0d9c6c080bf0f6a1d440528374817f02a405680a305020a1c05f8d6916ee1062080c5870a1622d443785e5014a15a464287b5089e0782041c15f010200e405487df015e02840568d810106234c47281b9039a1d7c08085870a1614fc24d8c850ada19bc1838f248203057c04080af11e20bac17487df015a1624080887f06c6259c04441cd89de13b461341b98ea21d3c151408382be00e40548081015e360417582e9015a0d5404183b7050207341fd81b90831073643e81011c39020e173832f012602b43a58083014613bc23340a380ae23ac3af40838f6a0c140af80af01c617940414091807202a40578e6f00ba17ec1b383088073028c048826b065e00e40498071015e17ec173805d06d6466201cc32f05ce01740e4836b00e202bc1ee8b9b00da03a4063820b007211bc0e680810536099413081a884d7024403880a3015e1d2c007815f04d60f8404985fb06d60c263ef87dd233615ac406830900b90f8600783cd103a208441785e504c2027c074808284d7024403880af0bce09ac467814107b509ae04880710146045c05080ad01261d3400340918122028c172826b065e0b9c1b5805d155e03b43a4426b8122028c08b80af0e96444c02e82e905d60304007825f204a024a12fc081015e02840568d310aae02244b383548123028c172874b012209d4152825f065e3904173805c8123028c1728091065e0b9c1b5805d155e18a431e8f570126020421483208123179405187df014202b4889805d05d20bac007815f04d6233c0498755012109ae051800f02be17943ef8c7e81471f7c3ee82e50e9609ac049832101460d9420185e507c210b61b28d8711fa181c762840f010210a61858041054a10465a3808888070b941b28cc700820ec48d48403081f331c5ff87f4880702040af8aeb01110ec61b28d870c0e11cc2c08ced1981028e135809306421f7417280af01420174173832f0802028c1d885eb0bf601c41ff905100620e8418584af0492003439a43b1814609ac02e82e7065e024c02c87df015e02841d88bcb00e20ffc6268f8a87ff3d1c2c084711f8e05721f3c735051b12bc16040a384d6017404980590fbe02bc050828d014601c2146c5e500ba0b9c19782e5015e1d2c1d8825f88020a9414b8f1d20a201ac1cc828d04be09fc0ae43b185d60ba404987550fbe02b41d843e1a33601c21d8c6390123024454f809284d71d2c135832f05ce01741b283dd104217943148abf00e109ae02c82e5015e0f3420088cf10420e640a08d0b0bca0f6c13583cd1042233c172840107320d9402e83b104be0ef21edc7df16910ef646f815c876317943ef8b93179601c21d3c401073201bc4dd843d1a3233721cbc26100d507c60f88be8872b20bc830439384b6080c00a4387903a206c1308ab686ff0d4c02c43798bfa243a1bbc0af015a02047948d81090a13aa1bac2e700ba1f7c05780ad103a248c40d85e504c218e419141a3905e068a028c0510b8e17140154051870e) (ReplayFast.packedGroup 6 0x3aac3f086b30e5610cc1c441438002024a093c093023b059c197408581ce021488040139f4611c417c85a71f463bec27f830f20ca05fc105801282030d9c76e81d68013002408082f300b9002682180088203002402980d0818b062415884f5214901ee1808015043a30140b94077929e096c287402582c20102004c041004a01c4050800900ee0cbc03d80d5162e0bec65b8fc70d7605a43fa815d018a0ac41018393023e3e62062cfc7196e1aec0ae82fb02d2031408d83250202356208dc2fb196e3f1c1de88ed072631a418d8188822f3ae440e810184c23c4203dc077065e02e405080410d5600340128071001202bc20082fb01aa1614007805915ea153c2a88117023a2f5437a8713023601ec0808aa8823b084422a83488237028402086ab001a02b43a581270dea046c28586710bca17ec1ca80928237122446188c7114e0b545ee8c9f04f60fb208bc0710aa602b405786410aa2190c13c88f7011104061248c8d07322f5c04940d5a0360202067c0d5017101de05080af0012009403880cf0152002c03b802b09d213bc1b38c6d00b1033e0058365005501de05c80af015a002c015836506ce02a40df80588057010435582f302362b0c20740258e9600940158093064201dc19780cf1982002a067c0cf001503563898088819f1f8c21683b081831c7402b842280ef00ac0498321004a1d2c03b86b706161c747478f1d00ae03045c881dd01aa033c28740d59d1e1c747c481ed043a01ac0a7839c819f022c0ac80c907390306185871d00ae3c74747871d0d6e10043b781ef01920e740ac81530f46377403590150a321b3a03bc025014201040068077014f020405c80918d5601fe0de808880ef010405c80890e262f54108840105f601dc65b40578d7611c436e402b804a1d2c01583cd1d22208441785e504ea015c04f407782d20d2202bc0af0c7200ba015c02b065e00943a590e1104101464bf8080808f2d1c040402b865e00940508009005500be61e8088805718a402e802b008200bc02380b8805702bc13a8639172609dc314805d0bca02b4355878f1592027c3a7802b0fc21cb425b8051066a0ebc1b840258142002402b802500ee010400680af0d560164049874b018201fc19780890122208478884731ca6028e04081bd017102460448275199e02042d38cb7021a3eca03fc09300fe18a4041c05300b901fe05483f7012602bc056874b1042206c1d180a507060e043da825504f6022403f84e90a5e028c0b581f480ff08b433884ef014501de012805900ae024c050874b0d6e01dc74880a50e3a3a0c36e40778196017435b80a9015e02b43a5832f074a01fc2f28b9304ea09dc31c82450e9e01dc04f407f8d6e1d2c40d80a500ef1c7436e84711f4100e604480af015a02044b38e550865009602b8093015e1d2c012805d02863d2c19780a5007202a41fb81c1082e0ea478b8076804b02a405781c100ae024c0508009015a0d3c03f8083065e3c940128d5b07e60bec1618041001a1aac0488bd90145024626d80d51d35009602b809301060cbc050807f015202bc0e080ad004a0402041c0a91d8e02ba03fc0a9015e1ed40528e911d8e0cba03bc7b5015a01dc14380a280ef02a401c8bf480af02a42af8009015e0284056874b06421d543a980770bca201c2f58601055221dc449807f0382020c01c80568107045c05480af0382201404c8305069e020c063858108e211cc20b83f307ee0cbc07383ff209622742a34083989602a203fc55f0142016403f805d0106010435587e100020cbc8a68317062607f406682fb04fe08140ed80e102ba0472041c80501320c2c38e8e8f187e0a4c2a34077864202a43a5807700b201fc5e3805c80ff022440280990142024405c8041001a1c4c3558b750c7a020203bc0a10152157c05780ad038202fc1828039101a0efc02bc08901721d543a982a910ee0114053403986de02a2004c0a10072020c02c80b9001201fc06780a9015e0704056805707ee0fe41978143004a024c3aa84590ce5015e182855f01520d6405781c1015a063c1978143004a024c3a68755101a0efc154805710ee235c053804500ed063e05781c1015a3c5c0c740cf8106016401c80a9017202bc05684ef019e0cbc0dfc3f7031f0d640e08f25151e31bc20b83a90145033e04184ef00fe002402c8039015202e41ac80af014202b40a180930eaa201c30080cf05450246747830b0e3a0242067c0a90382105c0bb83f905be19041ae867680ff002405c8039015202bc041805903821f7405080ad0e96017400582e905d60cbc012807f0bca063c02080cf03330e8c1dd88210125063e00580d185860cba067c3590f1e105c0bb83f91e4a107406880cf05520a8c1af889b05be096425a873481a304ac119831880ff028405780390152020c02c81c10012002c197802500ba02e4056807f017e024c74880a50f6a0344080c3b70772028a068c3590382105c1fc86731e4a0664455875e817f0174055cbc7015101fe005832f017a016405480af038202bc161867502be02fc65b40258e96136c27484ef0ea6024c7888821031e09d2004c08300b200e405480b906b202bc0e080a100e2002402e800b01a63c9401284ef09da15c2012c07f0f6a02bc0548e6f015a028c2fe802480ff02bc0548e6f01260cbc3a5809f01c6)))) (q (q (ReplayFast.packedGroup 6 0x24c0aa86a3009e150c02e89c1087e0d2c1b58059003226bc1974155823a1d2c00488390256208c0a981d1039e074c00c832f03da055420389c10856109c50a85432022148c0a1805d05e60cac0c9860682ab157c0aa805d009e07bc07d41559072208c0a1412b8012179409582370c4618940aa81d300b238ac303805c82ab00240958b6305b608dc2a785e5023a20e4600844500ba0dac5e58058828b20e43ec8d4d0d2a0592095c5e5023a157c0a9800910721d2c09581cd0e3a246c4e081cf087e0dac1b2805900ba05145e68080828b073c38e88390226253c6698bb5028a1b92095c11d00121d2c04481551ad2317402c812b05b6059c0d0805d06ca0bcc195820b081d068647c8092825702e40448d6918ba0164022855f10720684069835302860cbc2008441036604aa0d0c05d06ca0bcc600832b041602d43488f6a82ab028402086ab0102055405c81a10f0606f20d0c839028e2d1c0b3c22b048e01aa0aac8390a8a150c34a89c108820b6c0358b47048d04760a980090e96059c0d08155104e024c0eb83c907b204720ebc55f03ae062c6b48c5d00b2209c04985e500d608ac0fa820517d2080a0fac6cd03e908161b2820391f201720fac54f03ea100466083ee83eb35a462e80590abe2f2c0f741d78316209c41c81d703de0c140fa806b07de13fc79982fb0dca10bc1e2834083eb20e416d82990fb23534372868d1f5105563a586b702a906860b3855f02a6002441c874b03ea068435b850f0812073c08986a3164a334c4a78545028a1eda0d0c1f5001220e43a581a103af101c20f8a14834307d40b3800910721d2c0d087cf0fa2150c16c842f16b600520d0c74b0012157c0b381ef01720e8c35381a105b20aec06c81d700b2158419741a182ce054c0048015061a00640d041f582ce0e8c2af815300121d2c38e80b91ad2317402c8019065e06844e0856103df20e402e8365009e436411d81ef02050686197805901720e8c41c808f0a861a8c0d08431109e05a42b08cc100b9059e3a58009026a02340b38081039a010400681f180fe02e20e6c0090a8620e43a587a10e3a1f3a0b3c0a10d5607b4020415583161c7474780bb1ffd04d604081550a9a04d20aac08102a6002441c807102ce05540278f570c3a0c2c23980890d4601040e78581168e402c158415580e2059c197800900ba055430f814282ab01740388167065e1d2c00481cd02aa050a0e6ceaf18b5059e0a9800910723c741e4861d1436006209ac55f0102054c004874b026a01740278f5701f620e411584ff0c8a305406f8b810f9e0b643d941358102054c0048167065e3c740e68059026a00620e6c5451072070c0e980410d46022469c822a82cf0c141d189c102a6002441c837b05ce07340b3805903a60dac66a8fb105b600541f781091a5a06c20e6c3a310722adc2a286230d46074c02c81678a6a02e20b2c9c10881054e00483ad0012024c0b2871d0082059c20382d901b220e43a5815303e207ba0a9c09302ca1c7402080b902ce054c004824d080e0b6406c805910721d2c11d805d039a17940fa8e2b00e107d634084071b12460c13f8f6f1545054e0a981f381120284355819f837a02020b3c089001228640408167002a2d1c1274167968e094a0b2c74b001220e40cf89c1012605940b3801505b203643ec81f1809e19f40e6c05d003206b6000832e833f150c29487ce82cf0104129865902d9059641c86b712360cf40e781ad164a334c0a286de81bf1c740cf401b9072208c049832f0036037c4e0401b80360cba08ac8390a86148c6ff87c8803720e441180930036005406fc5431bfe181c0b3401b9072073c21f836502cd006600488390e960bec20080190036058c7c5839902ae037c03582db04ba059400a85290a460b0206fc40105f6006c1cc8163107215140d28015049e07fc160401b88020bec41c8f1d0a8a006c1d0815b01be22dc12681d7058207bc0ff801481bf151441c8343069210bc21881ef01be1a8a00cc74b0012006478e8545072a073402e80931072016408a81d703de286434e85a311f201c20f7c2d905761f520ebcf1d0a8a100417d883900de0d24218824b0b261a8a08acf1d0a8a02042aa8645022a422c0cfc1d7008104560e6805d00b202e41a98f1d0a8a20e40f786a30366073c2188435033e04545a941ef9e3a100417d883901be10bc5a988c5035a07b638e891a81bf15145c087d5226a1c743d9401b9e3a15141e4840105f620e40d2826f003607cc06f8349086204540d686a2834b0b6415b87d480370f241378a1903e61a8c218806e803300243a5840105f620e402c80a11f160e6400c82db05b209bc68c83a7069210e40d288b7002a28645884019880220e422081d1039e006400d41e1808205b620880808037100441c843d01720d2c22081cf03a206cc0cf81e120221514035825d073a0afc00d821106721a243e8871d00820224355893d02da02020f0c08f05f62c7415b8349073a006c864419f8172100417d883902ca00543d082230692067c04441d7979202220e6c40110720d941e38855087a083410582d904de218a0dfd04f0719063e69a808082e7150c12786a282c7056c12982b082b311bc28241538642002441c80a1015a1d2c3c1800d0e3a246c3e887cf031a0b6c2a2841300d6058c2ab414f8a9e) (q (ReplayFast.packedGroup 6 0x1f410b83bf06b205da082c0a1003202a400d808b00821d2c0048ea70126029c3aa8011192e016400680bb0d5602b461c8557113604ac37a8105023904ae2408088820b041458c411d911a0f9a082c3ab07ee02e41ac822f082902ee0498755192e01642f880ad01760222008cea70126010405480a1015a18cc50c824d001a040c03881610a9e17c472d813703ce17242058011020a079415582b71ff61c1c0f541038cae168c581857b1db62e2c7b7909481b30104064cc4f0111029e04580a10082003405340c182ba0ac205fc19f011102ce72d807081171d2c004801901661c7463986b70182036442b8093017e022c064808d0172017406681fd03762b8419740d98e961adc38e8c73182a03643808cc70789036622b8d1081831e8c61280150a86434c3e940bf8e963a3c059801900121d2c14c80c101b202fc60a40d9803202cc14c808b0192331c04683e907e20bec08e40c181821c7435b8b9101b219640818c14823b047c29041038226040c59d847482074064477846f023e43cc54a40bf8e3a1adc3d19015184a40ac2478cf081671d2c00d8ea70011006e00c80090e96006c2a180bf001202cc11b861f00e2153c5b180a100821aac74e832f02060f8c6d2805c8207002411c80b280e7153c03983228167002400d854300321d2c05f80410166093c32b816c817f023c3d086b70e3a1f4c36782dc8167006c047808d001202843a58041016608546c4816d155a075423b8f890e0e2c62059c0090142006400d8041001a02cc347869701121aac04987550bca02b403881030a9e1f8405f8d3901020474255805906ce04347af411d83ca348437a41038142006402080710bca003409b80090456059c05f83cf0206046c383818e8207179410683cf023608f46aa808108c6031c2a6856e81bf0d9c16440bf817e024a059c6ab016607c404040b38bca02342a180b3026e022406f81030d761af4634815d0a3e0622081ccb7026d037e05680930eaa01c42f287b5000e02ee2a786ab0fc212ac2b481e517aa127437a40b3842a05b473085a30309006e2f2801900121d2c00d867f0cf619f405982150c3e18746c482f7011202ec081808101be0c72081c71d21f23a3a06fc0a10082003435389a90f9d02ee04980a90142286432c82d701b21f543ec8041001a0adc15d87070d561bac5e3847700ba263c2ce81ab022102ce004801b0cfa19ec33f86330bca0064050874b00e202cc1268a190cb2153c16580bb16c6188c16b87d50f460adc15d80410d561f8417283490682043408e80bd1ed6037a05dc74b059600640498137020a0adc61b401b803602ec059c1030126020403885e5003202a400480a1016608ac0b38bc7101a2d0402e83a305e60cbc106811f1aaa0cac4d6889c81671534056864516820cbc17d811f178e017440683a3077e155c44281050b96172439487e1016605240c68647002a01641598367025a0cb2081c071010200640548009014202b4416823716c60f5c13b832f0c8a0fdc5df805d05ce01cc0a740bb803600243a580bb020604ac38e8c15129e2ed2095c01516c620b43d9812b0faa1a3457c412b852a459a081c0090142022c06c80410d56188c5b182370bca20b41eb832f00e2153c03887e11b4a15ac172805d018e037e49183908177006c03885e500320024050874b0126037c0b380bb002a0364020800d026e0bec08f8103021a01643aa80ad011202e43898bad095504760d580bc82070d2415d82ad0b361a3c34687d4817700243a580190036037c0b380930bca02a404581130176047418184ff012604dc17d811f069220341d18d1702061b8a08ec5e5023902ee089801b00121d2c00c80930bca02a405d811d839605fc0d8811f16820cba05dc71d0d6e037c0b380bb0605037e2f280df02262be42d0868f0d1a047438e84910fb22ed414986e4823b1a9c61b87d5026e0a5417d81de81bf024c00a813705f6047c12e891681b31adc06f401b8bca0064004874b042a187c3108d89003639842d1859b155a2be40b480d901bf1c7428740d9892e2e2c13f857f041a3cea00dc0810112024c0548b47178e010402e820d1d1d0066004874b02a6047403880191b120b6c00d80d90256037c310861d0c0e168c2cd8aad15f2071c0f688f481bf04ac004811d00e200646c482db042a1d2c04085550c8a037c09a81448257002408e807100323624044821502a620e43a58543039a051c0208527155a011a00dc11d00e2002400c861f0c421874303805d012610040d64019823a01c40a9800910721d2c44780190256050c20389c1084210ac2a190110a46260c00d414380120474038874b1d5e002409581cf1072047403881530e9607b40a185a30b321a7476d8543092d050e0aa80090256073c08e807102a620e44478019065e059400a82d9087a050c1b2805c82cb05543a580090256073c0f6811d00e2054c41c888f00320cbc047814300ba0d9444c80b50206082c42d834682ab02843a580090256073c0f680410d56047403881531072022421a81550d3a1f6480885a30e0e1e0c5ba808082ab1d2c004812b039e07b408e807102a6150c34c81351db6125c2cc412b823a01c40a980091072223c00c874b0d461a842a185a3026a20e435185431382151422082d9003504760a9800910721d2c08e812b1046) (ReplayFast.packedGroup 6 0x28e1298014812f410c18f820e812b1ae43b480e5046e022c09881971e21022e11b882080c30bcc1b380e911020d0c311877d0a823b7c25f81588097027c11a87e9013d011601c80cb015100e611a87e8805b2d8c045820d1ff1008e0168095027644b404a802d00ba02a400880a100c20cbc17380230082003435591430e621f840a084af0b8e09d40184023812a0184197802d00ba02a402286b70072025c0a280af0d6e01741d280890046012c6f281fd17a1012e008809f010e2b3c0258bde80470e94173877f0ee62e4c04f831307ea031c0908022812f025402280af005a01740548275012e03bc2d380a500b2207c1a78184807302540548061065e0fdc016805d074a0b9c0508045015e057c2e1805901ea0e040a0825104ae00e413a80b10b0203ac8bc4061812a02840088089008a3a4405280610082003435580a30e6212bc04a80410d5600b405c87130dd611dc17d8c59131e2b0c05e87f48147028435580a282a30ba413e414993ee2d9c50040618e3a1dcc02b806081df1c743b980571bca0c2c35b827510423e1c14c816f02fa0544384879b056216444c58702804702bc02c81c1015a022407781c10046090c20e4145869a02e209dc04500160cba096c197006203860a4815b1fa101160c68044812b00b46c940458c3e01144c985a315f215ec04a8a9704da043422b801501ce038410d812d056a030c7d9820903f5025602289930c3e168c2bd8af9005a3d1c6518edb08e60254073869f16e6286432b82a102a6051424b909503b605ec020813b0152027c02e8059065e004405088a917aa0d3c1d282e102ee0bc20a2c6b7044202f41a283410b2e05120a9c40b21a10116016818f0152054c197804500b9054e04080890c3e0b0c0208165168e054a0c7c02d02f708d47f141658b6205ea0a9ce910c3e054c79c882102ca055c59f418d8c3e1dcc7534045808a027a0bdc57b02f611cc36a8f1282df061c0be80b10b01059615880b11f29054e30f8f1102a62b2c4688b79006103be29786370ced025e04b857c816300c473f82b0812f06a41b9857a805b00b40b287ec812b13e40f440638c76025a016c02d0676018c40b809480c71e3402c802d05e602a40448063013e063430f915301de0cc40fe8f1f0171018e3c6805903b21d8c05788210382018a016c0a9005a032a04ac92307a61df4239809501621602065c087013e004405c915b011100b65df80cb015e02a40b28059031e05bc052802c831f0e8c1e98bf5065d0636052833a80c717940318274830b3d14197417998c601620b7c7730c5241ec04b83271042019c034832919dd05960b2813d02f20594491878d0279059605480cb06de01620aac1d30b62026a0a9c1531e8e00c415884f31f29054e2be85810d0613cc160415180d62e4c2be8187104103de3938011015a1cc407b8732828b0af4833407380e609440c140cd82a60cbc0a8804116c61dec6f2871d03fa08341498299017201740a282e7015203345e7415396c61dec41690c682a31aac11b861f00e2153c3f08b630ef620b48638b63065e0b9c118805c829f081c16040758456059c7ab82db0ece01d4222414982ae051c5f5815c828f07dc36287408287098c83c81dd05162b1a09ac20703b904c684e801504a60b02072c20700ca0392082c6bf0f4a0412095c741128e065c035411d802a099c0d74105840e1d02080c06b02ae0ac2072c167019f081c12782c081873614075803a814f0f241e58d84811f065c160407d82ae00c2014c1dd073500463a5800900220c84049802900e2187c03e80a70b46264c57c8f6f1db6075484a808f092d029e02080870142027c040848b011101f630f88210d6e3e846638f6f1d0a09fa022c8a9017100a60088029013e011435b8cb7198e03ca022c081011202844bf80408053028400480110642024c014807d0cae023c2af874b01860114231904f019e029c02e80e5021a03c65cc805881cb195c2d040a798d2029c2d040cf8a9e0b02053c0b90112043402c855f013e0bcc8c788b5015234f477f833910420bcc491827108de07ec0884045811202e404f874b02a207f42d080f9021a016402280a700ba463c78f80a8818702e432b8c6916c6030c0a881fd041a01740728cb700b22c1419740c3846e153c2f28c54814f0d4c098408b8bca305c11b407d88ee124c04f808910960102014c011013e00243a5808b0052029c03e8054814f022423b80a70d6e124436e80b901ce118c38c88690035029e22f858c8053004400483210126027c04480b9075a02a405390430052039402c40298022010404f808b014202b402283590e322c64240847d005224dc06140a785e60bec02e88a9065d022e0088009010e028404f874f07e6047c4e082bd0152022c05380410112027c4258481015a02e4168805501e6040402c8359083605bc0da84dc814f1adc382833f183e3d3c397408b813e11dc044884b008201f6248842280373d9402c4011801202843a580190036022c75380930eaa029c00880bb00fa01c205dcc970b462c0c57c8edb0b32328c24b85430d3d01f6045800d0e96002400c801b1d4e029c05080930eaa004464b80590ea6010405480bb020a01f40678ffa80fb02b403e83ab07ee02e41ac80f080fb0b0425786ab015a047439a88a3113e0a9c0f182c7112e))) (q (q (ReplayFast.packedGroup 6 0x34c40218096810b0bec65b8fc70d7605a404280fc81d30a5c03540cd82e2280204bcc330545018600080610fd500fe1ce8f47160500c62008c7c80570bec04b8039019a22741cd806b031600ac01881f7040e00fa071c011154100de20082fb001e3e2c1cc8d0b006e1102070c0010125004e3f680bc8007000c00940df80060c0a01ec0030079036e001813681ab000c09440cd80062eca04ec0030139026600180988127000c04940cb80062a02063c00307dd02f600181268117085405e802b03ee065c134808a817b085416040a58072029409a8030814b025c01c8f1d158e0e6c131830100d607dc14b8030812f0a943b2812c812b00e41cd88ed03ba0e4c103818881170c0473e408780062912010c0210029008e0e8802280e720e41b581d30b623ec40b98125002901b6173800f065d011602c8353017100e60ab8b3501c100be03c87ec80470f2c011401782c622740b3400380060eb400b40258282079a00bc017004a0bcc0018365005e000c4178087170e068c42f850305f900be00183dd105e3f946c381f8804b000c00b8ac900e6005c017805d000620bc3b98039065e0b9c03680a1008a0092039c017000620bc3b980391b3101b6001882f15f6048c85e8ab6808b1dcc001882f0e3a1adc1ef8c148073347400140178072027c05c80af00e600e400b800300da08345cd80c707ba3ce402285e50372305c0384073802201cc05040178072005c0508011015e02e404f8073970a0222031c1cf0812110a017c003105e0e1c3bd8ad503722e8a011c1dd0881005e01c80af013e005c03880f300c6008a00bc03901e600e405780170c721da404f80e30bca00ba031c4a30111016e77387f480471da4001802303720984026401784ea000c79c8ab708e6065c00b404d8d72050c1038064808b18a400183dd00c62082016c3930057053c158815b0029008e00183cd1042454c03e81f7040e1cec18081dd191900267e280d68007008c01680090056000c02280af00e2179c31c854f0ad2172423184af002d01166c980038012000c35c802b00460114038854f005a02bc2f38639009a016c0ba8b710f95016e0158023008a01c42a7802d015e179c31c82f307a615ac1b480c722da0162022c04d00121d8c3f487ed0e0e1ae40ba86dd027a22d427f80de80570024026802d00460114015800b012a0cba01fc03f0cc9014e029832e80571ae43b1800302ea1f2c0cb904f20f63eec01540458ec6038402282610259011636882fb1e220e6c1cf840d04c600540358207052201f2015c29100d5002604a80a1009a00b4011800900e202bc05480ad005618e42f3854f011601740228041001a01cc57a828900b5011604a802d015e008c038802b0bce153c022804c811701c42a780af0bce18e405082f30116010400686ab00e62bd41ed832f02820f4c5b28732811701c42a780af0bce01163b98c55182900ae04a802d004600240548045065e002c19780a100e202bc0568cc700820034355873304ae094404b8d8101161f7c1fe802b05460d9c2fc81788117025c663804100e202bc3f082ef06fa02941bb808b07263dbc15c836d081d02962fc8138812f18cc045815e808b0254050802d0046002403880af015a025c02e82c30082003402286ab0102057c06a854d1792121c2c38731090a14f40a88c27119a17e425d4097812a013401180710ee622d42f2829104c201ac10682c31d3201140638c210101016e2a785c900b612e40a8888880b7153c02d4095812a364a022cf6f05f632dc35d816902ba0114060839308163e62022c045102e046a04accc1039204f43f6408b998207240b4814c80b715ac02d81e6810f3d247d681b8809b021c01c809f005a01340574087810e00b405287830ed2206c57d818b0d721d0c3a0828f159601aa043c039005a02bc043809f009b02a405c8e870111011675c811705222cfa016c02d008a0132039c54f01421aac00880ad00e61f842f982ed05de03da026c04d005a20b405080cd19f501163b1882d008901360268d9280c3285c3878a0c809b2efc0164045903608dc5df8763105a3a7435c8afb10360134672804516c50136416812302961e12022c2991e5a1d1c13982cc805b008c022802d009a00e40118045005a018404086b90ed2022c02e809507ae2d8c347867f00ca0c6c2cc409580e202542a787691e723c4404b8463017a03c204bc6b90ed2015436e408b85ea0f4c45a8227062101860208089168e0254026c055188500b602280230072027c054802d058602e416880f30d721da40018061209e013479c868f0195013684e87410f4a005419783f707460f8c6bf8333009901863b48d511d8a3eec04b8b631e7100b602280390152008c01683f722420cba016c071011202042a686b90ed2027c0168c430e0e03cc05c800305a2022c693891301f20184613856d0bca031c79c83a30832105408c834b01b60162030c0b905a21ae43b4846309363b143e084790f0601648b48060811708dc082808b20f60f941f181971afe0474129819117ce069c669402d8ed20254693802d00ba03a461385e50332385c05c40e98d721da4231849d093635444ab80b90e860b447aa40cb8d7e2074410867f04261f9205ec5ab0d72413c2378741213a44144cb81071432149c2cf402d805a22d2058c15700d5) (ReplayFast.packedGroup 6 0x3ea004c00106ca01d404340078bf602ba000c017001202a402e8093000e0004550832f225a0c82004c00905860082004c01700ba008c038800b0102038419780090c8a0092004c01700ba001c04f800b01c20cbc0408041003e0224014800904561ae43b5819701ca04c2004cf1d0012098c018400b802e008c020801f00ba008400580710126003c01a400b800e005c04f878901260934015824d0d7200bc03480650eda07dc10381dd0015009604985f101aa0e8c0128f8a805f09340b3808f020100ae19080ab0141008e00b8007013e01043c4801f0046020405c804900560244050402b802e02f4003809f00821e240448b47193618cc200808a805325fc0504023800e005c04f8093003e0084011912d0142330c2d180a716063d1c7c54021802e02f200fc007002e007c16180f2803f005c0578007013e010400f8007002e03cc0108071015e024c2fd809d189a00da010c007002e03cc04f8041004202ba011c007002e003c07940218126022402a8ce11fe2028200fc081227e022200bc02f1ba5004e1268c9680170f240a18d0f018100260589050800f004c003835b00263644003c01301ae001c7e2837f00b9001e0038029002600246c8835a80130024009800701ae01741a9805906961c74005832f05f6070c7ad81810f42005a005c0830013004c003807900120d2c00589f3038601bc7ad87a1043e005e76f848f2029001e009801700ba011400b805d00260cdc00f80170102004c1a580231ad200ac02080d701121c4c241800716320282003c07100ba02b404987b50002001c010832e805720e40e98fb10b620554092813f002a03ac2a1851d17121f22011c01700ba004c19b801f002e057c04080af0082004c04480d700161c4c01180a1001a34d2011c32f012e313c038401f8026007c011805d066e01740098b5f0089008e0668013003e36445af8357084a273a00fc013002e0174022801700ba004c00f8337015e024c0078f27065d007e0578093003e01c42fd803d001e014a00fce6107260cdc086800f003e0cba00cc78f0d563aac5ee825706bd005e06680790027005c01180330025005e0098023002e00ac00c40338fda00ca00cc7ed012601c400c8f1a8067024c02e80b3015100a641c81d306d63ec4014808d08120424031843f1f3a0b6c0c381c3018d00a638e86b70f46005437f90150a86087c24787cf1dbe2e2406e8f9c8047005c38e86b71ede1f941208e4e802f005c3f6805d004602a489680e30125008e00987ed03c200a43f6804100ba024c00b8013004601c4019803591f20162019c0710a9e01b40b087e101421aa43b08da901fe101402b40238052004c00b88390fda010402e80ad0126168c02180a700660284008800d004617943108d89006a2e2416d82770d5620440c187310786092425884b9053e0aa40a881fd0db22ee418a40238b46029c021883916061ad42bd801503ba11cc16c8133004640e401f40338b461d847e8805f053a00ec6c2803319e9017e35c8fd1128d015e32c81cf107216ac085894b0d4206c42a2817f01bd010e32c81cf1072168c04d86a113b62c8a00bc017017900d66c482db0c422e2402b87d91a9a19f424b8aac803b040c05d40178292018402f40138052010c35b871d0fda004c01a8253002e007201ac71d0f4600d410a824702ce2e24052807d002900d63d180770e3a1adc03d8015005600d415882c102ae3fd203dc71d0d6e150c127807b05620c2c0ab86cf00d501f616b87d10d261f4a01ac0bf006a01f205fc71d0d6e2e2461a81ea814b1c7435b8543049e01ec367816680f71adc15882c102ae06fa03bc71d0d6e09345c8807700f6056c0b180c5048e1e6c3b0812a80f71c7435b81c500f5010e01480130fda024c02e80430152038c00bc2fb0d721d8401c80e51b52047c00b80148087010c3f6804100ba004c01480210142003435580b9017e008400c80a100e20934052805901a61aac0c18731049212bc16085e5048e059c2b58b89071e1f7c63040ab8d56013640487310bca0a32010c6b90ec203940ee80211fa2058c115804d02cd0296126883903a6252c2d586a10a8a150c0b38f1d03ba0862043c24d019e0b0418d81f70b42044c8498110808700a402187ed0126043c05e80870022202a043c21500e7058c35c87611fa2051c0ce40438052010c009405f81962d9c04340439ad220e4021821502c6005416c802300e6100417d88391712017c2a28473034a332c2c0405f9e3a01ac12e81ba808708542a1824f1bfe0b045c481ff022900a63f6805d00520384068401d82b608a400e80c4805706544ab8dba805300ac00587ed0126017405780710bf602ac03880af0126010c05780930bf60cbc0568c3117fa20341d183c1005100f6054803d00222022021c01917f900a63da872709c213a427686710ad218cc2a78028800f17c45e68006804300e488a87430e8204ac0a38269040e0f2c0104029807206240fb8207060200a2015c7ed01260174057804100160cbc02180a9021e026405280e3010202bc16980890f3a1e7c241811f00be00e488a802a814b024c58a808480871fb40058042812f02e435c87610112333c3898c9b014a1e0c14b812a80870cbc05c8041015e0174056809301121c4c89680a1003200343558ffb1866010c8a287328087)) (q (ReplayFast.packedGroup 5 0x44b4000400780520004896800c8003015c0228029000a020402087b5065e000405483ab07ee001c03880090e4e02e40078783101a144c301860509c2066c3ee807e801f00a41978001015200bc004400780520cbc00080a907ee00140408041000e0024005c029008a015c1d587b50e4e02e404481bd0fba2d04289819b070605ac007400780520004002808100821e0c00686b90ec21d0405c8197011200d4389848308c6001c01e801a800f026416940018052007c0008011006202bc0148005010201c42a680410056013c03e80890456002c5e440018052001c0028041000200a4040807102be0322003c7610d723dc4045847103ee020c6bf4005808a00a40208013007600b405080110d5601340388809000a001a026c013010a00ee014801301520cbc01bc0170011004e0228029003e0104009803b014200440068031015e093405540138052007c00b80110062004c0574031805201145fe8070804f191406c8070800b00a4022824d000a0284008800d0099005664a8058801300a402280110a2500060318027009e00ac41c8001166a00240188015006d015e01480ac808b00a4049403980f601bc02d402d8ec21ae46d48039000a01140168393031213d4036403f8b4601dc1004005807e015c02e8039000a00fa021c0430005000603a8000811f1764000408d881e0002001c0030001022e0db8000809f013c0004087816e0002041cfbb000101f6303800080f702d400040798f2a000203bcd43000101ce6aa800080df46a4000406d9cae0002035c3d10001019e76e800080cb361c000406386ca0002030c2f30001017e198800080bb0bd40004057879e0002029c3c7000101261068000808b000404c82f50d7200e46d482cf06220e4c39e8188808700042d580ed1f46030c2398cbc807f059c039403d8002085485f403b80020f1c17a8094805300cc01440379fa22cd43ea40158002009c01582f310720b6416d803702ce01ac0978031086a00540ff915d0321009e000804f1072074c7d880370d4608ac0b38f5705b6009a01bc24f014500a601487e8806b00047dd85d901d21602019ccc7000100c641c81cf04a604ba017c0010ec21ae40a3848c8043015401040178d72005a015c00110720d9403381d1048e127c0b989c08053394451e871b13d1009600082f306ca2d7c22a82e28027000412683650026013c1718be923521fd410681671bfe181c5f382650321008e00082f306ca361c3038b8908e63b14207402180020bcc1b28d871dba181c3fa8eed054a3b6c1328595131d007e00082f306ca361c30382a50761005e6608000801f13bc270400b8c66) (ReplayFast.packedGroup 4 0x198001008a000c01480410f1200140548007065e44b4190890b0171001e0148005006e02a2002c029000602240208789000a0284003848b0101001e000806300aa019c04640058002001402a8007000200a402280710be2153c02a8dbe800f018c030806500f100160018029002e0284044804100a2000401480450006015c0208089002e028467080af06421c2c17086ab0f1200840028071065e3cd42a98977094e37c41d987df07d600641544003809600060198029008a00040018071002e004478d400580a6018c03580870071000e01480410172001c050800d0d5602240cf80450052000400380111a2a02bc0028003008600fc0348777009201cc0478ee90039001e896800380520114000800300e217c406d80290002001c0408003004d001e01480450002000c00380111a2a0094057400780520004001832f004a00a402280570e4e01c42f887b5015e18e468a80d5050e02241da8e5509c1000e014832f0082003c00280a907ee00240058081005202a400080b90006168c0038af91fa1003e0148001008202240238029001a001405480b90f060cbc0008003000f1d8401f804904fe039c74b86b9003a15e402f828f0e85000e0228029015e000c00a4005805200040208023005205b2000c029000a010405c800703e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469868 : (runProg 6 (evenMask 217) (s2469868,get4 s2469868 0) p2469868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h58 h59 h61 h63 h64 h84 h91 h100 h105 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u150 := (R Z3527 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3623 u207 207)
  have u164 := (R Z3652 u206 206)
  have u167 := (R Z3684 u211 211)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2469868 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3102 u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z847,Z4057,Z847,Z847⟩,(R u91 Z1561 91),Z2345⟩,⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z4156,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1752,Z2465⟩,⟨⟨(R Z495 u27 27),Z3903,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u121 Z1260 121),(R u70 Z1950 70),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3979,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1450 u61 61) u157 157),(R (R Z2168 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨Z35,(R (R Z3209 u122 122) u125 125),Z35,Z35⟩,⟨(R u91 Z942 91),(R Z4090 u100 100),(R u91 Z942 91),(R u91 Z942 91)⟩,Z1616,Z2368⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1110,Z1811,Z2484⟩,⟨⟨Z535,Z3921,Z535,Z535⟩,Z1301,(R u71 Z1999 71),Z2678⟩,⟨⟨(R u71 Z720 71),Z3997,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1480 u125 125),(R (R Z2222 u105 105) u123 123),Z2838⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3314 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z974 u148 148),(R Z4109 u100 100),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1637,(R u63 Z2390 63)⟩,⟨⟨(R u65 Z408 65),Z3642,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1163,Z1880,(R u121 Z2528 121)⟩,⟨⟨Z580,Z3941,Z580,Z580⟩,(R (R u91 Z1370 91) u123 123),Z2039,(R Z2747 u125 125)⟩,⟨⟨Z758,Z4018,Z758,Z758⟩,Z1499,Z2276,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,(R Z1687 u105 105),(R Z2431 u127 127)⟩,⟨⟨Z451,Z3765,Z451,Z451⟩,(R Z1214 u84 84),(R u6 Z1914 6),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3959,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1399 u27 27),Z2122,(R u114 Z2780 114)⟩,⟨⟨(R u1 Z802 1),(R Z4037 u84 84),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1523,(R (R Z2327 u105 105) u125 125),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u114 Z878 114),Z4061,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u91 Z1566 91),Z2354⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1079 u150 150),Z4162,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1768,Z2470⟩,⟨⟨(R u91 Z506 91),Z3907,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1275,(R u7 Z1962 7),Z2652⟩,⟨⟨(R u70 Z677 70),Z3983,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3302,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z954,Z4094,Z954,Z954⟩,Z1620,Z2374⟩,⟨⟨(R u1 Z373 1),Z3559,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R (R Z1823 u44 44) u164 164),Z2488⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3927,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1312,(R u71 Z2004 71),Z2706⟩,⟨⟨(R u71 Z727 71),Z4003,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,Z2255,(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨Z1004,Z4114,Z1004,Z1004⟩,(R u1 Z1647 1),(R u63 Z2396 63)⟩,⟨⟨Z424,Z3661,Z424,Z424⟩,Z1172,Z1886,(R u114 Z2568 114)⟩,⟨⟨(R Z601 u5 5),(R Z3945 u84 84),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u91 Z1374 91) u123 123),(R Z2060 u100 100),(R Z2752 u125 125)⟩,⟨⟨Z766,Z4022,Z766,Z766⟩,Z1509,(R (R Z2297 u61 61) u173 173),Z2892⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4135,Z1045,Z1045⟩,Z1704,Z2435⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,(R u57 Z1225 57),(R u6 Z1921 6),Z2597⟩,⟨⟨(R u6 Z641 6),Z3963,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1405 91),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u114 Z2784 114)⟩,⟨⟨(R Z814 u145 145),(R Z4042 u84 84),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1529,Z2331,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4080,Z898,Z898⟩,Z1587,Z2359⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),Z1786,Z2474⟩,⟨⟨(R u91 Z516 91),Z3913,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1973 7),Z2656⟩,⟨⟨(R u7 Z691 7),Z3989,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,Z2201,Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3306,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z4099,Z962,Z962⟩,Z1625,Z2381⟩,⟨⟨(R u1 Z383 1),Z3585,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1146 71),Z1860,(R u57 Z2505 57)⟩,⟨⟨Z560,Z3931,Z560,Z560⟩,(R Z1320 u122 122),Z2017,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z735,Z4007,Z735,Z735⟩,Z1488,Z2262,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3325,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4119,Z1013,Z1013⟩,(R u1 Z1656 1),Z2409⟩,⟨⟨Z434,Z3670,Z434,Z434⟩,Z1181,Z1895,(R u114 Z2574 114)⟩,⟨⟨Z610,Z3951,Z610,Z610⟩,Z1388,(R u57 Z2072 57),Z2757⟩,⟨⟨Z781,Z4027,Z781,Z781⟩,Z1513,(R (R Z2302 u61 61) u173 173),Z2907⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1054 u69 69),Z4141,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u114 Z1727 114),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,(R Z1237 u27 27),(R u70 Z1935 70),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3969,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2788⟩,⟨⟨(R u65 Z828 65),(R Z4046 u84 84),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1533,Z2335,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3204,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z924 u27 27),Z4085,(R Z924 u27 27),(R Z924 u27 27)⟩,(R (R Z1611 u64 64) u160 160),Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3505,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1100 70),(R Z1796 u100 100),Z2479⟩,⟨⟨Z528,Z3917,Z528,Z528⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1991 71),Z2666⟩,⟨⟨(R u7 Z706 7),Z3993,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1476 u125 125),(R (R Z2217 u105 105) u123 123),(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3310,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z966,(R Z4104 u100 100),Z966,Z966⟩,Z1630,(R u63 Z2385 63)⟩,⟨⟨(R u65 Z396 65),Z3632,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1869,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z575,Z3935,Z575,Z575⟩,(R u91 Z1356 91),Z2025,Z2730⟩,⟨⟨Z749,Z4011,Z749,Z749⟩,Z1493,(R Z2271 u100 100),Z2875⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3359,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4124,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2415⟩,⟨⟨Z443,Z3743,Z443,Z443⟩,Z1198,(R Z1903 u69 69),(R u114 Z2583 114)⟩,⟨⟨Z618,(R Z3955 u100 100),Z618,Z618⟩,Z1392,(R u57 Z2080 57),Z2768⟩,⟨⟨Z789,(R Z4032 u84 84),Z789,Z789⟩,Z1518,Z2317,Z2911⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3417,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4145,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1747,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,(R u121 Z1252 121),(R u70 Z1944 70),Z2626⟩,⟨⟨(R u70 Z661 70),Z3973,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1427 u84 84),Z2161,Z2793⟩,⟨⟨(R u65 Z835 65),Z4052,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 Z1543 63),Z2340,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3104 u122 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z856,Z4058,Z856,Z856⟩,Z1562,Z2346⟩,⟨⟨(R u71 Z303 71),Z3427,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z4158,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1754,Z2467⟩,⟨⟨(R Z500 u27 27),Z3904,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u121 Z1261 121),(R u70 Z1951 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3980,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1451 u61 61) u157 157),(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z947 u84 84),Z4091,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1617,Z2369⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1113 7),(R (R Z1820 u44 44) u164 164),Z2485⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3922,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1303,(R u71 Z2000 71),(R u114 Z2684 114)⟩,⟨⟨(R u71 Z721 71),Z3998,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,Z2250,Z2839⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3315 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z975 u148 148),(R Z4110 u100 100),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1638,(R u63 Z2392 63)⟩,⟨⟨(R u65 Z411 65),Z3644,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1164,Z1881,(R u121 Z2529 121)⟩,⟨⟨Z590,Z3942,Z590,Z590⟩,(R (R u91 Z1371 91) u123 123),Z2045,(R Z2748 u125 125)⟩,⟨⟨Z760,Z4019,Z760,Z760⟩,Z1500,Z2280,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,Z1693,(R Z2432 u127 127)⟩,⟨⟨Z453,Z3769,Z453,Z453⟩,(R Z1215 u84 84),(R u6 Z1915 6),(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z633,Z3960,Z633,Z633⟩,(R Z1400 u27 27),Z2124,Z2781⟩,⟨⟨(R u1 Z804 1),(R Z4038 u84 84),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R (R Z2328 u105 105) u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z880 114),Z4077,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u91 Z1571 91),Z2356⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4163,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1769,Z2471⟩,⟨⟨Z507,Z3908,Z507,Z507⟩,Z1280,(R u7 Z1965 7),Z2653⟩,⟨⟨(R u70 Z679 70),Z3984,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3303,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z956,Z4096,Z956,Z956⟩,Z1621,Z2377⟩,⟨⟨(R u1 Z376 1),Z3560,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R (R Z1824 u44 44) u164 164),(R u57 Z2499 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3928,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1317 u122 122),Z2005,Z2707⟩,⟨⟨(R u71 Z729 71),Z4004,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2256,(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3320,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1006,Z4115,Z1006,Z1006⟩,(R u1 Z1649 1),(R u63 Z2398 63)⟩,⟨⟨Z425,Z3663,Z425,Z425⟩,Z1174,Z1889,(R u114 Z2570 114)⟩,⟨⟨(R Z602 u5 5),(R Z3946 u84 84),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,(R Z2063 u100 100),Z2753⟩,⟨⟨Z769,Z4023,Z769,Z769⟩,Z1510,(R (R Z2299 u61 61) u173 173),Z2896⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4136,Z1048,Z1048⟩,(R Z1716 u50 50),Z2437⟩,⟨⟨Z460,Z3817,Z460,Z460⟩,(R u57 Z1226 57),(R u6 Z1923 6),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u6 Z642 6),Z3964,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1407 91),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u114 Z2785 114)⟩,⟨⟨(R u65 Z821 65),(R Z4043 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1530,Z2332,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3198,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z4081,Z902,Z902⟩,Z1601,Z2360⟩,⟨⟨Z315,Z3491,Z315,Z315⟩,(R u70 Z1095 70),Z1789,Z2475⟩,⟨⟨(R u91 Z519 91),Z3914,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1978 7),Z2657⟩,⟨⟨(R u7 Z697 7),Z3990,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1466,Z2203,(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z88,Z3307,Z88,Z88⟩,⟨Z963,Z4100,Z963,Z963⟩,Z1626,Z2382⟩,⟨⟨(R u1 Z385 1),Z3587,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1148 71),Z1863,(R u57 Z2506 57)⟩,⟨⟨Z565,Z3932,Z565,Z565⟩,(R Z1321 u122 122),Z2019,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z739,Z4008,Z739,Z739⟩,Z1490,Z2265,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1015,Z4120,Z1015,Z1015⟩,(R u1 Z1659 1),Z2410⟩,⟨⟨Z437,Z3689,Z437,Z437⟩,Z1184,(R Z1900 u69 69),(R u114 Z2577 114)⟩,⟨⟨Z612,Z3952,Z612,Z612⟩,Z1389,(R u57 Z2074 57),Z2761⟩,⟨⟨Z784,Z4028,Z784,Z784⟩,Z1514,Z2304,Z2908⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3412,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1055 u69 69),Z4142,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u114 Z1736 114),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1938 70),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3970,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,Z2154,(R u114 Z2790 114)⟩,⟨⟨(R u65 Z830 65),Z4049,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2336,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3205 u122 122) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z935 91),Z4086,(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R Z1612 u64 64) u160 160),Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1102 70),Z1800,Z2480⟩,⟨⟨Z529,Z3918,Z529,Z529⟩,Z1296,(R u71 Z1993 71),Z2667⟩,⟨⟨(R Z709 u143 143),Z3994,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1477 u125 125),(R (R Z2219 u105 105) u123 123),Z2833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3311 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z967,(R Z4105 u100 100),Z967,Z967⟩,Z1634,Z2386⟩,⟨⟨(R u65 Z399 65),Z3633,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R Z1874 u5 5),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z577,Z3936,Z577,Z577⟩,(R u91 Z1360 91),Z2028,Z2736⟩,⟨⟨Z751,Z4012,Z751,Z751⟩,Z1494,(R Z2273 u100 100),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4126,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1676 65),Z2419⟩,⟨⟨Z446,Z3746,Z446,Z446⟩,Z1204,Z1905,(R u114 Z2586 114)⟩,⟨⟨Z622,(R Z3956 u100 100),Z622,Z622⟩,Z1393,(R u57 Z2081 57),(R Z2776 u50 50)⟩,⟨⟨Z792,(R Z4034 u84 84),Z792,Z792⟩,Z1519,(R (R Z2323 u105 105) u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3418,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4153,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1748,Z2462⟩,⟨⟨Z478,Z3900,Z478,Z478⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1946 70),Z2627⟩,⟨⟨(R u70 Z664 70),Z3974,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R (R Z2164 u105 105) u122 122),Z2794⟩,⟨⟨Z840,Z4053,Z840,Z840⟩,(R u63 Z1544 63),Z2341,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z868 u50 50),Z4059,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1563,Z2348⟩,⟨⟨(R u71 Z308 71),Z3441,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z4159,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2468⟩,⟨⟨(R u91 Z503 91),(R Z3905 u84 84),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1269,Z1952,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z674 70),(R Z3981 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1452 u61 61) u157 157),Z2170,Z2807⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u63 Z3231 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4092,Z952,Z952⟩,Z1618,Z2371⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,(R u7 Z1116 7),(R (R Z1821 u44 44) u164 164),Z2486⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3923,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1307,(R u71 Z2002 71),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨(R u71 Z723 71),Z3999,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,Z2252,Z2844⟩⟩,⟨⟨⟨Z161,Z3317,Z161,Z161⟩,⟨(R Z976 u148 148),(R Z4111 u100 100),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1639,(R u63 Z2394 63)⟩,⟨⟨(R Z417 u105 105),Z3645,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1168,Z1883,(R u121 Z2531 121)⟩,⟨⟨Z596,Z3943,Z596,Z596⟩,(R (R u91 Z1372 91) u123 123),Z2051,(R Z2750 u125 125)⟩,⟨⟨Z761,(R Z4020 u100 100),Z761,Z761⟩,Z1506,Z2283,Z2887⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4132,Z1041,Z1041⟩,Z1695,(R Z2433 u127 127)⟩,⟨⟨Z454,Z3810,Z454,Z454⟩,Z1216,(R u6 Z1918 6),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3961,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1402 91),Z2126,Z2782⟩,⟨⟨(R u1 Z806 1),(R Z4039 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2329,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z889 114),(R Z4078 u100 100),(R u114 Z889 114),(R u114 Z889 114)⟩,(R u91 Z1572 91),Z2357⟩,⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,Z2472⟩,⟨⟨(R u91 Z510 91),Z3911,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1283,(R u7 Z1967 7),Z2654⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1459,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3304,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z957,Z4097,Z957,Z957⟩,Z1623,Z2379⟩,⟨⟨(R u1 Z377 1),Z3582,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1142 71),(R (R Z1825 u44 44) u164 164),(R u57 Z2502 57)⟩,⟨⟨Z556,Z3929,Z556,Z556⟩,(R Z1318 u122 122),Z2011,Z2710⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2259,Z2855⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3321,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1009,Z4117,Z1009,Z1009⟩,(R u1 Z1650 1),(R u63 Z2399 63)⟩,⟨⟨Z431,Z3665,Z431,Z431⟩,Z1176,Z1890,(R u114 Z2571 114)⟩,⟨⟨Z607,Z3947,Z607,Z607⟩,Z1386,(R u57 Z2067 57),Z2755⟩,⟨⟨Z772,Z4024,Z772,Z772⟩,Z1511,(R (R Z2300 u61 61) u173 173),Z2903⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1718 u50 50),Z2439⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,(R u57 Z1234 57),(R u6 Z1924 6),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u6 Z644 6),Z3967,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1408 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u114 Z2786 114)⟩,⟨⟨(R u65 Z824 65),(R Z4044 u84 84),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1531,Z2333,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3199,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4082,Z905,Z905⟩,(R (R Z1609 u64 64) u160 160),Z2361⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3495,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),(R Z1794 u100 100),Z2476⟩,⟨⟨Z522,(R Z3915 u100 100),Z522,Z522⟩,(R (R Z1293 u58 58) u154 154),(R Z1979 u167 167),Z2664⟩,⟨⟨(R u7 Z700 7),(R Z3991 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,Z2205,(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3308,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,(R Z4102 u100 100),Z964,Z964⟩,Z1627,Z2383⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),Z1864,(R Z2511 u50 50)⟩,⟨⟨Z569,Z3933,Z569,Z569⟩,(R u91 Z1350 91),Z2022,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z745,Z4009,Z745,Z745⟩,Z1491,Z2268,Z2859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3328,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z4121,Z1019,Z1019⟩,(R Z1661 u161 161),Z2412⟩,⟨⟨Z440,Z3690,Z440,Z440⟩,Z1186,(R Z1901 u69 69),(R u114 Z2579 114)⟩,⟨⟨Z613,Z3953,Z613,Z613⟩,Z1390,(R u57 Z2076 57),Z2762⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,Z1516,Z2306,Z2909⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3413,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1056 u69 69),Z4143,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1741 u100 100),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z472,Z3895,Z472,Z472⟩,(R u121 Z1249 121),(R u70 Z1940 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3971,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,Z2156,(R u114 Z2791 114)⟩,⟨⟨(R u65 Z832 65),Z4050,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1537,Z2337,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3206 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z937,Z4087,Z937,Z937⟩,(R (R Z1613 u64 64) u160 160),Z2366⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1103 70),Z1802,Z2482⟩,⟨⟨Z530,Z3919,Z530,Z530⟩,Z1297,(R u71 Z1994 71),(R u114 Z2674 114)⟩,⟨⟨(R u71 Z714 71),Z3995,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),(R (R Z2220 u105 105) u123 123),Z2835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3312 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,(R Z4107 u100 100),Z968,Z968⟩,Z1635,Z2387⟩,⟨⟨(R u65 Z402 65),Z3635,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1156 71),(R Z1875 u5 5),(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z578,Z3939,Z578,Z578⟩,(R u91 Z1362 91),Z2033,Z2742⟩,⟨⟨Z752,(R Z4015 u84 84),Z752,Z752⟩,Z1496,(R Z2274 u100 100),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z4127,Z1032,Z1032⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨Z448,Z3749,Z448,Z448⟩,(R Z1210 u84 84),(R u6 Z1909 6),(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z625,Z3957,Z625,Z625⟩,Z1394,(R u57 Z2083 57),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z795 1),(R Z4035 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1520,(R (R Z2325 u105 105) u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4154,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1749,Z2463⟩,⟨⟨Z481,Z3901,Z481,Z481⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1947 70),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3975,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,(R (R Z2166 u105 105) u122 122),(R u114 Z2796 114)⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,(R u63 Z1549 63),Z2342,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3178,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z870 u50 50),Z4060,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u91 Z1565 91),Z2351⟩,⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z4160,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2469⟩,⟨⟨Z504,(R Z3906 u84 84),Z504,Z504⟩,Z1272,Z1958,Z2647⟩,⟨⟨(R u70 Z676 70),(R Z3982 u84 84),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z2808 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3301,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z953,Z4093,Z953,Z953⟩,Z1619,Z2372⟩,⟨⟨(R u1 Z370 1),Z3553,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R Z1822 u164 164),Z2487⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3924,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1309,(R u71 Z2003 71),Z2700⟩,⟨⟨(R u71 Z726 71),Z4000,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,Z2253,Z2845⟩⟩,⟨⟨⟨Z163,Z3318,Z163,Z163⟩,⟨(R Z977 u148 148),Z4113,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z421,Z3651,Z421,Z421⟩,Z1170,Z1884,(R u121 Z2532 121)⟩,⟨⟨Z599,Z3944,Z599,Z599⟩,(R (R u91 Z1373 91) u123 123),(R Z2059 u100 100),(R Z2751 u125 125)⟩,⟨⟨Z763,Z4021,Z763,Z763⟩,Z1508,Z2294,Z2890⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,Z1698,(R Z2434 u127 127)⟩,⟨⟨Z457,Z3811,Z457,Z457⟩,(R u57 Z1223 57),(R u6 Z1920 6),Z2594⟩,⟨⟨(R u6 Z638 6),Z3962,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1404 91),Z2135,Z2783⟩,⟨⟨(R u1 Z811 1),(R Z4040 u84 84),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1528,Z2330,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u84 84),Z4079,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1584 u127 127),Z2358⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),Z1784,Z2473⟩,⟨⟨(R u91 Z512 91),Z3912,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1286,(R u7 Z1971 7),Z2655⟩,⟨⟨(R u7 Z688 7),Z3988,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R (R Z2196 u59 59) u171 171),(R u63 Z2817 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3305,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z958,Z4098,Z958,Z958⟩,Z1624,Z2380⟩,⟨⟨(R u1 Z379 1),Z3583,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1144 71),Z1852,(R u57 Z2503 57)⟩,⟨⟨Z557,Z3930,Z557,Z557⟩,(R Z1319 u122 122),Z2016,Z2719⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2261,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3323,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1011,Z4118,Z1011,Z1011⟩,(R u1 Z1655 1),(R u63 Z2401 63)⟩,⟨⟨Z433,Z3666,Z433,Z433⟩,Z1178,Z1892,(R u114 Z2573 114)⟩,⟨⟨Z609,Z3948,Z609,Z609⟩,Z1387,(R u57 Z2070 57),Z2756⟩,⟨⟨Z775,Z4026,Z775,Z775⟩,Z1512,(R (R Z2301 u61 61) u173 173),Z2906⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 Z1725 114),Z2450⟩,⟨⟨Z466,Z3854,Z466,Z466⟩,(R u57 Z1235 57),(R u6 Z1925 6),(R Z2617 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3968,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1411 91),(R (R Z2142 u58 58) u170 170),Z2787⟩,⟨⟨(R u65 Z826 65),(R Z4045 u84 84),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1532,Z2334,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3200,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z919 u27 27),Z4084,(R Z919 u27 27),(R Z919 u27 27)⟩,(R (R Z1610 u64 64) u160 160),Z2362⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3501,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),(R Z1795 u100 100),Z2477⟩,⟨⟨Z527,(R Z3916 u100 100),Z527,Z527⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1988 71),Z2665⟩,⟨⟨(R u7 Z701 7),(R Z3992 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1471,Z2214,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3309,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z965,(R Z4103 u100 100),Z965,Z965⟩,Z1629,Z2384⟩,⟨⟨(R Z391 u137 137),Z3613,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1152 71),Z1866,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z574,Z3934,Z574,Z574⟩,(R u91 Z1354 91),Z2023,Z2729⟩,⟨⟨Z746,Z4010,Z746,Z746⟩,Z1492,(R Z2270 u100 100),Z2871⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3351,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z4123,Z1022,Z1022⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z442,Z3696,Z442,Z442⟩,Z1193,(R Z1902 u69 69),(R u114 Z2580 114)⟩,⟨⟨Z616,Z3954,Z616,Z616⟩,Z1391,(R u57 Z2078 57),Z2767⟩,⟨⟨Z787,Z4030,Z787,Z787⟩,Z1517,Z2311,Z2910⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4144,Z1057,Z1057⟩,Z1746,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R u121 Z1251 121),(R u70 Z1941 70),Z2623⟩,⟨⟨(R u6 Z653 6),Z3972,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1420,Z2158,(R u114 Z2792 114)⟩,⟨⟨(R u65 Z834 65),(R Z4051 u100 100),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1538 63),Z2339,Z3097⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3207 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z939 91),Z4088,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1615,Z2367⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1105,Z1805,Z2483⟩,⟨⟨Z533,Z3920,Z533,Z533⟩,Z1300,(R u71 Z1997 71),(R u114 Z2675 114)⟩,⟨⟨(R u71 Z717 71),Z3996,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1479 u125 125),(R Z2221 u123 123),Z2836⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3313 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z973 u148 148),(R Z4108 u100 100),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1636,(R u63 Z2388 63)⟩,⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,Z1879,(R u121 Z2525 121)⟩,⟨⟨Z579,Z3940,Z579,Z579⟩,(R u91 Z1365 91),Z2034,Z2745⟩,⟨⟨Z755,Z4016,Z755,Z755⟩,Z1497,(R Z2275 u100 100),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4128,Z1035,Z1035⟩,(R u65 Z1682 65),(R Z2429 u127 127)⟩,⟨⟨Z450,Z3756,Z450,Z450⟩,(R Z1212 u84 84),(R u6 Z1912 6),(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3958,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,Z2117,(R Z2779 u50 50)⟩,⟨⟨(R u1 Z798 1),(R (R Z4036 u84 84) u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1522,(R Z2326 u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z4155,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1751,Z2464⟩,⟨⟨Z487,Z3902,Z487,Z487⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1949 70),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z668 70),Z3976,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,(R (R Z2167 u105 105) u122 122),(R u114 Z2797 114)⟩,⟨⟨Z846,Z4055,Z846,Z846⟩,(R u63 Z1550 63),Z2343,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469868 ok2469868)
