import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 210015244501054) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 9371950412022486253726)) (node (node (lf 1433745) (lf 3359011) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 10201137176) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55531042021443) (lf 1612349146650951718)) (node (node (lf 5838659603) (lf 3342673) (lf 5838659603) (lf 5838659603)) (node (lf 11216124826914660876304) (lf 15301640264) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14027432139) (lf 68726792429613)) (node (node (lf 6375596059) (lf 3539321) (lf 6375596059) (lf 6375596059)) (lf 8120639541) (lf 1540282755446259734) (lf 62129856946257))) (node (node (node (lf 172037) (lf 3260675) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 15435874311) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8523341871) (lf 6778806307)) (node (node (lf 1450129) (lf 3309867) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 117659019165736) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 128108608659625)) (node (node (lf 101715094462613) (lf 3277151) (lf 101715094462613) (lf 101715094462613)) (node (lf 434227) (lf 14631485526) (lf 434227) (lf 434227)) (lf 7449731147) (lf 139104396091565)) (node (node (lf 1297054836638056464) (lf 57349) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 136902151184537) (lf 16711885013) (lf 1085498367919587536))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 12080021521) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421873) (lf 8634112179769926238370)) (node (node (lf 12013756563) (lf 3506487) (lf 12013756563) (lf 12013756563)) (node (lf 12685025453) (lf 126455917625396) (lf 12685025453) (lf 12685025453)) (lf 1035945575395639430) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 3539303) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 128658162139236) (lf 33538661834773) (lf 33538661834773)) (lf 62127843434569) (lf 69826572574767)) (node (node (lf 3422871587) (lf 1572869) (lf 3422871587) (lf 3422871587)) (lf 103916399648939) (lf 14698586269) (lf 16712130775))) (node (node (node (lf 1417361) (lf 3211543) (lf 1417361) (lf 1417361)) (node (lf 97318121808009) (lf 15435874321) (lf 97318121808009) (lf 97318121808009)) (lf 5033746499) (lf 130307766132901)) (node (node (lf 117108257235091) (lf 3162439) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 1941613)) (node (node (lf 4093878293) (lf 3482023) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163456660) (lf 139654083887216) (lf 846777897163456660) (lf 846777897163456660)) (lf 186922681647124) (lf 140203907735759)) (node (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 14967070935) (lf 136905708339384)))) (node (node (node (node (lf 1204357) (lf 140204310388927) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 1572871) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 14967054545)) (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 125354526933016) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 131407277777095)) (node (node (lf 118208171548823) (lf 3473749) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783081) (lf 16643981384) (lf 106114751783081) (lf 106114751783081)) (lf 14027432133) (lf 139104396091627)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (lf 31339638497305) (lf 1108007568621101254) (lf 13577312605488510795824))) (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 127005338427555) (lf 16107044871) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 7181459523)) (node (node (lf 1812111379) (lf 3244337) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 128654135607336) (lf 3288703013) (lf 3288703013)) (lf 56630687899719) (lf 136905372803301)) (node (node (lf 119309428007061) (lf 3228003) (lf 119309428007061) (lf 119309428007061)) (node (lf 483379) (lf 131955757547606) (lf 483379) (lf 483379)) (lf 14027448523) (lf 9298240007368016167084)) (node (node (lf 12953329823) (lf 139269) (lf 12953329823) (lf 12953329823)) (lf 1116994424494424216) (lf 1117012018962530456) (lf 1085498367650955440))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920688686960707141640) (lf 1572881) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115557171377) (lf 55531981545509)) (node (node (lf 46730922074131) (lf 3440955) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 44535120437257) (lf 13355938164705535279146)) (node (node (lf 120409073885339) (lf 3457387) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 139653278580836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448525) (lf 69826438324303)) (node (node (lf 87650737709102135901454371) (lf 14227767301) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911211163) (lf 2072789) (lf 1144050661371723990))) (node (node (node (lf 1679493) (lf 3408153) (lf 1679493) (lf 1679493)) (node (lf 128104984289417) (lf 16107044881) (lf 128104984289417) (lf 128104984289417)) (lf 13356277955) (lf 1062977070778040484)) (node (node (lf 117110136316053) (lf 3408201) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 14362869846) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 62129722712109)) (node (node (lf 1286299) (lf 3391859) (lf 1286299) (lf 1286299)) (lf 4228276263) (lf 14564368581) (lf 131407411994799)) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 11658900734477227884572) (lf 14967038159) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 140204243140798) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 14227767303) (lf 1368103) (lf 1368103)) (lf 9298010295745849426076) (lf 1777825)) (node (node (lf 927837191354318982) (lf 3375401) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 136349643374616) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 9076870068535266394310)) (node (node (lf 963857191877664902) (lf 3408215) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030833321) (lf 14631469140) (lf 132503030833321) (lf 132503030833321)) (lf 15906480325) (lf 130307900350669)) (node (node (lf 10671579287) (lf 3506557) (lf 10671579287) (lf 10671579287)) (lf 106115288703145) (lf 9076798002144061472918) (lf 132507192107185))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 16912449543) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200551866543) (lf 15772459235)) (node (node (lf 5570224147) (lf 3424565) (lf 5570224147) (lf 5570224147)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 98531217785703672605851654) (lf 1117024664621465828)) (node (node (lf 7969822186296669536392) (lf 3457381) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840787) (lf 15302606948) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 9298240007367613317292)) (node (node (lf 12953329817) (lf 10200743941) (lf 12953329817) (lf 12953329817)) (lf 33539064487979) (lf 122610245001371) (lf 679987))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 14227767313) (lf 97318121824421) (lf 97318121824421)) (lf 869299194305052832) (lf 1603336999258325028)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 116560715481146) (lf 4228259887) (lf 4228259887)) (lf 1477220814650114056) (lf 130307900137643)) (node (node (lf 120409073868947) (lf 3162479) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 138553901154406) (lf 101716973740197) (lf 101716973740197)) (lf 5839167571) (lf 110620845065368920025317422)) (node (node (lf 15235063971) (lf 1785861) (lf 15235063971) (lf 15235063971)) (lf 855787295844155546) (lf 16980287693) (lf 25233924152))) (node (node (node (lf 918828892453732484) (lf 3522841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 16912449553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 15235342531) (lf 1062977070777794724)) (node (node (lf 7822230220957683957892) (lf 3162443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 15705047146) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 12684861589) (lf 3539315) (lf 12684861589) (lf 12684861589)) (lf 1396149973103820838) (lf 1761367) (lf 140203773452463)) (node (node (lf 88255274414894044026257412) (lf 139271) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472891) (lf 17114587295) (lf 208915598770236)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 1785863) (lf 56628003282983) (lf 56628003282983)) (lf 4228341791) (lf 1859683)) (node (node (lf 401425) (lf 3506473) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 102265856147496) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284410613892) (lf 9076870068535266164902)) (node (node (lf 10330428896601853558792) (lf 3539287) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855234388183685070992) (lf 131955623329876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6376005711) (lf 139104396091621)) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (lf 136901614280873) (lf 119311441764505) (lf 132507057856721))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 10200743953) (lf 22542605918217) (lf 22542605918217)) (lf 1144019871287689374) (lf 15504007363)) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 11611234469) (lf 116560312827956) (lf 11611234469) (lf 11611234469)) (lf 127008023044291) (lf 1117024664621449384)) (node (node (lf 32437539397651) (lf 3408231) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824099) (lf 16644784248) (lf 12550824099) (lf 12550824099)) (lf 16040714439) (lf 69826572574823)) (node (node (lf 2885984291) (lf 12080021509) (lf 2885984291) (lf 2885984291)) (lf 11584825526706189451290) (lf 2072795) (lf 1859763))) (node (node (node (lf 630813) (lf 3522835) (lf 630813) (lf 630813)) (node (lf 128104984289447) (lf 1785873) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 128108474425541)) (node (node (lf 83417800140907063963435012) (lf 3391811) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (lf 1486230763086635074) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 3375473) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571364) (lf 138554169589866) (lf 846777897163571364) (lf 846777897163571364)) (lf 5839151123) (lf 132507192090799)) (node (node (lf 8338730055520019054755) (lf 15435874309) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504365) (lf 69825364418639) (lf 136905775456441))) (node (node (node (lf 385055) (lf 3277083) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 1612349146651181126)) (node (node (lf 47830433718291) (lf 3342667) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 17047224446) (lf 62125695688745) (lf 62125695688745)) (lf 7315497035) (lf 62129722662957)) (node (node (lf 2214846487) (lf 3424633) (lf 2214846487) (lf 2214846487)) (lf 1396149972701069334) (lf 52232641372183) (lf 9372026984762365821102)) (node (node (lf 99517413499043) (lf 10200743943) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 140202699612367) (lf 2089087))))) (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 12080701492) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 1827033)) (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 116558433779736) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412161093) (lf 13208364209366475784230)) (node (node (lf 5838725143) (lf 3375445) (lf 5838725143) (lf 5838725143)) (node (lf 97318524526761) (lf 15435874376) (lf 97318524526761) (lf 97318524526761)) (lf 13758980293) (lf 110016382146554406048989228)) (node (node (lf 4228112407) (lf 3187075) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 12617996332616565440534) (lf 1657386792662171728))) (node (node (node (lf 303109) (lf 3285391) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 15436144742) (lf 96218610196643) (lf 96218610196643)) (lf 8523341855) (lf 7181492323)) (node (node (lf 1712273) (lf 3522861) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 14631108648) (lf 3020251173) (lf 3020251173)) (lf 56629748359235) (lf 136905372803303)) (node (node (lf 101715631349911) (lf 3318163) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 125358687682646) (lf 3959857203) (lf 3959857203)) (lf 6375989319) (lf 139104127590605)) (node (node (lf 10805829789) (lf 1105925) (lf 10805829789) (lf 10805829789)) (lf 136901614182553) (lf 14564368537) (lf 1085498367919587504))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 12080783412) (lf 31338833158153) (lf 31338833158153)) (lf 106115691389105) (lf 1876069)) (node (node (lf 801725406134829203) (lf 3522871) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 15906250925) (lf 128654940913716) (lf 15906250925) (lf 15906250925)) (lf 1035945575865442438) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 3359083) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 131956697071716) (lf 29140480991253) (lf 29140480991253)) (lf 62127843418185) (lf 69826438324327)) (node (node (lf 6644097059) (lf 1572997) (lf 6644097059) (lf 6644097059)) (lf 103916399648923) (lf 16980336845) (lf 17114783975))) (node (node (node (lf 1679505) (lf 3227927) (lf 1679505) (lf 1679505)) (node (lf 128104984289445) (lf 15436226662) (lf 128104984289445) (lf 128104984289445)) (lf 5570617411) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3227975) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 139650460008506) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 62129722712165)) (node (node (lf 10805813403) (lf 3506545) (lf 10805813403) (lf 10805813403)) (node (lf 3825623063) (lf 138555109113976) (lf 3825623063) (lf 3825623063)) (lf 1531270608053633044) (lf 140203907735727)) (node (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810925) (lf 14967070927) (lf 136905708208312)))) (node (node (node (node (lf 1335429) (lf 140203773386943) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1572999) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298023808194401697964) (lf 14967054497)) (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 126454038577176) (lf 102815948431523) (lf 102815948431523)) (lf 97926090784102505085681668) (lf 131407277777063)) (node (node (lf 118208171532435) (lf 3490133) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 16912449608) (lf 132503030849705) (lf 132503030849705)) (lf 1712333) (lf 132507057873101)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (lf 66524279119913) (lf 999917878962077846) (lf 1657386792661942320))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 783718705347707014) (lf 16107233392) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200686117051) (lf 7181459491)) (node (node (lf 3422724115) (lf 3309873) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 131952670539816) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 132506789388457)) (node (node (lf 6789122479188201341064) (lf 3375461) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 417827) (lf 136353804124246) (lf 417827) (lf 417827)) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 106113677893785) (lf 1187845) (lf 106113677893785) (lf 106113677893785)) (lf 1116998273120665752) (lf 14967070923) (lf 1085497268139327664))) (node (node (node (lf 684626317392527492) (lf 3162383) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724715757726105608) (lf 1573009) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 7121298999747529801888) (lf 59930162274341)) (node (node (lf 29139004465171) (lf 3522875) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477224663142154308) (lf 13355929156955920744490)) (node (node (lf 102815008776339) (lf 3244397) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 128658296356966) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16174948559) (lf 69826438324271)) (node (node (lf 11208532131) (lf 14228168788) (lf 11208532131) (lf 11208532131)) (lf 102816351084699) (lf 1745053) (lf 2039929))) (node (node (node (lf 1417373) (lf 3424537) (lf 1417373) (lf 1417373)) (node (lf 128105521160329) (lf 16107315312) (lf 128105521160329) (lf 128105521160329)) (lf 13624713411) (lf 8707908163813707907236)) (node (node (lf 117110136348821) (lf 3424585) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 1786048) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 68726792478821)) (node (node (lf 10805813397) (lf 3424627) (lf 10805813397) (lf 10805813397)) (lf 4228276247) (lf 14564368533) (lf 140203773485263)) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 17114587351) (lf 25502392428)))) (node (node (node (node (lf 1597575) (lf 140203706269886) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 14228185172) (lf 2751782947) (lf 2751782947)) (lf 9298023808193998979228) (lf 1712289)) (node (node (lf 1187857) (lf 3408169) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 138548666662936) (lf 129204361715875) (lf 129204361715875)) (lf 125907840311491) (lf 9076870068535266394278)) (node (node (lf 963857191810515078) (lf 3424599) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607917) (lf 125358553464916) (lf 132504104607917) (lf 132504104607917)) (lf 1941709) (lf 130307900350637)) (node (node (lf 12819095707) (lf 3539325) (lf 12819095707) (lf 12819095707)) (lf 106115288703129) (lf 1108007568553853078) (lf 132507192074449))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 16912539772) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 15369789635)) (node (node (lf 5570256915) (lf 3473717) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (lf 98531217821735768159698950) (lf 1080992019110461608)) (node (node (lf 7969822190145161576584) (lf 3506533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550840499) (lf 15436824678) (lf 12550840499) (lf 12550840499)) (lf 14966972619) (lf 1957999)) (node (node (lf 7084274890716363292816) (lf 10201636888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 11584834534455804051498) (lf 122060489179290) (lf 203416228479026))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 14228267092) (lf 101716168335525) (lf 101716168335525)) (lf 869299194036617376) (lf 13134568224772871192612)) (node (node (lf 46731190542357) (lf 3277119) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 117660227125306) (lf 7449485359) (lf 7449485359)) (lf 1477224663142154248) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 3285391) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996995733) (lf 139653412798566) (lf 103915996995733) (lf 103915996995733)) (lf 5704933443) (lf 132507192090855)) (node (node (lf 11476983971) (lf 1785989) (lf 11476983971) (lf 11476983971)) (lf 846779546229620890) (lf 16980287645) (lf 25233924152))) (node (node (node (lf 253969) (lf 3162395) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 16912621692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235375299) (lf 1892455)) (node (node (lf 7822230220957885309060) (lf 3195211) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 16107700336) (lf 16040583343) (lf 16040583343)) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 1286293) (lf 3252619) (lf 1286293) (lf 1286293)) (lf 1396149973103820822) (lf 52232641470535) (lf 9372026984762366017742)) (node (node (lf 95119098552483) (lf 1187847) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 122610245099727) (lf 208915598770236)))) (node (node (node (node (lf 873787397950718084) (lf 3195139) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912548903) (lf 1785991) (lf 6912548903) (lf 6912548903)) (lf 8523341883) (lf 6913040483)) (node (node (lf 663569) (lf 3522857) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 12886278184) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026932878448541828) (lf 9076870067985174806694)) (node (node (lf 10330428900450345598984) (lf 3162463) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497320592) (lf 136353669906516) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449747535) (lf 132507057823949)) (node (node (lf 14966841503) (lf 3441023) (lf 14966841503) (lf 14966841503)) (lf 136901614280857) (lf 16711885015) (lf 132507057856689))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 10201735192) (lf 26940786663433) (lf 26940786663433)) (lf 1144019871287591070) (lf 15504007331)) (node (node (lf 12013707411) (lf 3408183) (lf 12013707411) (lf 12013707411)) (node (lf 12684992683) (lf 117659824472116) (lf 12684992683) (lf 12684992683)) (lf 127008023109831) (lf 1925227)) (node (node (lf 32437673615379) (lf 3424615) (lf 32437673615379) (lf 32437673615379)) (node (lf 12550824083) (lf 16913219708) (lf 12550824083) (lf 12550824083)) (lf 16040845519) (lf 62129856897103)) (node (node (lf 3422855203) (lf 12080685108) (lf 3422855203) (lf 3422855203)) (lf 11584834533905444192282) (lf 1794205) (lf 16510632114))) (node (node (node (lf 630829) (lf 3178773) (lf 630829) (lf 630829)) (node (lf 128105521160359) (lf 1786001) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 128108474425509)) (node (node (lf 83418980732527781374738436) (lf 3457347) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 1486246156383649867) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 3408241) (lf 4093878299) (lf 4093878299)) (node (lf 846777897163571348) (lf 139653681234026) (lf 846777897163571348) (lf 846777897163571348)) (lf 1744981) (lf 140203907735783)) (node (node (lf 1351717) (lf 15436128358) (lf 1351717) (lf 1351717)) (lf 33539064504349) (lf 69825364418591) (lf 136905775325369))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 98966247473176) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 1612349146651181094)) (node (node (lf 2080579607) (lf 3178833) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 14227767368) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 68727060930637)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (lf 1515577) (lf 1540282755446358086) (lf 9372026984762097385646)) (node (node (lf 125905692565667) (lf 10201653272) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 140202699612319) (lf 69826438225983))))) (node (node (node (node (node (lf 548899) (lf 1720444884026638398) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 12482723847) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 1827025)) (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 117657945423896) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505183301) (lf 128108608643271)) (node (node (lf 84023517438318590189256710) (lf 3391829) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 15704342600) (lf 106114751783085) (lf 106114751783085)) (lf 1679563) (lf 110016824881924623630434348)) (node (node (lf 6375596055) (lf 3219847) (lf 6375596055) (lf 6375596055)) (lf 8120639529) (lf 119311441649815) (lf 1657386792662171696))) (node (node (node (lf 565253) (lf 3293443) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 15704342535) (lf 127004935774371) (lf 127004935774371)) (lf 11732696719070832476190) (lf 6913024067)) (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 125355600674856) (lf 4094009387) (lf 4094009387)) (lf 47834058006599) (lf 132506789404841)) (node (node (lf 88520954912905) (lf 3342687) (lf 88520954912905) (lf 88520954912905)) (node (lf 3557187619) (lf 126458199326806) (lf 3557187619) (lf 3557187619)) (lf 7449731143) (lf 139104127590573)) (node (node (lf 106113677910169) (lf 1089543) (lf 106113677910169) (lf 106113677910169)) (lf 864792845361676440) (lf 136903762026649) (lf 8892402629997261095088))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89462576903014139050622984) (lf 12482723857) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389089) (lf 59930162520133)) (node (node (lf 1220629) (lf 3359035) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 131953475846196) (lf 12684992677) (lf 12684992677)) (lf 44535120453701) (lf 13355938164705535475786)) (node (node (lf 102814874558611) (lf 3391851) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 136354743648356) (lf 33538930286629) (lf 33538930286629)) (lf 12396576851988690042896) (lf 61030076833871)) (node (node (lf 3422904355) (lf 589829) (lf 3422904355) (lf 3422904355)) (lf 105015911276715) (lf 16980336797) (lf 17114783959))) (node (node (node (lf 1286277) (lf 3277079) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 15704342545) (lf 128105521160357) (lf 128105521160357)) (lf 6644359235) (lf 130307497435301)) (node (node (lf 117110136283283) (lf 3342663) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 1572936) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 10537361557) (lf 3539313) (lf 10537361557) (lf 10537361557)) (node (lf 4228325415) (lf 139654620758136) (lf 4228325415) (lf 4228325415)) (lf 1531270608053633044) (lf 140203773485287)) (node (node (lf 29140078370853) (lf 16643981317) (lf 29140078370853) (lf 29140078370853)) (lf 68723570810909) (lf 17114587355) (lf 1121531562716496056)))) (node (node (node (node (lf 1597573) (lf 140204243271902) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 589831) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697948) (lf 14966988961)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 128653061865496) (lf 129204227498147) (lf 129204227498147)) (lf 97926681079912863791333380) (lf 128108608413863)) (node (node (lf 711652314142883974) (lf 3539285) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132504104607919) (lf 17046683720) (lf 132504104607919) (lf 132504104607919)) (lf 15906513101) (lf 132507057873069)) (node (node (lf 12819112095) (lf 3441021) (lf 12819112095) (lf 12819112095)) (lf 66524279119897) (lf 1108007568621101206) (lf 1657386792527724592))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 1035920284480454790) (lf 16643981319) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 140200686117039) (lf 106993846205060452603936802)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 136904835899561)) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417811) (lf 138552827412566) (lf 417811) (lf 417811)) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 10805813401) (lf 1089553) (lf 10805813401) (lf 10805813401)) (lf 1531963) (lf 14967070875) (lf 811091))) (node (node (node (lf 756683911430455428) (lf 3211535) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920724719606218145800) (lf 589841) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 869299194305118384) (lf 1603340847750594628)) (node (node (lf 46731190509587) (lf 3178813) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 12886425658) (lf 1433647) (lf 1433647)) (lf 12101424440460528091144) (lf 13355938164155175485482)) (node (node (lf 120407194820755) (lf 3309933) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 131956831289446) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16174948557) (lf 69826438291535)) (node (node (lf 11476967587) (lf 14362001413) (lf 11476967587) (lf 11476967587)) (lf 855787295844221098) (lf 2072781) (lf 3080313))) (node (node (node (lf 1679517) (lf 3473689) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 16643981329) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15235326147) (lf 1044961022799544484)) (node (node (lf 6641530511650192507012) (lf 3457353) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 15302393956) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 59930565189709)) (node (node (lf 12684894365) (lf 3473779) (lf 12684894365) (lf 12684894365)) (lf 3422871575) (lf 14295802005) (lf 140203773485231)) (node (node (lf 88253503491431971867082756) (lf 17046683653) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 14967038111) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 1148553160883421374) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 14362001415) (lf 56627600613411) (lf 56627600613411)) (lf 1564735) (lf 14564335777)) (node (node (lf 139273) (lf 3424553) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 139648178307096) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 8781695141208057757862)) (node (node (lf 1253401) (lf 3473751) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 126458065109076) (lf 132504104607913) (lf 132504104607913)) (lf 1695823) (lf 139104127639757)) (node (node (lf 14966579355) (lf 3359103) (lf 14966579355) (lf 14966579355)) (lf 136902151184565) (lf 14564384981) (lf 132507192074417))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 17046683655) (lf 26940786663461) (lf 26940786663461)) (lf 864796144299262110) (lf 15369789603)) (node (node (lf 82814444134824463330082835) (lf 3506485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 90673421238059478307651620) (lf 12886376500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 118211393151171) (lf 1117020816129425576)) (node (node (lf 7969822190145161560200) (lf 3539301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12148170915) (lf 15705260138) (lf 12148170915) (lf 12148170915)) (lf 16040714443) (lf 62129856929895)) (node (node (lf 1335331) (lf 11274616837) (lf 1335331) (lf 1335331)) (lf 11584834534455804051482) (lf 1794261) (lf 2023651))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 128104447402149) (lf 14362001425) (lf 128104447402149) (lf 128104447402149)) (lf 869298094524989600) (lf 1603340847750348836)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 14631256122) (lf 3154468903) (lf 3154468903)) (lf 1477224663142137864) (lf 129207851638955)) (node (node (lf 981871590655615122) (lf 3309935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 99517816152213) (lf 131957099724906) (lf 99517816152213) (lf 99517816152213)) (lf 5704933395) (lf 140203907735787)) (node (node (lf 12013854883) (lf 15301640197) (lf 12013854883) (lf 12013854883)) (lf 855786745484361882) (lf 1135026967093543068) (lf 25233924152))) (node (node (node (lf 385041) (lf 3195163) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 17046683665) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1017924579749298371) (lf 56631493189671)) (node (node (lf 1237015) (lf 3244363) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 16644571256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 68727060930661)) (node (node (lf 1548445) (lf 3375481) (lf 1548445) (lf 1548445)) (lf 1396146674166186006) (lf 52232641470487) (lf 9372026984762366017710)) (node (node (lf 99517145063587) (lf 1105937) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 140202699612375) (lf 16980484285)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 6912532515) (lf 15301640199) (lf 6912532515) (lf 6912532515)) (lf 69823216705583) (lf 7181475939)) (node (node (lf 1187977) (lf 3162411) (lf 1187977) (lf 1187977)) (node (lf 1053944578930204834) (lf 11274879016) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026937276964839556) (lf 132506789404901)) (node (node (lf 10330428900450345582600) (lf 3211615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497287824) (lf 138552693194836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5302214727) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 3473791) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 14564384921) (lf 132507057660081))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 31338833174537) (lf 11274616849) (lf 31338833174537) (lf 31338833174537)) (lf 1144019321196232862) (lf 15772442819)) (node (node (lf 10403111059) (lf 3424567) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 14631206964) (lf 15906218155) (lf 15906218155)) (lf 963883583311200390) (lf 61030211084387)) (node (node (lf 1270031589472165906) (lf 3457383) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 837768498751226002) (lf 17047437438) (lf 837768498751226002) (lf 837768498751226002)) (lf 8781650092566125297862) (lf 62129856897071)) (node (node (lf 6644080675) (lf 12482723845) (lf 6644080675) (lf 6644080675)) (lf 105016045559987) (lf 14698586317) (lf 17114800375))) (node (node (node (lf 9887797121271134814212) (lf 3227925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402121) (lf 15301640209) (lf 128104447402121) (lf 128104447402121)) (lf 5570601027) (lf 125909316706469)) (node (node (lf 83418980840616371454885892) (lf 3195205) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 113813212455107) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 3441009) (lf 2214830101) (lf 2214830101)) (node (lf 828761849185206420) (lf 136355548954736) (lf 828761849185206420) (lf 828761849185206420)) (lf 46734814781461) (lf 132507192058063)) (node (node (lf 24741763391523) (lf 15704342533) (lf 24741763391523) (lf 24741763391523)) (lf 68723570860085) (lf 1576312102153994270) (lf 136904835801273))) (node (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831894059) (lf 102264782405656) (lf 58827831894059) (lf 58827831894059)) (lf 46734412128323) (lf 13208364209366475784230)) (node (node (lf 47830836387863) (lf 3211601) (lf 47830836387863) (lf 47830836387863)) (node (lf 11215841098488869093392) (lf 14362001480) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315529805) (lf 68727060930605)) (node (node (lf 6375612447) (lf 3473785) (lf 6375612447) (lf 6375612447)) (lf 3825639465) (lf 1540282755446358038) (lf 9372022478413690945710)) (node (node (lf 125906229436579) (lf 11274616839) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 140202699579599) (lf 210015244632158))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140204310388959) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 12483354682) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 1826977)) (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 14630977560) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 135805726957799)) (node (node (lf 118207768879251) (lf 3424597) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 16107044936) (lf 132503030849709) (lf 132503030849709)) (lf 15906480331) (lf 132507057873125)) (node (node (lf 6375858207) (lf 3375485) (lf 6375858207) (lf 6375858207)) (lf 8120639513) (lf 122609976533143) (lf 13577312605488510795824))) (node (node (node (lf 1122437) (lf 3318163) (lf 1122437) (lf 1122437)) (node (lf 127005338443943) (lf 15704580202) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 6913024035)) (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 126455112319016) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 136904835915945)) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187603) (lf 128657222615126) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 9298240007368016167116)) (node (node (lf 10805829785) (lf 1106053) (lf 10805829785) (lf 10805829785)) (lf 1116998273120764056) (lf 16711884953) (lf 1085498367919390896))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145828) (lf 12483436602) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115691323553) (lf 59930162520101)) (node (node (lf 29138736029715) (lf 3391803) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 40136939708425) (lf 13355938164705535475754)) (node (node (lf 120407060603027) (lf 3441003) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 12396716465226540220432) (lf 61030076833839)) (node (node (lf 6644129827) (lf 1089608) (lf 6644129827) (lf 6644129827)) (lf 105015911276699) (lf 1745101) (lf 16577781975))) (node (node (node (lf 1417349) (lf 3375385) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 15704662122) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 1062977070778040516)) (node (node (lf 99516339658901) (lf 3375433) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 14228652116) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 62129722712141)) (node (node (lf 12684861595) (lf 3359091) (lf 12684861595) (lf 12684861595)) (node (lf 3825524759) (lf 139654889193596) (lf 3825524759) (lf 3825524759)) (lf 186922681532436) (lf 131407411994831)) (node (node (lf 55528357437477) (lf 16644087928) (lf 55528357437477) (lf 55528357437477)) (lf 11658617006051033448476) (lf 14967070879) (lf 136904768684216)))) (node (node (node (node (lf 1204359) (lf 140204243271870) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1105992) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401632412) (lf 1777873)) (node (node (lf 1695919) (lf 3309863) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 131951596797976) (lf 129205167038635) (lf 129205167038635)) (lf 97926681115943859833552900) (lf 131407143297191)) (node (node (lf 963853893275631750) (lf 3359063) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106114751766697) (lf 117661971955796) (lf 106114751766697) (lf 106114751766697)) (lf 1679557) (lf 139104127639781)) (node (node (lf 14966595743) (lf 3473789) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 1108004270018969750) (lf 132507192107241))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 1035923583082487942) (lf 16644104312) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200686117023) (lf 15504023779)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 98530627489893313900199942) (lf 136905372803241)) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840803) (lf 139652339056726) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 12953329821) (lf 1187973) (lf 12953329821) (lf 12953329821)) (lf 34638710399019) (lf 14698504347) (lf 811059))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 10920724719606218129416) (lf 1187912) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 869299194305118368) (lf 1603340847750594596)) (node (node (lf 46732801122323) (lf 3195197) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 12482838586) (lf 3288719399) (lf 3288719399)) (lf 12101424440460528091144) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3342701) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 136354877866086) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1080978823360118928) (lf 69826438291503)) (node (node (lf 12013838499) (lf 14362386518) (lf 12013838499) (lf 12013838499)) (lf 855787295844221082) (lf 2072733) (lf 25233924152))) (node (node (node (lf 1679533) (lf 3490073) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 16644186232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 1062975421309026468)) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 15436611686) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 59930565189677)) (node (node (lf 1319069) (lf 3506547) (lf 1319069) (lf 1319069)) (lf 4228177943) (lf 118761551593620) (lf 140203773452495)) (node (node (lf 88255274378863047984037892) (lf 17046741118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 17114587343) (lf 25502392380)))) (node (node (node (node (lf 1597587) (lf 3162371) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 14362402902) (lf 3154452519) (lf 3154452519)) (lf 4228341807) (lf 122060287901856)) (node (node (lf 270353) (lf 3457321) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 98967321215016) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 9076843046387410583718)) (node (node (lf 10330428900450345598996) (lf 3490135) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7084346957107568115856) (lf 128657088397396) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5436465223) (lf 139104127639725)) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (lf 101716973658265) (lf 136903762043093) (lf 132507191877809))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 31338833174565) (lf 17046757502) (lf 31338833174565) (lf 31338833174565)) (lf 1144019871287689390) (lf 15772475619)) (node (node (lf 10134659219) (lf 3522869) (lf 10134659219) (lf 10134659219)) (node (lf 11879686315) (lf 12080185396) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 1117024664621465768)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (node (lf 12148170899) (lf 16107913328) (lf 12148170899) (lf 12148170899)) (lf 14966972615) (lf 69826572574827)) (node (node (lf 2617548835) (lf 11275378728) (lf 2617548835) (lf 2617548835)) (lf 11584834534455803985946) (lf 1794253) (lf 2023603))) (node (node (node (lf 368669) (lf 3490067) (lf 368669) (lf 368669)) (node (lf 101716705222823) (lf 14362484822) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 130307766132963)) (node (node (lf 46732801187861) (lf 3547567) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 125356808634426) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 136355146301546) (lf 101716973625493) (lf 101716973625493)) (lf 5839151171) (lf 132507192090831)) (node (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 1826911) (lf 136905775456473))) (node (node (node (lf 647185) (lf 3244315) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 17046839422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 61029808136231)) (node (node (lf 1677910035) (lf 3293515) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 16913006716) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 62129722662989)) (node (node (lf 1302559) (lf 3408249) (lf 1302559) (lf 1302559)) (lf 1396149973103722518) (lf 47834326425623) (lf 8855513644349823500462)) (node (node (lf 125905424130211) (lf 1187975) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 122610245099679) (lf 16980476092)))) (node (node (node (node (lf 73733) (lf 3227907) (lf 73733) (lf 73733)) (node (lf 6912598055) (lf 15301927012) (lf 6912598055) (lf 6912598055)) (lf 69823216705567) (lf 6778806339)) (node (node (lf 1319057) (lf 3195179) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 116559507521576) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 136904835916005)) (node (node (lf 84122774184073) (lf 3244383) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (lf 6375989323) (lf 139104396091597)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 136902151184553) (lf 136903762043033) (lf 132506789224625))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 31339370061861) (lf 11275477032) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421881) (lf 15772442787)) (node (node (lf 12013723795) (lf 3473719) (lf 12013723795) (lf 12013723795)) (node (lf 11879686309) (lf 125356405981236) (lf 11879686309) (lf 11879686309)) (lf 1035941177349128326) (lf 61030211084331)) (node (node (lf 1270046982769180699) (lf 3506535) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1482805) (lf 126459138850916) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 69826572574799)) (node (node (lf 2886000675) (lf 12483338298) (lf 2886000675) (lf 2886000675)) (lf 105016045559963) (lf 16980336853) (lf 16712130791))) (node (node (node (lf 1286289) (lf 3277077) (lf 1286289) (lf 1286289)) (node (lf 101716705222821) (lf 15302008932) (lf 101716705222821) (lf 101716705222821)) (lf 6644342851) (lf 130307766132933)) (node (node (lf 99516071190675) (lf 3342661) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 3457393) (lf 4093911069) (lf 4093911069)) (node (lf 846776247694688404) (lf 138554572243056) (lf 846776247694688404) (lf 846776247694688404)) (lf 186922681647172) (lf 132507192058031)) (node (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 1576329145188204574) (lf 136905708339416))) (node (node (node (lf 1302673) (lf 3277089) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 12886147096) (lf 58827831861283) (lf 58827831861283)) (lf 55530505150531) (lf 1612345298024710182)) (node (node (lf 5838675991) (lf 3244369) (lf 5838675991) (lf 5838675991)) (node (lf 11216124826914795126800) (lf 1785928) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7315497029) (lf 68726792429645)) (node (node (lf 2080595991) (lf 3506553) (lf 2080595991) (lf 2080595991)) (lf 3825639449) (lf 1540278906820018198) (lf 1974385)) (node (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 140202699579551) (lf 210015244632126))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c6294d358d5a2752699c997125534c61d089c09a5f008c00f8d2a9a5b30542bd4d2992f6244a687cd0f00aa26c41cd8023003e27046938d2919b21efc60189d9139232b44828909105a20c4449893119fa275435689b51a57086c1254d2980aa169c4d84d278b4e1f9a692c997121d300e3db89ab003a03a4601835b058a0d72687c9cd0f8201544d88ce1873633762cf87e2992f3014495405581fe0152469c85112a6234a641c2030d5619a2467c985119d319e31189a1895219e248dc6310f75015602a8d0f13ca0e3444bc02300420c8463342458a32337202acd0f13ca26e41c389cd0042007c48d87c70f8a27644f68ce1023a067c68789e5070e270407d805513521f444be8831112e09144d08c971095246e07a8d0f13ca246c4f68387139a320c3e84d23872232ba641cc83139200940108d2192ee347e41689050acd246e48d89b898fb0e4463e491b803e008468789e5070e03ec4e08ce1023a067c02a89a90fa225d44be88371062265444b82450ffe200429381a110f6206448d85dc848b008c00f841506de106c4de83eb08a2113c17b83910489347619983eb06b1346e1c8831508952156492882b80fa20ac42a482390a2208c49085dc9a1f03fc6874d1987ba0ed268bcd050ff9317e2a88c5e9a2b1ee436c4d1382a216ca688c9d919fa2752687c9cd0b362734629c0f50f82314a686c469097d342e190834c9a1305441ea489b8e3601c241ac8351135341e3a687fc912b25ec44a4d05988a24aa681ccfb0fdd34066318c0099ff1b843f64cfd804a008c61a4cc98e361eaa38fc71f199133ee5b888b099f32dc44834cf78e7233d630d867899e712a4678c61b0cfd33be65689c899db186c39c867a99d7332c4494ce98ede2032673ccd710d13396177809097672ecc4ca4ce38d461f7a670c86f1066337e4bf87d099bb146c3fe4cdb919a0fa266cc3950fc5335e4c588ae99ab30bc3fe4cd38bc21632668c7c1199f166c3f14ccd91d2332e4c5892c99931c840384cc7823a33164bf8cc3924e21ba5fbc7c117ed304e60987fe998317ac4084cbf8e861a0a65ec82f12f121ce4c18872997720bc4bc87ce9973200429387fe996f0ccc1e74875930a21d265ac6f517fd311e6238800996715ec29287fc99631cfc3fe4caf862a114a122c245136932b60128021194d32ae3b0854b0f4d32a64be8bcd0cf5329e2a88562994b22cc1258ca39062225a650c7b3115a265c4b34c9f8e4a01c264ec7c51905326e3538c99873e1f8264bc81910f6068264ac75b101d324e4bb8c9193162622647c7c118e1323662288ac9917165c3f14c7f917220dc63f4c89971222b2643c82d127132162eb858c990716542f5858c9903307c1254c319862225a63fc891049531de2fb8592934326a44d087d112ea20dc4ca88010ffe149c63b4c2b985622e263ec31508a931ee607834898f313b42d94c778e9e01f245bc835116d31d61cf8c73862a09d2638c59b0fbd31b6636890498df20dc4ca87fe98db20b4635c9770fa131a6201807098cf1f4c4bb898b115e0d32632c8331215318e2b18c61926225844844c5f8ac60d3462ec90b18b7249c45a4c599316241262bc3990fc931565e288b298a716342f089d098a31c643fb4c4f8722080c1374c4d8e72312e3ea8c498ffe311e4ba8c45932e2652621c6f513a9310633c8c3f980a25d261ecbd70fa530ee4bc897b12b930e62fa8592986f129c33c4c358c361942619c8ed186325844be4c2f98562652616c9731119231641b88c4983f307c44b4c2b906e30a64ba87d2984f0c8c612c02300420d3260bc07d182e2132611c69f0fbd308641988ee983f20c460ec97d0fa9306e38787f6983312b42bd85270cf1305e40e8875027930564898c1392f6266a608c3950fc1238e4b988e2981f1f4c5eacbd5115d30362008454981710043fb4c0986460f741a44c078c4a155c3d94c05932e24da601c7b70ade0d6c0ba850f00e13006243865097ff186c3274bfd8f7a2fee2d387e297f31bec37e805c97ef165c2c64bf58cda19a4288871d00e12fce33686690a2212625f0c53917c12fc614b86de97df187437186c697db0894353869697d71d740484be98ea61b7a5f3c7bf0f752f9630e86eb0d892f8e4c38943932e250a5f0c2f301212f7e3de880c97bb141c15e807097b70a1c1e84bd98c761eea5ebc92d17ab262c4bb4bd3820604045e54bd186e219ec5e7c8bf179b258449e4bcb843a087c5bbcb77000d2f260ed866e978f1f1421985ff10292f164188930978703fc1b94bc1890e157a5dfc21b06e12ef62be85611766243a5ddc5130dad2ee62fd85f901212ede41688af06952ed631b87ba976720dc4814b91800e07ac5c84bb18b8601c25d7c3390676006a5d6c6d90dbe0b24283807097570bbc0ec4ba98eda1dac0484ba7909a2e9602e8ba3903a21025d0c22705e92e7e39a867a973b20640678b9b902e001a5ccc63d09da1b725cbc0cf172b035c5c9c0071723017440b8b8f930620fa5c6c7d306e22e2e4ba8b89932e22e25c0cb8110952e1e4878b85906e2e0e4ba87cc9703260c47d4b7f8e2e1c540384b7d86660fac1e74b7b88361ffa5bcc4e708e92dde03e881b130a21325bac84d00f92dce3f58b71905e26325b7c967132e25d25b6c46d08d61b5a5b5c38115692da60a9800900e1) (ReplayFast.packedGroup 6 0x90408e4dcb80be26bc1ac8361066e03ba6d2c61d1bcd20760dd8a3f03d2290c0f081e712d224b448281db14ce187440e8da51b96295c2cf85971476294c6f3c64d0dda159c2af85531bc1372e5338de71b96294a6f4c8b9132e219a6e5ca670c3a19343758dcb14e5379e30e85511ba6158c062835c9b4b299c30e87dd0c9a028c05086e10dc636926f2ca731bc71bac3f64de193e626ac04980c901a62e4a6efc7bd0f7537761fb8a471bb70ca43d94dd3863e1eca245c395149506ee0ed80a1013a122c53181bb14de1a9c13b839f14952e9e1b8888b982622f20ddc48b14c606ec533892d171e29ac445861d0c9a028c05086e10f552e3e30e86e30c99222e30e86a50c9a1b8c53541bb8916299c6e981bb14d520be2bf84c70231206e4c2881a904f2e9c03e41bb8f9a25fc419886f12f220bc4ae8975106e243c45c864b04662514496861d13e626ac5278dbb090a11ec52985a30b2a28ec52b838701fe209c1ba87b1064215fc0dd84c505521e32413c0ff13e626ac04981b7104e15fc26284c70f1a1e0c08c811b05520b4c0ae822100ba2e3c445482793e626ac3d8855906e6001c16d88250442209c4474dd383b6122c53180a1013a1a94138827704220dec3ea8975106e22e46e98dd9890e293a6dbc0ff0afd06ee0dd8329065a07b44418819102e2274003845b0d8a36dc3654dd394a60dec2d185951476295c07f83750642374a6ebc85b01b919f607f83748917299c30e867d14d61b8c39a892d0c9a207453787cd12ea25e441b882f126e257433d8785036e0aa4245481d949e121c2d08a52891708cc48289f31356024c3e6897512f220dc417893712ba19ec33c87830f0a116427d84c51bae207440d884111ba001c02e848b019a15542b04dd7859e024c45382fc9bab0c841b94dd18d9a1b1c27c84d88cfb299c33e86eb1b9a29ca6e7ca531b9716fc52d4ca781a20d2a606c0d5194d19f649681db14ce187432180a1013a1934527848714a619f45378dcb06f609b41088c0d0cf62e165c28936981b0dec05180a1013e018c03087330f4e1cbc1c08a4b181a290a6e5ca670c3a076c527848714a619f4537847b014202743e98975106e22e449b8dcb04da084433d867f0e661d0c3a387450952374453b4dcb94ce18740ed8a4f090e294c33e8a6f0fa625fc419886f12ea20dc49b890f117211ec32180a30142018c0308dcf0e661d0c3a387450f4e29dc3978dcb0cfe12a46e8ca570b321f1451d880f082a27cc4d5809306e20ddc0dd832d01f62dda6e5c74503b6372c20a8dd507220e745218a3b064237441b94dcb8cee1d0c53b87450e6627cc4d580931b96204c3e285d714ae2f4c2c04dd5810201fc20a84351baa290c1fb83330ad60d7a6eac9f31356024c19f8321074e0dcc2cc8bd314ad373e33c867b0952131c2538a570b3228ec6e88dcf1ba7290c1c88a4a9ba327cc4d5809301ee03ec5e54dcf864227cc4d5809306e6046c08c817b018e2f2a33ec0a3014202742cb85a50d5e295c51d87a904e209dc254873304220dec1cc867d148624f419080ff106222fc1ba4dcd8b72296a6e5c733101d372641f805c9b8f0dec3e94dc59b76293a6e1ccbb0fdd37063e88dbf8dca2dce5b989789b7b154406a85609b77121c3264db9871a1f426dbc2d9050136d620a83cc9b67318c3264b9b90322e6a6d8c4151b5f0f5c2284dad8bc2296a6d5c4a90af536a65b989069b4f1f3406a8da39b4625fa6d2c7ab14d5368e6328560997732ec4c64da181aa0d2a6cfc64d1b3b2dcc4974d9b8dca36663f58d979aa626226cac4870c9a31842af495580fa1d44429892312a923c606a81e907120d32206c98311e1102e206806b0815364e6c985d118d1364e3fb85d30e3d364630d861d169e1d4c5ab4d8f8fde36364c38d8b906e26545bd4cc98a9a332205fc0bf0219362628685090ccd361e3af82290d2536162e68c9f1b071fdc634c5cf18d1351625d8d449b03144c03885cf0e5d35fe28784989afb1f1c00c84b90d221a5c3af822a9af7166c5914d798b362bf26bbc75f0f5135d604f80a314ae166c30b4d739ad635c63928bb09adf18bc3364d6d9ad61c845d84d6b8fee100c5d84d698712010c08e4d678316065c2284bb18b8a2ec26b2c40106b5358e2cc858e97d71d7c5f54d6182de1c7a6afc0230042342a6aecbd70f99225e1c088969ab70b9c3d04d559aaa27226acc30f04ed35566aa8cac9aaf158c6aac9051aa720b46a8c9770f99353e4008d4d9336352e65e87cc9a9325844764d4798921f326a2c75d0d21350e37086669a831ccc66a4d3f84221a6a69ec9dd0dd6275269dc7d1195a34e662c89769a6b0b140384d278fee0d6c0b98b7e99df0e6c3f14c5387361f82601c9e518a60dec6938d390f821efc4e689d906ce300c4dc837d136a1ab467789d498071efc4ec87c1139a01544d885a701ea26ac4d180250042007460189c90aa2158c48489c1106206c4498813319fa34d40264d3980aa26c42d38d3186f61f8a693c37b00aa349c4d84d2f8fd6343e622898699df271430d84a919fa325c33f4c5393ca343c4dc80551362008c0108c53139a34c469c87bf13b20c841a688af116622d441688311066224c498890b19de1f9c67e89d50d5a34bc4da4d3980aa26c46988bfa99df16946774d378eaa2f7a629c0551362)) (q (ReplayFast.packedGroup 6 0x37b64d789f71bda1eea75cc48b0146027c30b4eb7873a112a75ac9391d671bd44164eb194b625dc4bc898b12f626244cd8e7d0fd61fbc3ff8b7b14ce1b841eb8415148e1b5c2d783ce9d5f10543ff4ead8af619e4755cbcd12293aa619e87ba99c71efc6714ea79c4e1ff2752c2250d253a8e199891a9d4338743ea4e9f933a1e2c74ec96112bd34e63e68d390abd3a6e3e285889d330cdc3dd4c5b8c5e080c350866c9217242c62d834a9d2f1f144064e95895233d20ddc75b0eca29ac53381bb1d271b8c6fb4e918e7212a4747cd2d0ff93a3670f83729d170dbc3404e898fa625dc4ba898b132e25a445c8c071d0f0dcc5e983709d0b213c03e4e8381fe3a06254857e988331043e64e7f8e661e9a73ec6e50fd539ee00b81511bc920de53387350f9a25d441b893718ce293a73ccbe30d8d39de333868908e9340e68183489ceb16843f14e738dc219a2738c3dd0fdd39be07a80c2905b20b44c487ea9cdb1b847234e6b926e20dc734c9870fd5399e10d83749ccb0dec65d4e638eb61d54531862314cd122e2458e618b6a296a645c7c11915397e3e78e5d8dea2dca72dc3d71b85396630d8df29caf30144c34e558f06394e4ca8e51932e2562727c0e90269393668787ee9c971fac724cd0f0ff9391e5b987ce9c8b1ce4721cd4d0ff939061e087ba9c7f1cd471ec6230cf138ee2288a4a9c731b843fb4e37818a11dc2b74e3583d22ffa699cd33117138ce6028902975f2ebc3dd4e3183b636b606a834c891736b42454e2f84361ecc33d8c87990e25a2716c3711c57266c714c97b1179389e4cd8e2592f624ea711c1e9069231546004e2181aa368e6d187d29c3f245c70dc927118138366ed837112d2262c45d4967906e259c3d94bbd9222262c4b4448b8c06294c52b848b14de2ef42a885d71c3628ec1c387d11c1a25d270dc09f013a04cc096837b018a18063e88d391c05122e529809d177a027c245813314761f8c52b85510bae020c03f87b70f7a180470585b9121e29cc41b8903130e380c70d8dc787ae1fba245ca5714a6175c2458e23147520ce419890b1c05122e2458dc7148538562458a429b8f154406a8e151c052ef607a8a5314ae15442eb809f013a38845218bbd14de15f470f890f018a035441b8a3b12ea371a5deca530bae388452180f514ae15447128a3b01aa2ef2712c09f013a01fc4fb8113016e04d4711c3a11495388604f809d00fe27dc7108e2314de04441cd81349c4703d452b8551013e027403f89f70afa243c41b89750222371e6e381349c4303d452b80c51c3f15445de4e1d9a4a25d270dc0c501aa0d6c5214e159c1a240a707ce150695373e4c687ea9063293c533861d0376373c53986eb0c9e24c441889090b42294c5e0c5511781373e0dd8a670c3a373c32786e314d6293c6008a531c1e296a70cc5510abd373e6e78931106224242a88e179bb2157a644cc8906e5385669288ac9c271cdc3fe4e118e661ff268bc61d0dc61cdc68b864e9c1f293c0dd864314ce018c0308e0f0b7e1cba707c61d014602843d587a70d461ccc53184a90cf224dc41b892b0c9e1bac2df8a729c1b20dc4878e0b81fe15f2704c7331019381e6ae8c009c0b0e643f04e038aa21582700c61d1bff35743274dfd8faa2f5c3274dfb8aa22dbe3d98b6f0fa537de30e864e9bcb13c42d94c398f8a30e26eecdbb090e318a6ebc931106224242b34dd38e8619e20ddc1bb1495354e41b89671bb5206640e8de28377206453781bb073e0e5451f81e9148506ee53381db0c3a06ec4168939103229bc6a98a3f03d2290c68e8a471176028404f8453082a0ca46e983730b36169c52b80ff1475374e1c185a7147537163998da5843619ea6a9c0a1013a09b413b82110d5e1a9c5358b9f14c52dc63f8881d96e224ba40ccd530375205e254867e8ad71d0c33d41bb94ce26240dd8a3f03d2290c2b583d7149610046f2456b837628fc6e281e9148615ac6fb8a3a8ad72074537856b037628fc6e2837b0fa625fc419886f12ea20dc45c8da50ab607a452181e112d2076c533861d13e626ac6fd835f063e374c2ab855901fe0dd40038ddd0472205c08d881902ba375a6fdc81d14de15ac0dd8a3f1b8a0dec3e9897f106621bc06280ff1bb937e6242864c9beb11ec25084d09bdf155c5cd4ddd86f604640218a4e9b8b369440e8a6f0ad615c40dd8a3f03d2290c0ed8ddd14760e3c3e9897512fe20dc41988b910de37141ac8361063e031407f8375047204626e2c3d7037628fc0f48a43131237bc6e24ddd813e027403f89f701d20d740958337022537166f28a669b4b15ac0dd8a3f03d2290c4b4892d03b6299c30e8a530aa2374c6d28df506b13696533890512d206ec51f81e703c207a4521856b125a294c30e85511ba6076c6e28a731bba28ec6f58da50ac212046f04df59b8a37bc5394dc594a618746e24ddd825237741af456b837628fc0f48a4314ae15ac6fa8df78726292a6e2c6eb1b8937d649681bb147e079c0f08df514a6241451d8a67149e121c6d24df58b2a295a6f9c21b0cfd15ae4968a670c3a15ac53986eb0b2a293c6dd8a528ad715ac2ce8a3a9be3154c2aa8b929b971f4c5c583728ad706ec51f81e91486076c6e58def0ad60d826e5c11503d2290c0ed8dcb1bdf10045254ded866a0cdc00d4deb8c3a1bb4244864c9bcf) (ReplayFast.packedGroup 6 0xcac4b9888d04413c9e58a8a1314a6272c3e68f2712ee1ccc39a898b162e24b478b8bff052e076c11882729773284c52987331772204a7adc6e10dea2c747acc3f10fed3d5e19d87ba9ea71ccc3fd8f529eab02e40b280f09ea7160424f86949ea307540e983cc9e9f0a6c1e64f4d9ca61e125dccbb916213d2e07f8a829e9330547054f479a1e1fb27a2c98b13121fb27a1c21106e93d061e783d106720a6a79fc7f71639234e10e86270cf5109639d873d00fa234c2124f3d95060e1c39c87cf12ee25f44c589611312257c7958b1d07e2113417b8e390f093cee3a187fc97032e0403e4f39852e0f3279bc31516313cd61eb81db06913cce3e087e49e63080c68e4f2f92be24f43c2867b05ee084413a4f2d8e723cae37a87850fda0bdc794c3d708993c9e30d897712fa262c4b0892d12be24f432787850cf6076c17b821104d93c960d4814f03393c6e78d86789e47347455c4f218d5e1f8278fc6ad0fc13c7637a87ec9ca3394449b4f1b8f5a15fa78cc7850fda32444ad4f1787aa0f340b38bac91371b843c647298e3a226a393c72700de1ca2470c98311c13c56194841b076910e6036806b0e5510de21c808b086d3c4e25487cd1c3a1602788c4230bb62002787ce5516f53c363d78e1b0ffd304e609893a9e170bb414d4f098ba617440384f078b9a173c0384f058a2e15ea781c7cf187e19fa780c35d06b205c40774eff8c461eca5f9cbf31dfb00b43364d958c36365277dc6af1c093be64b487b29def086c5e8c62317a1333666684d09323086c4c8867899cb00f46724ef58ec610c44074ef3805200b42b74ef194360242777c6a90ce13bb61be8eeb83d23b8c71a4ee9945e0242773c1970b25376e30d861d16952ef66ed8bbd1c15321e25487b3190e19e2772c98310953b8e62a83489dbf11ac2784edd8cf2325c3264edb8f662ef42bd49519306254271dca5f00be296c2df8a530aa201845378dd99bb234e26f0c323069126562af8c610ca126465e7837080c3296c2dc806092630f7448ac98d0fe1241e3de87de920b1bac3f541c58dc21faa0ddc21b0d01018652d85b514e6017c0308a630916028c04f8a530aa2185c2d38a3b149e12a40dd8a6b038a241c33c86250c4e24144c589111b6d20ce06a88331321241648289890abe15843f584830dfa3782483c7330e722f7c53b41c58aa224f44b089151b6d06ee5318551095206ec52f80a301421aa43d587a90dc21c1c3998a670c4607144c589390cf107164828989128a25a42af85610fe21b1c3d9848308f207141528de08377028c050861b090e157c48189051212265c4c58961126e23a4498867909a23afc399804314d628fc35787a880c3293c02f848b0376296c76e8a770b7229cc2da8a530aa23b6c31b87bf0ae2020403089f701063b7c399875314d63b5452f80a30142027c30b85a714761f847718903120e265c4bd8995131a1ffc3f7841507ae38ea771c5610abe035423b8ed714853b5637a8ed49dc325ec4834edf8c6e1efc34884bd003213b436f85b305320f2c3dd4edd8f7e20c276dca5b00be1a7c3518a5f14d6293c6e68a730dea16d452985511dab121c6d4cda90abd3b363c18ec5905a256a418c765101906ee02f8a5b14ce06ec34f86a314be29ac527861d0dc620c42df8a530aa23652418c6e30c3a29cc52d87eb131a25ec497864d090e20c270bc57909a506ee0dd8e158f7e1f7a418c5b514a506ee02f81bb0c5e20c20ddc05f1d9a373453387bf0916018403187e11c2a29ac3968ed5101a29cc3df805f00c226bc0318edb14a615440dd8a5f0cce19a424c8ec5003211a410382530d2d06ee0dd8c611c2d3b6e2b4866714be39f440e81ba9db325ec4974ed580c601846e6872d0f7e020404187790d22017c2b889f7010612f42348667106138563df87e114e6017c52d8ed50b6a169c5298a3b0aa21fac4c6897b120e158406a8e149daf3b143364ecd8d3e20c64188a5e90d725ec4354e1b9d9a2672477ce1b11dd017e75c805f14de166c52b4ec98dea39ac67b48eb92f623aa02fca571b9a3b2453b8a7300be29ac76b87cf0146028404f897712f2262c4bd898913361fac3f786e107ae1e9c39987ff082a38ea76bc48b0146027c1c38a3b0b3a185a76ac0a301421b843d387ab0ea61a7453386eb14bd3b4e31187431b493b461af8a429187235c4614ecf93361ffa766cbcd0cf13b2e07a85929d931f1452d805f14d6122c051809f00fe27dc04180630c2e3a5c2ce87330eb6398c3aa8a630f9a25f44b0893d0cf2127c2c9810d1d8f005c05e8de480bf296c2da805e9d8b0d443dd4ec39b621ffa02fca5b0b72017a760c6d507a937b6101826c818303040a9466b81aa159a02fca531d72122c539859d149e28ec02f8a630f8e28ec52987cb0142027c03f89af13ee018c1c387cd1b3625dc533898b0c6e262445787eb0fde397c37083d714be3ac46f6849914860c8406a834d1496076c22a866b0d420ea2758c7c7002e12e4086859280bf296c245807f00be1f346cd897714ce262c4968ebf14be18c47608a431d621edc19983371bda054c63c4eb18ce61dfc04080830f761f1453b877b0e723ac2760c3870f9a25dc4c588af1312028404f832101aa39c41a58a4707ae292c22884150856313453b4ebf8c361bd46dd4ebd8e661b6275dc4870acd))) (q (q (ReplayFast.packedGroup 6 0x212e399826716320c544898b1b08b20e745418391157236e44bb898b1312294c4e5884b07ae0fbc1f687ed00e2213e370854d0f4d212e399826716320c545d48a1314a6272c22881af0352213c58a874310962c5a427c6a50f5214343d1854b00e2024415e8ba09097191c3d38d150a9a0a3c03846478e161c34038426792262c6c57d8459073a2a0c1c88ab91b7225d44cb88b912f225ec4cd897d12c2257c4bb898b115e0dec5d4823314a227245088a531396099c3238b1d07e2212c58b884d8b9e2102425ca511422384c3ff81871c720c843c287831e6a150403e884b1306229417e82ab05520d22420cb7f0fed20fe14783cc8c8f36e44bc897b133625f44b0895f12ee262c4578989064220fa133c4591752294c4e587330e721cdc58a8b170c6e191c58e83f11082099c12b86930f6e1fdc1e7816916fd21061f88a53139611440d78b7f0db20a3c78346479752244c58d8afb08b20e745418391157236e44bf892710de25d44cb890f117225dc4c588af125a0c841bd80d10c8e2ebc587464781fe0dcc1ba821112b111664898b1b1426294c4e5845916320c54226845307ae0fac1f883ef07da06c455c8b1d00e2012c19083810f9e15344bb897d131625844c488af127a1fb41a4888d0dc2076c35586a50f4e09b45898b150e660844323867a88b3244c58d8ba915f629444e48a1114a6272c7958ab907021f3c4bb897d12f2262c4b0897b1312257c4cd8459109e0bdc187878b0f0a15047be87ff0842108c03e884d130a21047ba484f92262c6c7958ab907021f3c4bb898b131211341eb83f10fde2c7222ccf2b1572294c4e58e41061e3df47958ab91c820c3c18482f717521ce458a873f0e82244c58d83810f9e25fc493886f12ea265c48788b912f225ec4cd897d12c223b44af8977131622bc4c4892d06422bec1198a511392284442787810dea1bec58986a11ee62c3c788807d109a212c4c289831082237441c8bb9008a1162427c739162a1cdc58b86370e66284c52989cb0f1a1fb41eb844f033e06bc0d481b100e2024454184df109e1b5c3888b129c832ea439c8b150e6e2c5c31b873312262c6c1c087cf12ea265c45c8977131622bc2268f43161e1f1c7204f2b92262c6c5d48afb0466284c52989cb07d63cc4226844f16260bdc184830f033e06bc0d481b1012201c45418f3d0f9a25dc4be897512fe262c4b08997124e24b44c4895f1172243c4378f5f109e1e1479586e11e7d213e58a85490a2a294450887330e821cdc3c08b17109e137c58785e9097614f2772cee500f93d7e5d48a1314a6272c1f5844d089e0bdc184830f0f161e345be87330e721cdc370818902c62c5458b809100e218dc79bc4df0dad3c9e15e829a97532c7c4898b1b15f62ea41bd839d07222a0c55c8db9064225f44ba8f5f12c2265c49e890f19822c3c07f8b110bca20443e18b1517f312a478d4bb981a22fe25d4c91316363c9c55c83810f9e25dc4be8975131625844cb88af12be22e46608b0f1e860bdc184830f1e6e0c8452989cb17721e145d48f7d9e0e2c725d4c6e11426294c4e586f50dca2c4c58b8f7d035202445d485ef10253df6318844f07ae0fbc1a4807103b63dee287866e9e870c845098a531396113422983d703620d24541804b03b603fc7a1826c99831f146604f2792262c6c5098a5313960fac1998f3116fa11342278b1303120c541848b19012206c42f7804b10221ed43e18f5b0d623c9a247c2b10691116626984d508b2123a7bcc2df05ba0dc24acc423084203fc1198a5114221ce439f8737162a01f458b86371ea621443508953162621fc37a81a1109d20fe3ff84210846256437e80d117f220fc4208983130a212c453807d05fa15043c540d181a20f941a54baf9426272c39987390e6e3dcc58a8b1704b61f1c31b8baf0d353dde70587b106e9208e411807c9ee7284c52989cb0e661ce439b8b15162e1f1c31b86910d2612ec25c8227044a024400d85ed0352052c085819c92b31fb43c1895907ca0f8c2a18ba2908f01744918846909f03fc1c3811b109e16042be84c71ee31eb43264f699a962572796c6e50fd9244e1cf8f2d12262c6418a8453073e18443f34cd18c2a1eaa286c7a30a1a1ea249bcf311571244e5288f71163e334458789cb14a60e7c7b48b1d1ee61efc58a87391e5a1f9c57d84a90b4e2a0c07f891312f6266c3fe85d914221ffc2108f1100fa212c4c188a5109a2614420898d12ba284c0258233139224dc5898f31157225647bacbf91e5f0f943f749598f0a1fb41f182fc9227244c49d8f1a926f1ce437a861b19ee3cbc49b8961132e263c4ac4f73873e3cb43f04f719e5a0e7c3de87e09edf063c2294f2d9396294c1cf8f69163a33445878afb0d5a1a9c3578b13162a2c642548f6f163e33dc49c89371316265c4c4895992b23cb27b7c7bd102217945884f6d864203fc1bf83751c3e1602720ca5313960fbc7208bac9ed70ccc3dd4cd1873e33427b4c3f10fee113422782c30a2605bc0384cdd8f8233727b3ce131ecb343c73e4baf89722eba7b1c1af08a13d8630d8b129037206c0034f5f8e66203c40987c50f86175c5878b1501fe1f4c4ba89971172243c1ba86770b013d7617e8ba380ba2e8c4534d159a2a0f3279ac2d1059e0dc2446c44d1e6a09da427c5db0ff601f41bb8373109e) (ReplayFast.packedGroup 6 0x2082316c9730c59207e4b9881e910f25cc443486392e6218a42ec97310b920f64b9883c91af2614479489f930a227a442c985110922764c1889c90af25ec42b48cb93163be2428c98b10a1231e4c588c68393265c0e442b591ae0ad205ac8d70169228e46b88ca90e3235c4384849924e2122440c927122d119e4b084668f6725c43d9485992de1eca42bc96b0f65214e4b687b28c5b24a4316446791b6119a428c8d908cd0ad645182b4839322040e440b590b202d2424c857016901f6429807c908b214403e405d90920172421c84300b920a6422805c800f20a40034825904a001a410c821000d207e40f800697e318fc5f844258e72109267bc61b1db932fe31c8e769937004c6be4bd380662f4a5e5c0351795223604f888c9933004c7584c958c363c0a625c73518cd301e3118cbe97db1f0c64a4beb8d5a32625f4c63b1b0d0416019810485ff026417f4be18c6e2fa2180c0990601068604b81a081b7008406d40dd8042037217ec09905f907c601181f083db008c0f641ef804607ba110c035044112be01b84ae896700dc25944b1806e12c2246c0250919151604d8544931318ec5f64047803e011a022c01f0089151e04d85468093007c02440d9804203624bcc3951a3925661c88f30927700fc686492f805a35fa05fc03b017d12f601f84bc898300fc26044c3807e130a25fc03f097d013601c804c8a9f028c2a740ed805203b2077c02901dd03c601480f08633028418c431781420c5a18ec0a1063906ce04f81b2809700e40254913807e2f82086c03b0219044601d8110821f00ec087422f807a08ba115c03d0455044e01d8112893300b424c40f3805203ca18dc0a10635083e015820e845b00f41164231807a08c224dc02d09351276016849c841b00ac106420980560822105c02b0415081e0158206917b00a47aa48b98a063b7a133c6ad0fc9096e133825b062a284c5298427085202444c4826708562c7c45e8b1b12260e4455c839d15060dec12d8a1314a6109c21480910a2a10542a588b89227096c18a82671426294c21384290122244c4c48b14922722f458d8f2104b722f458d825b04ce10ac58f841512260dec1ce839115062ae419089590f8e2c3c07f8dca92272c6445e8b1b04ce10ac58f8a53082a272c4898b1d07e2349c3fb8ab907023c1c3e8871712f22c5c4bd87371d9d244e45e8b1b1632096c3da826708562c7c5098a53084e10a404884151ca62c4c48987d112f225ec4cd8dcf0ffe1b8437287331a8a2c5a496c4151a8d22f612d82671426294c21389cb073e1efc45e83150d5e1f9c2d3804b04ea09dc0e58230917b096c3df8b1504ce10ac58f8b190e721f04587839f1426294c21384290122145420a8a51139228443ff899b12f624bc45e893b12d624b455c8321180e3a1c1bf8a830b4e2bec3f384a90d5a33dc589492d84b61efc58a839f1e62347458981db0c363d6c327425b84ce284c529842708520244496825b062a26265f586a50a961ea212dcb19125a099c2158b1f1426294c21384290122105464d837b073e0e74222839116362ae41908c4b16360dec3998737162e18dc4c4825b0d3614ac25d85370b52185a64dcb1919362ea47954f3d89761a6a795cb1b04ce10ac58f84151a8e099c2158b1f163a2c6c49684150e6e2c5c31b8f2b15720c841c089890d42397c5894f2b963a2c6c7988f239626394e37a8d989a4f0fc47988d270fee347421c851303fe01c2693c3331a4d326e64d892c92bf394c3ff492d92be2c54133842b163e284c52984270852024428a84150a963bfc58d8f2b1e420e741c88a83157222e66258321062a2c5452889c914221ccc3d487a70f9e2bec35586e112ee25e44ba8b13131625ec4cb861b125a266c45c864d10020dc41b9847b030a03dc5e54f219e56284c5298267084e10a4048854b062a10ac58f84151e423c8c6254f2b87020e1c55c8a8307d606c463e4f2394a6272c39987430f4e191c58b4f2187de06bc22a4eff873e3c82720c7090fed35861f8888d08a935165888bb989d61b5a5d7c7a30a5e1eaa5d4c5b91621257e58a8b1912be2c6c133842b163e10545d4837b18992ea658a8b1912be2c6c133842b163e1ce420a8ba91626186c7ad8ecf12f624bc4bc864f0f9e076c1c08f229753099c2158b1f082a244c4ac495f95f60e7c78f8b131eb6257a5d0c2c308a9257e30d826708562c7c39c84150ffe266c4ce897b12c224bc49d895f0c9a33dc262878293131ccc3498211171925a627586370ece1b5a4accb15189a2c624a4c37f178525164b0894888b311643e8493d88421ffa49bc7c71a89244e1bd8381126d22c64bd88b0921f1f1c3dd48ed840219a246ec98b128922be3df8c9a90df1f0c407484b850e0bd222ccf4512ed099e52989cb04ce2c6418a88af12262c6c22c839d15060e4455c8db912ee262c4c48dc715f6244c58d8ba908b20dec1ce8a8307222ae41338b19062a212c6dc897912f6266c3ff842312fe249c437897d12c224f44bb898b12d226245098a53139611440cf81af035223b40e288dc91db0c845098a511392284452988ed162e2fac58a86231dfe19ec33c846306de129c5e580c7022d23b63ac8757012123763d387a30a9a152c132807101220a1c165484b84ce2c6418a8a531396212c457cb1d07e21144446cd610fed)) (q (ReplayFast.packedGroup 6 0x2f34429508b8c36388a659c5d919654226292857a9a5b17646968d06a10f1bfc5c950859b2e39c223ecee508fa2dd2841c7bf0d35420630e8ac2a0ff2b1439c8ac0a0fb2b0c39b8ac49ae335c43fb507b890e134283cc61b180111f66e4847d103541de310861f1035416629385510bb6259c310861f20b141d62a98555103541ce354869f16be2d447ebc73904363f5c3ff507183a60a62642c8bb13320dcc40080f5190941be2a88b2ea0db242c701506b890e158a834c83d008d419e04a8099049d4196243855f20c71eb4600506185a60b74123505f935a024c6b98a5ca0bb117c46550599042207c43c8e85027a416282dc9e714de35cc5a2505985b20eea82bc5671ffe12246e450558aaa033c6d1447d8aa611f42af5053997a23227cdc3731ef23e6c08250518abe1864827c4770cdd41368198282a0972c9c66e8a8ca093121c32a5047890e2b92822c73915dd410e5788e1315e541064eb870f0e32277c39b89e2a07f2d0c39b8b40a07b2bc481dc73715e540e606a9037939e33744d9503595122c8c66ec3a119b940ce2a9862910ad40c631f828d0db140be2a8857ca05b154442b502b86460f6c06b834aa053004c007803ca04f010c1264ff187163fc227cc6c709f21b327f3c66d0cce072c7f35025815204f280ec62f0e0e4072811c6310e2619ba810c04309a9407e317901d8d3a19a280dcfb716c540660f48c0f1bc1405e0f48654a02b2d7c39c8b50982f0b6460b4d838b8617146c150138c4a40463138b76a01f1d2c3ff500d8ea61a42805c73716f540261c58fe386463f8a803c34d0abb1eb42ae8650a00b1ce45bd500383be07946f8486d9a9221b2800cc5506993ffe2a9855517353ff63ef87e31ff60e84544869f1fb22a2a7fdcfd915da1a7c5774ba3916222546f083db07b22e8a7fcc5970f821f7a7fbca611442209a7fac1e91c6f332c66b86511c6e0d327f9c0c50add3fc63e78d8b9b1625d27f7c74316f53fb610c821516ed3fae3e68b389fd319b43338fe7858e081a7f2c737166d3f8e1ec81e506913f861d08af89fbf2f344ce8b7a9fbb08ac7edc01903962fca7eccdcb08360df410d8fd79c563e1a7eac6231fa712a47564fd18d5219a27e7c41b177d3f3634f8b029f970e843f34fc986fa2efa7e3ca331f8b106c1b94fc389522bfa7e0c6230e86232c7dfc9990ff93ef629c84bc9f7718bc34f87bf0d213ee624a84749f6f0e2c7dac7d11f6725d46228dca9f6318bc3334faf883e10744134fad87161f3a7d5c9e714de17445ab4ba384962e8c127485f9042217a5d1c2cf17460bfa7d4c6a30fc13e9e1948f969f3f16947cf4fa590ba210a2e9c9ef14ee2d6c57c85d18ba617446c1cb7f1b053bc652d8ef09f47186c30e8b330eca2cd27d0c32311953e7e1d087e29f3b1ef44084f9b90c63a127cccdcb1f2f232c4cc4f958a0a143c23a4f93806e1474258800711c93e464cc8dca9f1f12242af4f8d95360e2c55a4f8b8f9e3e261c28381152d3e1e19483709f0b15bc234858e9f073c0c238858e9f030a5c78b4f7f9926378a7bec0eb07fe0d6a7bac0ff0b013dce1c3838514f13d7e0ca81549eb70e3c021824e9eab0bb417881d89e8b08a434d4f439b962d9279fc2970c8e1b62798c6470dad14ce04785331e571b7c4d382989e4314dc29984749e0700fc01d858e8ad7188c2b54efd811a14dc086858e9df3372c5664ecf9d9e3b7e5ad86eb16913b7639a86c49d9f2d6c72c8b489d63376c73bc6eb0c99396630e864c9937326c5aa86eb1685373e0158efc9b97106c4004d8796922ac472c8b529aff00ac014835c9afb18fc19a87ba9a8b18f43dd4d278c721a420e8c3350f7607441ac4d0d86b60d8419a8208809b02740264c9b8dca1bd45a04a378012002c19e4a3381fe2a1a517c1730add28ae18c82c3144f0adc36c449188d6124450549f7802a0cdc4fb4a239ce21fac37a8abe943f0f7437a89fb143733ec3f64a17805600a41b04a13807e00f434d4a0f919619fc2bbc57706e9282e36b89a70e61281e36c8a038cde268e0e689a293ff18c436c866903ae268a4fdc1e9181127de07289f586ba0d6c162820893d713b423a49a78dae0af436f49a38572081a4cbc1e717fd262e31c8c9a8037278c00d4985939e26124c1c9cb130525ee4e1897a92e727ac4b9497193ce25c24b7c9ef12dd25b64ef896c92d7271c4b54961937625824a9c9b312a524a64ed8928924f275c4934923936e248a48bc9bf122d23de4e988f693131efc4c44091935e0242479c9af11e5236e4d688da8073009c01c402f934a00ba46ac01d11a90136013804c8097009c0254047812a011a022c0950089012604a8048808f00c4023404580620112024c031009102464d380908027004c048401180220242007c00f0121006e515801a930b285c00d49839426006a4bdca0b003525ce519801a92e328bc00d496f946e006a4b6ca27003525ae507801a92c3280c00d495393f6006a494ca230035249e50f801a924727fc00d4917940e006a47bca1b003523ce4fb801a91b727d400d4087810e006a042c085003500fe01f801a807b00f400d40398072006a017c02f003523564d1801a8113022400d403b8076006a02ec8d500b9001e46a800680fb248c03e48259246209246cc92311ed21164a988449053254c414482192a6) (ReplayFast.packedGroup 6 0x2e8e3fe8e130e722d2a202cb5f13c229a453589e3160e345c5aa84051652323c66e8a8f0712010c6e5899b1fb23b645a6869f168607a430e8ba3090a1942202c9e314d6345c5aa8323225a10145a1861d1f31101689689e314d610145aa8fc1169a1efc34f87e10742372c7a48a8e87b70f6c86acaaf0b722a8a80dc8fb0a89345e2e7913e8dd32e3c6828e1287b70f6c2c8d12b15ed0f6e191914707b62d8c8718b0b20360e2c4bb897d12ea25fc2eb8cd71d3a35245c48c4519864354549910303622cb42ce86170a16106c1b98f870a9e03d410d852b16a21f1c2c843db8646345c1ed8b0906fa172458d86e9168a07a48ac8b570e6e18746008e231256250c6228bef22b70ebc3ff515994de279c6c18b38a0d314fc30b505983d20c8c7f1902b069a2e94067913120ee2ea65e2885287b70f6c1c587cf12fa328c82c914b12ee1724834838b0f9e25dc62c8ccb175143de0188035143a07a41254ba98b922ea42dc91551661434606a8d68a0d30c8c66b8c25199628345808afb03d244c41a6855d2266232a82cc05f07161f3c4ba8c451fe3402c7a14fb7813643da7d5c41d193f1d043ff47238e46327a1edcfab07b63edc39b8ff0a033121c5c743db87161f3c4be8ca3229625dc66b8323184a25d462288c7134a275c4e981e9203216fc1a683db1396106c06790590ffd3ede7d58dcd1f6e41a486891578b722cd28a5d06703d22972868cdcd07161f3c4bb8c59199643448a5915583d241928a5cd83166143466c18b10a0d316fc8a54fb787161f3c4bb8cd7064628345268aff160216fc0f48afb069a03548344fab8b720e2c3e78975188a37347a187370ffe190c82f85d912ee335c8048323184a25f474e8aff14321b9c7d790d10b922c427a1d14d166a277c6b94d179f6e1ba45a281e91a2e3edc1be8b090dd22d140f48a6d145a27947d58b1b1e86266c76c88b1226244cc6005153984222d28a8c1790341453e24184caa29b1014318870f005600b4337514b8ba22cd28a4c5c91395451e5af91458b722cda899c61f0c4244ca8a1c7c70b1145062dc8b30a27f21042018f06a27b16e44e9513b939e295c6b98b20a27300dc019857ea0d30e2c3e78975188a106c83491378e6e1ffa82fd05f14b141a62ec85db07161f3c4bb8cd712ea31144be8ca3118e316420d87ff0e8241a289ac839008d416e31188ca8dd3190c82d42b587b2079417d827b0dd20ad2899c3231fc640ac1a68b9d1b9144c624486f7202d101660d84051b09416e82d8b38a25f06a4228512d8aa22c642df8b36a25716e457551038716335c7f18b5f161627a45388a310bb6176459d841b0ffe1d045ba85b5163a15448158ba5090634e286ac38b1fc627a45388a310086329c70b8b2d225243543ff8c4d0e822d443e39103163a03546b4817d108a21fc0d051038086175c2ca85890b1a127c07a84d30236150c0be9102a253091429184d29c2f329c0218fe30bb6176486a87ff0e8221145ba887f21e206842a18e17023543563fd8faf0a861e0c27f9020a0d33a148348b75113e21d4804838b064615448158c1712ce380c1918347019e092c09e81c321a9449e7c687cea24b19e43d6857a9d3f1d0417c8e9ea2470f843f741bb883606ea890c3df223f1bf43f6511d88ee386288dc2b10fd944661ef87eca22f093412582a905fd445637987ec9d3f3a7c3ff41bb8ffe266c71281baa2271a7c334511188363132887c21b1f0d443631382150cf5442e23585030935442687a84caa20f18a440f50fd894243f2882c0a70209440e8788b74a1f306040e350938302424a84ad09b1001071e1918987118a0ecc16c83b5131a22c487c807d108a2dd44508879038e155483a813d03be4252880c4990cdd33ee67d8e709b430e246d050ff99f60d2a70dc74d094e386c68350fd8aae15ea87dccd7190943e60108023069d43de04c878aa1eb34944734f338b3e3cca879c5510af512c602190f288cb119425850f3a042134c23c84b2a1e30e246538fe3174943be29884f0a1db1c1c3334c93992639c2875c9a30db943a60bc8372a1cf1a7431787190cd1413e370904ea1cb2d5c30e8b44a1c73eb45b146e78a861b9c3c150e18c7e1eea86fc2790765437602184d0a18f010c8634b8b8836086c3e78b8b1f0d3f3e7e78b32982f0c8c1a583b50766033c0c08c16a1b7127c26950d9893e435e2698a4ca1ab0a0c1dd50d383be0d32653c32307b6329a868c38b0fa22f5481550cf87be1fb415383b2a19b05fc78a50cb883e10745ba50c988360ca41c18bc2a18f091429284d2932f1c044cb50c586f63f161948fc4971b086c5c650c39486003c009801112c127fe4ff87baa1831f4459c50bf962a1ce458c417f82fe02bc09e50bd895206ea85dc2d1049942e60c1817b023542de607834aa16b0dfc53c50b38022248a858c01112e132266018c8918493e967d280daa15f029c2ac857ca15b18c433750ab8e862d3a854c021003e015408c50a789aa2932852c8b519860462851cde11fc642860ef8b92a13f21e409e41c7864626344c388b110ae23141da83b3038e1b0c141805703ca04f4067834ea13b32e484dc99921333244738509387ba211443c8e71064626344c388b1118a424c1da50978d860a0a84ac0d7069d424e191902b06964246067813ca11f15540678560a11b)))) (q (q (q (ReplayFast.packedGroup 6 0x15fa7f1c0c7064e0d2a5cfc623173d3cae3dc8f2a9d430044009803a9d1f06c409a4e178ea61a4a70ac58f0a6e24ea4e9c5b914b6274a698c09b012a429a4e9c9d31e0d324e189845093ff0c4c3d342b586460ad41ee81c7147a27f4555841b13fe34c464987cd155a426c2d3859b10023eac3ff8cb914f22a842ed873701aa01f473888a1131a261c45888c5069e300c1d94d31953e168c2d08a79155a324c6dc4ce781aa36e45ea834a93ff27f451e83dd064642145569095213226647d587ff19721ccc39b873915522a9c3df89ff131a261c45888c507660ed40c0807d1142300c6988c08980706e4151828293ff1efc31b83dd0fda1b8437a8aa50d3e27fa4afc73f094a3a3a16cc5511d4215f20e3c2b5064638543e58d7505b2106c4af85a70b42166c0e389b10712300a0e3c32307ba339c70b838913f22a0c5428ff10bb6071a637cc6f130d385e19183dd19ce385c7f88e71131a261c45888c5188a36841da87ff13f243e24afc37d1fc6287c52e895f18462982739c1db1ce5257e39c895f1f6d3f8e1ee8323213a39c44c68987116238a44628c4518123f8c1d983b51f561ffc0ef81810e6e0a0c450807d00660dca7fdc0d502313fc62ec85230a3235e454280431b42454c2694e1786460f746738a8314222c3c57d8e71131a263c4c3886b116223ac74e8c451c2d0b666ba841b14d227845148fd906fa0f741918e71131a261c45888c5188a30241a58fe307660ed43ff8cb903be033c0c082d91d0a01f440f88a120993a7e464899b1d3d3f663738b1899cf025c51c8a5119ce2932601c021003e300c61290a513613f5e43889189f0b1bd43c64e15856a3e1470a41c79ce2261c0e38c6e99cf03546d08ce71ad13e161be841b1f0a3d245368a2d167239c44c38fd70b6a2c6a7ebc3dd0646231462283b51f5632e48494fc18dea1e0a7cccc930f9d3e165ae8f4999263eb274fc3b30d7e1ffa70ac2b51aeb106c84a486d9146264a373c5b5166d0ad615a90d488bf319442c44058f8216321edc551153d0ad61ed82b50b2210145af845f0dce2d1c0f4886d165a1f042eb832319ba1f8c549837b083635d487d834c9aeb1f0406280d5163a162468bc56f1913171c4a1c469093521b659d85d90bb6117c3738b4713d229c451885d70646106c1be886d115a2e2462283731f563d22436c1e913d229c45188323069a16d458e855101aa41645498b75036241a474f445f93d229c451885a70b42166c5498b1d165a2c2c22f85db0bb2266c7d58b75108a21fc43688f1916a31946de486d81aa0e2481590f10342150c2418d6910da4082373cc2316a2106c1be8fd6880b175c1919145080a169c2d0859b11e21b9c6ba8d7b150a2c3c4e781e90712035468b834d164e22cc5e28e928dcf23c420285a10b4e176c2ec8dcd06fa385437388b3116a2f146328e93151236f458946e786463094373899b1db2225474990f722962a24589845f16011b9e1918c250e6e3eac3ff86e703d23a4c6f0892b075e250c5f746e7943a29745448b1316022dd4878845f12ba1b9a62fc0d520d523c6202859b0b4e1f2c1918c5f0712106c644913b1b9a3fc4478899a98bf28ec4d98d73150d10161be8323080a1f2c7e08f8513363b644588c5f1d2645027c2ceb91f09317e75c8c5f03d23e641a68d17207245227e0ceb90646176c2ec841b19123e144cd8e2906e63e1c01985750202085c10988571c2a18743148a5d16ed3e165bd87371c293d265ba8575020241dc4b34e15a2ae329e89e8d1698bf275c68b8b40880b0df461185cf1d7210144cd8e2908363e1c10d89db1b09308e3df8c2291e338a432185db0bb2417c7a1841b06e63e1c01985750202085c1098e85220e215a202ceb91fe10ad61ed82b515ee2bcc4e08a49141210142d385a10b3629fc5738ae915ca0e2406a855108be266c40087fd11e21cfc57690cb090e3f1c82c445f8086154406a838906463b8443588b110ae158c08c834d194e3f8c241845f01f24282478c7fd1c261ccc39c8af115de18c43878fbb0dae213623785310979101657989c3075a3ae42028aed03d23be44cd837d1db222c47498de115e20f5c42644058c863fec7ec87df0f7e2bba15ac3db0646101415a88f1168e07a470a85a70b42166c5498b1d165a317c5854e1591e22d1c0f4832308360df46e58fd913362d444588e290f7e0d341b987e3018a03d41d08a9301aa03fc58e8b2d0ade3e142e3849a91e3372c4cd8d2911e2169c2d0859b15262c74596899f8aa2382a478c41b06fa3f648398e1516a10ad61918fc121c6372c4cd899d133e3b644588e291d3a3d242d385a10b3623c439b82b51d263edc4ea8b01143a2a2458986e70712329c4218b23206634a42a8902f10ae03e47fec62b103d23c65a08a8d11e22c5a7a4d0e306463d247cc8e93164640d43e0838908360dcc07a8cd316613e665a0904b03d20df41a680d50b922c5a7a4c3231f323a4c7a487bf08360df41b980ff1ff93a4e0f48e929f330c8c7cc87bf08360df41b987e301fe0e8454650e39b96266c87180611a2d438e4e389d703d226b44d2801d11623b648a4913118020df48994c5f871203542438c5e9f8f31742b14fc19b9616e44cd8fc11fb22cca7e0c69f191e44ec19187bf0d3e1f841bd87df0b4e38a47e34f999fb22d2a7a4cfd9167d) (ReplayFast.packedGroup 6 0x32e460b5197938600340058009175225c450b83d7080225cc8c9d1931aa1465618a8276a32732443f751918b6623da8c4c00d001600248bf4bc1901e20443b1876122fe02425d4cbc113762ea43db800d001600244bd91838b3633628bbcfff110607b28b2c691206f1a5c3af822a9f8f186c10d8f87117622fc6658ca31a922f34326824d09aa19ec37082f70a7e39fa6ebc61f0c422e6a18dc27304ee0b8c18d4bc197521edc5e087df001a0024005859f12a61f848b289cb0f72373c4eb837b01aa271c2438dd71f8e45dc4db4fc7938e0c7c667c1e91f8d2f064e18ba90ae200340058009199e275c356892323061aa400d869f12522f044b987b9005601a48b291010e1e277c39a8623138e272c81b91890906035418f89ad134a007410d867b127224fc62c8cd7198615841a5834d1ad2057c8015189975245944e58571206e0354006800b0012333c4eb86a900361a7c4948bc112e61ee4015806922021c3c4ef87350c461ab4491821b0cf6347c49c5183801a002c0048389206e25ea667cba90f6e460c1bd8ccea307271c5d49165139615c44e1903701aa121c004800b001a2f044b9831f1bae3f1c0f489b70d4e24a430d864d0dc20cf619e87f69f8f121c600834d0f5a3f1a8bdc90b0acd3bf61d187e297830034005800912d62ea48b289cb1dfa275c8bd8bc10ae20c7c006800b001225ec81b80d523053b8e77190169dfb46245e0869f13862ea43db800d19ba3bf42c68589017e023425f4efd8f6e00340048efd0bda12fc05f858ea31b1ce478c51898b362ea28c1c00d001600242438567121224345e288b7069a07a44db86af0d4e006c75f8928a2f745ec1bd87b70fc545ee5d4800d001600242cf837f12a5441e3d685629faf187c3108b929783323c5d4c7b7063e00340058009139e2ea467f89cb0aa22f044b0918312a603547eb89d7220e278c8bd87e1138e121c2b1890d12f622dc1cf9189069945ee06a800d00160024357892303d223c41a64fd7801600240068bc112c233fc4e5918312a603544e7855117521ee4016802b0cda1a7c35689c71252248c02184a901fe36dc7eb8118a20f002c004800d1782258467f89cb2306254c06a913d12e62ea418f86f5220e286e50d834aa20f0024005800d227a25cc37a8bc112c233fc4e5918312a603545d4831f220e25ec4ed88af124607a44e3834d090e22cc5e29016a14b42941a6510780120034005913d12e62f044b083dd122e25ec1eb86f5175226b44d28ec5220e27bc4db917b08560e7c2f885ef089a0c240485183a3064632845c6a92116275a8c6c5a7001200a40138135230f04c40d38112a2e7463415a4bc1a27a00a40138bc11366169c8b9839b1d1d33fe2d08ef29783461c004800b001a44f44b98ba9139e1edc3dc80690056285c3f183d70b42272c4e385512322240c4c38bc113ae33fc880519181fe0ccc4df87b7063e2e2469283731c16105420d85d7102227ba8c7c8591df722046db4ba98012002c006913d12e6273c3db831f00ce01941bd918f13760ccc50b840f19b2169c2d089531396271c1c18551136e3c7c4578efb13ae24a45d4801aa31f0dec014802706fe26cc2d381350362270a8c6c6ad0d4e275c76289289753186c5d48ebe9c1f154406a8e0f1c15462e2dc88f6a31307a44915187872a270a8c2c9111c15460e1d089c2932b121c0f48994a30316fc47b517f8bf623da8bec5f911ed45ee3db9179885620428bbc39f138545d60c985b2a117003400580090d461abc49489232116271a8b9c06700ca0ccc1cd840f142d45c62448481172545be37086f50cde275a8b6c967130d45ae3118eaca2d31d9c7955167832610d219ec00b001210041f8833ca2cb165c77951638bea23da6fbc1eb1bed4586389871100e1457e10d862506ea040440f515d81d20d6a8acc06d00d61cba8abc57f1d5619fa87ac4a9008636dc87a84d2a2a712ac2568b768813101c20480709a6b1fdc33481751a69452649c867e91df230c3d947db961a2be43e08b2f0f7e2d4c25487db08ee0c841bd83a1073e2a5455880ff0436010c1ba88ef09a145162a880d51216158a8a0c98d1db219327f0c5b516791f6e7f087daa27f24e433d513182d20f4a895c373176f2edc45d47db8fb62a5489587c1165e03fc19087bf16a60dec89888ad17120dd410d8ab122770e7c57c51338f6e0f3c1ea82bb082544c619087d90f6a0dec1a681db0cda2be45a4839f03d22ac2896c3cf05760f52895c0c501aa15bc58f51078642186c71a821b125630145c4867b06ea0dc40c18424a2071e0c87dcc3b0f9d43e616a81bf0501438e65b83d305d63c9a853c2030cd1427630e8ba91d25426e76c88b10c9e42563d78348a1272ea4326507384061c4c388835906ba05c4038506b8c420c9442b4b9183c62e42806c6372019417e1f187010fd93b26310832511953b1676486f51d8a417a834c03720d5417e39c90730ffa148c83480370ffe417c0c3861b0dea3edc3c18ee511f6367c29184fb0a8941ce37a8d2ea0d341a437a8ec4a0d72e9481c50698e72186c37a8783098a367a82fc7390dea0b6c1688ced1ca21e1282ccb8912ce0dcc1b8862501ee03ec5e54c5d869631742b04d1d87263472826c1910219412e31c863b12d940e62919035830e2dd27f8c37305b60dd2250c5570942)) (q (ReplayFast.packedGroup 6 0x35fc1ae835f12520e441c983eb1246254c4df87d1043603fc194897517120dd250bc42f142d0f9e41488d107cd1316006800b001201a421784c5130a285e3e285ff1021212625f8592898b01a4262800d001600244d78971070210bc39985f110221f0c49487d312ea349442489831de6168c4a98e83138d21261c087d312fa2f3446989751a4a2e244bf81a90ae20c840bb89ad134a0034005801d0012285c4a9810f01fe03540ce8ff10afe04dc4249152942f00a401389c7095215fc34080f5043646a409549af885e003400580090f7a0cf2403c047005200ac8dc44c580d210bc8c4873302ee20443d689ad001a002c00e80090f7a1f0c3e289711252273c6bf85590aae1f444be8bcd0cf219ec2568bca80d326bc047876305da1db43b884c5235e003403484f1232200340058009142e260c3018ef28c83259c4ba44c5935e1d8c176842d0ee20bc4006876d00d2023c27889df0016190440391b50e66275c0068009001624a400d91b1098a279a403c9d7001a0024005801b008e201c3dd4a17801a002c0048551142d2da610d838519521f3a403c00d001600243de880716d225c24d7c067001602443b0853b0a6a1dac14d9191135d46be006800b0012006c49489df236a46ba8dec40106bd35fe023837b070235fc4dd51bb979e3e1a8d7c623001a002c00491b713ce1ef45f591aea3730e541ae51b792ce2e0a8dac00d0016002419491b50856245a8c8c04700ce01940168069001200ac8c88153085620441e687b507e21cb433749af8122002429a853b00ca26bc4f387bd102246442158152898b1b8c3118027005646b442b88cb212626dc4ae8939073e19e413689c705ee13143c349af81221dac4ef800d001600243b0801b13ae1dbc4948067053608c429a853b0e6626bc5b491b6a36b011c006800b001246d28dbc047001a002c00491b1236b0ca41908917137646ce1f583cc96d3011c032800d0016002440887c5139e15444c188f70b7e16cc4b981531cbe0f341c083eb137526be048806900ce14d429d89af00ca10ac5b49191801a002c0049190a3631b8c31180270056215c4b391ad12ba25d44db87850f9e0bdc1bd826ca35f248c8d6c7350c4638ba8d5c2e70631339e1c68ce6808f44f402351a9873a26da401c73f0bb2200a8d3c4fb1c31458e0b08e0297531edc8b74a17a2c62612023c009001a002c4b98a17122e0ccc4b08ba912e20e0402351a388462dd24afc5d912bd467e18482f4a33b1edc2158bc18bca204250bca17008f011c4c68cbd1781011e02387ea942f011c1bd91a312ee32443f683d707ba285a8ccc3dd08b1465e6cb87eca2df16742c64047801a002c004804700361ee4016802b22dd285e50b89baa2ff10847bc87fea2fb26b4006800b003a002439987530ffe1ff4494842120d233d2843c2950db1373e006800b0012179447b4a379972208a023c04713850cf68bf8810808f00340058009008e0dec18f89ad134a00745e08977199631646488a371396373c4eb833d12e61fac3f782b30dfe1914843864b0ace05841a38dc913763ffc1c881e11245421e004800d00161eb47b7cc0112d5191662c88cb0c8a157a19ec047146e272c19e86e10e120dec5e089771922373c4eb89df0c3a332c6dd800d0012002c4b54dcf8f7200b4006800b001200ac33786e10e321fac4b94bc1801a002c0048ba90fa225c251bc00d001600240c7c5b511ed011e006800b00122ea44b887b9005a00ac8cb8961008e260c779818f13de25ec51b89730f9a25dc4ba8c91188a1fac3f78e710dc20f5c48b866f13ae1bac4b68bc1082a0f1475e87fe978318442274a378016003400480470f2346044c1418fa32e1edc0c79199233e0024006800b0f6e1d848be880c831f0024006800b0f6e2f02023d1970f6e270c02389ef031e28dc40788110ec61d843c88f6f012128de2158a36831f270c19e818f0f7200b4015866f13ae270c0058009001a465c4b08ba912e225cc1c0800d001600245d48971063e26b44d28027003a00ac3e9897712fa332c66b8bcd06920d2c0f481e303d6033c06b89b7062a4654352826d138e24a410884870c3619fc32684a3210d063e02389ef1386002c004800d232e25843db83d70fee25cc1ee891708563bd44078811089e1d840c78090808f00340058009175225c48cb89610702002c004800d1386468c4be8bcd12ee332c3dc80270056373c02386ab062a1a944eb826d138e24a410884870c3615ac33d864d12da1ccc37086d905d208c2023c00b001200348cb8961234625dc66b8c91063e1ee4016802b1246011c1eb834903d2275c33786e10e321fb44b9404780160024006919712c2270c8d1897712fa328c6e78923008e25fc6618455033e46744a980d51ad225aa8cec9c300160024006919712c2468c4bb897d1946373c49191a5008f335c62c8ccb063e1ee44d2802d003a00ac17b879b0cde275c0f4834d049e0354067855d119641dc41d9065008d373e0058009001a465c4b089c3234625dc66b831f0f7200a40138dcf13ae465449181e906920d341eb80d5136606c42278135025646742ce8112a34b06c422a5195804e00ac8ca51a3801a002c0048ba90f9a25c28d0c1e91bf906560cd819507a1467e0488ef5146d46760148027034e466e0cb812aa33310cc51b4c179002) (ReplayFast.packedGroup 6 0x121c6318ca89b6b12a46b4c48721b9277e02189de99ff17646834ccf9d8a006a654c1e9199e1ebc6004a378e861ffa4f7c47b0c3e19424f3c54b0f41278e41c804493bf128c26849db8aa215fa4ebc53b0dad273e0bd817d1001271e728878a93870cb42aa88ca9377145c2a349b7890e441c6dd49b38dc211624d6c8bb134b316470c40098012270a485c0cf016922d62cc856e905f210c44381ee898b148c33c44a5985a0882202c2f3087501a614a843107a901960f290a0805b1764252857a80571a9c3f24029946e200200ec0d50aa245141a588ad116a3494661882e801b03544858dbc80171f8c3ef86ad07490026006800b00120074013d18b12e500760058009001a00a44f3801d19fe260a00ec00b0012003401584c50052279c4bc896100d227bc190801d13ae009c4a9837f01aa271c03285d7005a1ab434f89231252010c10d880701ea03fc4c2859b0809201e08c8de906e900b62ad802d001a002c004802b1ade2fcc64789290c321ed431889cf17d6277c2a889230e8638ba3c8c21b227d01964e3802d001a002c004802b00ca2fac49187911ade323c49489cf043612a47b64791801a002c004806517d6248c021837f06421aa434f801b12521ce410d87fd133621ac44a88b11c5235a4126834b06e2067c17b8db080cb00b4006800b001200ac3da87c10f7e19b44e789290d5a12a4491821b1ed9011e2988592804f00a402389e6803b002c004800d0056131401489e712f2258403489ef0642009c49a88b7003a248c1be81e9069a03543c8401d801a002c004839f00ca006c76289db003a1e42013c02913ce009c3c8c9b3008f169c403402780160024006802b098a00a44f3897912c20c8403489ef06fe035402389db003a248c667896a803b1efc06a837f064226b44d28027001a002c00e800900560e7c3538273232a084400d86f514360f941f18791069a078c3f5898d1dc2415c2b04791801a002c00488ad17120dd407a80ff130a23dc2cd8cd2808f3b144f18047136e0e7c032c6af2329011e30d800d001600240f48f6e805313140238029005601944dd83eb06bd02b639b8bee80cf08ac34d4065898a01a44f7800d0016002405689230f22275c032806712e523363a48ee480cf0e04016802b0f9e25dc64888cd13b618bc03348cd87021f3c4be8bcd12ee3244016800d00160024015821b0ad632a2033c1c50cdd01961c0800d00160024491879100ca0fc43e7897712ea311471c88dd07e2275c0238c1b0fee277c82086c70ffe09e46da406593ae0fc4023806700ca00b4005800900561864337870f20821f3c4ba8c450ffe10541e683cf053616e404581548f230eb4006800b00123a244b983f10f2223ec4668009001600344b981e907020c843e7897712fa25d46658cd71d3a328c622834d069205841f4805b05560acc12790171bee25b4006800b0012390400d878d048a13242a247918012002c006897303d20e0419089a5003a1f3c4bb8cd7069a422c8d086210c3e2e6c0678790a1170024005800d1c7225ca779c42306e606144004e8f8dfe1faa744c1e907021f3c4bb8c910642335c3f5834d19963a242ae86449d13003400580091c3b063c4c14dcf87c6447a6bfc42301f60dca68fc7d1135f38742bf40ad935e13141d6806913de003400580091a3e0c54056896a9a3f0e04016800d00160024015801b1cbe275c3e78977192239f4654c7eb12da1b8485640ad805a009c006800b001200ac05689d70d5632a46b782710dc21c1c49482110fd6277c72b856a815b0e0419089ad001a002c00e80090f9e25dc4be89751996324466b8d49179a31145c487ef0fd6417c1f286e10dfe1bac6e48ba512da45f43d387a30a7e1a94494861b119602b41a681e30c96132c4d689a5003a129c2518b9b01620dcc7f891a2815b186c44e8b890642269400e80ad068e194423d8b9b043a07241b882d7050932a6016802b142f1aac33849cb87d220a446849af801a002c00489ae937f25dc2438d1e898b0024005800d098a26be89e8972900f0e844d744c5937e01a426289bb1396201c4f349cb80d213144dd89ef1afe106c19489ad134a1f444bb8975197a32444638c4517121ffc6e58cb906e60dc47bc818500fa2284194841b219e011c014800d00160024015835d06be0e441eb89230fda0ecc1098e9f05051316006800b001213144e58f9912e1272e26283dd13de106c194800d0016002450b859b0b42169c4e789cb12a603fc06a912a942f13144f7841b065200340058009142e0e7c49181c7001a002c004839f0742254c26283291952003400580091246131419f8329005a323c3ef89cf0f6a03fc7f4837313ae22ec66b89fa99530f740168029001a002c0048ca8942f0f740168029001a002c00487e7142e32a6845856f1305285e19f89ef001a002c0049173003526be01480271d1d1316014802706f60dfc1c089b313ce116e2d38e8e867b116c26c40699b9e01a2048c8c306e901a6034800b0012003419e896101220e041bf89e7087e26ca048c81300160024006833d12c210b421780910a2a105419089ad134a007440687bd0f861f144b889291d12273a21fc3a117f90cf6023802900560d741af843f102501a603484c5137600340058009135e25c42178a17139e0cf40238029001a002c004802b0f86))) (q (q (ReplayFast.packedGroup 6 0xdd252bc0fb0235294e31081b70c9d23ce30e88f2949f1d3c3ff82db0145292e1eb9192947f076c6ff49f392ee186c665864c935731fc1ba494986422522248cf710abd0d8e72687fe8257122469c40a38c3619ea050c6f91b91027e23784be813b168c7274061892a124202fc05f1cc2294a02fc0611d72169c53787cd12ee316402f40939002018e0c1857c80bf018c53b80611d72169c537859d14ae292c6e68a73013a17642ed805f14d61f3405180a1013e25dc4ba8c91188a1fac3f786e107ae1e9c22887331d5d017e0318a7700c2169c537859d14ae017c6e68a7313e6024c4d587cd12ee25d46488c450fd61fbc15991631b92488c772409d9d72018c53b80610b4e29bc5258dcd14e61f34050809f12ee25d46488c450fde36c4400405f9b9a29cc04e87eb131a3b8402f85510106293a04ec06109fe3ae42d3859d14de01fc52b40838906157a03fc5511a71018e0308dcd14e6027c04e8eb900be169c2a88a6f149e0d8c5358d9b1a721f345338477090e25dc4ba8a5f18b232446928561018a01fc53184a90afe03d40958063038a0206333866f04ca1ada03fc08100fe020c3e1876524050d8e02f80611d72169c5378a4f0aa20d8c51f8a630d3a297c731c4871a7128fe1b18a4f00be15446e68a730146028473187a70dc2365451f8a5f0c461c1c5334a3f8142028c3d386e1095215446ca8a5f0e0e1aac3308a67147e3b44914c9391be53b4662c8c9120b615843f8831f018a0d041eb8ed09cc7018475c8a4f00be12a42d38a6f0aa2027c04e87331cc619e449c893f179a3164440897d0afe1f4c2b080f506f60314095436380be018475c85a714de293c2a880a301421ea4399875b0eaa398c5318a67095219e449c893f179a416c440897d0afe0d8c3e952278d3e1f82030c05f00c2156c75c85710b5148962a2878ca4471d0449e5221905624942ef521f81fa176c2be50898dfa1fb471dc2ab0f0937662939088996734946228cb29a8707f41af4bd7933626647708c911a86157a52dc0ef06bd291e28c85270f05290e024811c91e71b8c6ff483786ba02dc780447188e212fa245c7cd17ae1942031c06314e638ec02f862f00c629cc318848b11e629ac0308a6f106e298a479c0a301421c643d5448b80c229bc3178a630c32028c05086570f9a25f45e6848b14d6293c02f84a91cfe19e2245c06114de18bc53187cd12fa2f343188a6700be312c527406380c229bc6cb8dd90c6a18cc479848b14b6018c041863109e216cc05c8e7b148e299c3dc80a3014239f43f787eb1ce229ac1eb86e114860d7c32d87aa9bb30184537805f1cc2294c2a88dd914bd48760a883d2a4371bac327521999223cba90bc23104d948562f08ef09b3f1bd46cf4da98dca36a27e9c5511fa51fce72b87f2a427324473e5211890e367a907cccb1221480e901880ca41b2f5c6dd520b86524232904c8cb240f22ec5e152059ea208aa901c5e51de1434e19290d2a403311465851ff88ee199a6a1c4771a861faa34cc7b50d3147f60998135016e044a8fdc6510f5e0d328fcc71109261b5c29c8474a3ef0c543d151c38d42470a8fac6e30d8915de3d88576a3e72b8c8f8ced315b547be0b9892f23db005c07751eb852e1b728f1c35d06b205c48f151e986660d648f3c3f307ea01c28f2c3350c6a0d741ac86690cda05c428891e3859201c25d5c63f0d9e0b1c5d58f16a3c310c414a876d102a1ed436c51df852a0f3417986d8993f0b4464f51dd8d4e315a8edc7eb0fde1bec1f08dc8a3b31edc1e783d502ea0aec0385125980a349489251d785e610f40468778a3ab18d433751d38a2605d403851d182c605528e7c5cf1e0e1c7c8e6c3f90fed472e35291c9844e1a4a6fcc6ff1bf1471e2178810a3071f048c151c5866e18dc3db833514260ccc795850708d611bc348869b0456316c8e1c6a50e61470601280230ca946fe4e1832b103d253e02e894f0e0546e63e78bd7171d34fe20d8b7b06e21ccc69f4a3b94760044009800f12a546d6204837106e6086c07f8a8a88132c948878ad2801300242044ea180123a82391c0090e45458600491609083002442045d180121742839c00920e534d60048d349ae300246b84d838012360a6b5c0091ad540a600490289e7f002479f4f8180123e02043c009010d3cc60048f30810b0024042403b801200ea044c009011100f6004803c9e070024781403f801200fa509c00914253e0e0048f82911b00244464d6180123582784c0091e111ca600487289e0f00247834f1780123c5a323c0090c8d3c060048f009b0300246c0471f80121c7a6c9c0091b2535ce0048d729b0b00246c24c69801231a26b6c0091ad92ec60048bb097bb00245ee4bf580122fd2038c00900e12eb60048bac96ff00245bf51b18c36259a8d7c17502d20f428d4cb8518954686288849aa32b140c277519182ce054a8c4c2b9053145f631b890ea2e705a40aa513f87020c8463d4ded872237b281ac519206944f631b87c30d35447e1ad835f07320822883c7c70d3542860df8220972312242408b90a11718dc3a98694a0af15fc291857ca0830864830867a82fb03f42be817d022d3dbe0f381e117253db60f1832506993a2607f81169ca31544720c0d518c538e635787e699f733ec6044e2f8c6e1da48434de9808640844dd84d098c7) (ReplayFast.packedGroup 6 0x4ca615f8318a64f14ac25e5325809a04ca991c20523c619ba990c337066a25ba98fc5511db54c76289931d08a205bc03882bd07a20f340c4833b0b72055298ec513058601c40b491af079e0b8419c83190e120a6a98dc39f089a113c98cc30f02de01c2466c74b1199453e8d3914e9fab1d0c7ea49af8aa226bc3e6531781ce0d6a98ac3ff07fa01c2743ce2910ae18947434c538d66314a989c38714fd4c467498c5513f539d61ca8e74876f0eec1db832f06620f841ef8b92a61f10043db83590fee0b1c289872aa61b1d0c753856aa61707d41ac4fbd8d263ef434b53099336266446e885707621b1a149c29300214c1e3118b6ea60b1dc4407530387de0fb403843fb87f60fe40384e798c3a378c3758e78a60312a476d52ff8ffe32e44aa51d38eae1d64007405f80be474a8ecc05f23b1478e02f91e2a3d3017c8f451cf80be473a8f2c05f23c9329e02f8ca68013017c004472380be1c8a7a1c05f1e85458602f91609083017c42045d180be17428a6c05f229941ce02f90729a6b017c69a4d7180be35c26b5c05f1ad53cfe02f8f3e9f03017c7c04f3180be3cc2008c05f0021003e02f800e8027017c0094d6180be3582784c05f1e111ca602f87289e2f017c78b464780be191a6c0c05f1b011c7e02f871e9b27017c6c94d7380be35ca6c2c05f1b0931a602f8c689adb017c6b64bb180be2ec25eec05f17b92fd602f8bf48097017c025491380be244a038c05f00e12eb602f8bac96ff017c5bf52fd85660f9a8b9c3d3079a064c8b952fb8aa615545e552f980be3e0c0078013002200fc34a52f780be17042de8070a437187490d52f5858a0832979c6330c6a25c2978c05f00121fdc163835ea163017c00990b09dd3017c2fc85fb1dd14bbe02f8203214e19b428891e2a5db30145c48df30f5e0dd2975c6170a16153a974ce3f179e0dca8f3c05f23cd4b9e0ba840ea5cb0b241638360a5c7039c1c98d0ca5c3017c5bf86d8a167017c00990b2a5bf14d496ec5b318724b6e0b4927ca08302dc0864cdb86fa086c30d81e90ca224ac49a8c05171220d445b80a30cfe0dc41ba9041048e0d241a6852503060aac0b08ee519b54b66178822aa21344242bf52d780be171c2e58070a5ab1b7436b82ed05314b4e02f8011001e004c48b52d185d60a626c1c05f1b0500ae3df802aa59f1ef43f14e39873e38e2966c4a918963aac2c052cb8a6211bc27752c9803213a414d413980be13942dd8070819b1efc3538692816b2e9440d80cd027202d2963c33b0672258240ac771102949f60c8927ca58b05ac0d952c38dca2b0a960c69d0d254afe24384caa57b05241e952bb851e1b6295cc74315854ade10d821d03d94ad60c083baa56706c430b52b18ec22032957c42f085a430a956c31308a94aae2a8864186521902783c05f0f460c4c783410b82160212954c19701854a9e370853f0f414a964cc8b7a9d1b106c1948e8ca547106c1948378a54306a4861529f9d8a2b1294ec7a3056e0c5a94dc05f0c1a06bc32387a6a533089413952978b36162267bc48719ed4a564658999100939267248904a5270b141e652918bb620040c185829757017c27684e5029205440388bab010d39de30e8e76a51f13ac27684bca51b121c945c4a919ed36562a88d94a5130ca48b6528786522aca942c50509e145b68b687eaa5072b5c0f48a98a50316cc0b48152a4ff2b7437a8ad6a4fb02f40a9521180be2044908880ca4f72b1455c8ac11d7e2ada750c05f001e3a8293cc61b0c9949de2a981e3172949d68468e3ea4e717f4938c76b101949be3b6880ea4db0e84227526b85e61dda934c3210aa203541bf8bc3117631642b04bb7976e2f0a933c05f0022004c0078972a423065c489502985e23e0e02f90289d631bac37a8b270eaa2ca269fc3291a7d071e11981c6856b1fe415a44dd8c7a1372707c3211c1d37de35d8eb08eeb1bbc6fb46998f6a3e0a34ac6990d291dce3b9808f0ee946fe3d791bea3f3186c90841c78ff2071a7b7c0231edd2e460118b90a2a700dc8a942b5867e0ad2801c02320053fb601a8fec89bb13748fc4e0f86fe383a030c46d00c13fde4ec8ff6a3eb18748fa4f9388c23e4a299c53b0a65374e3118dd2a3971d7c8e55035813640d281cc03720713d1631d8f44a3d718fc8f54e758f7a39d289ec76522791f6e3de87da9f7318cc7dc507185d241c204fc531013d46260e69188a09b02f4826504b8c6e412a932c05f0022003c0098928a4c7017c008800f002625ea930c05f001e004c0088a1299cb017c6725029802240a292fc8711219497623b8670a14718a4851525b86520dd292cc32920b5495e20d8f86a4ab00540fe8f00a4a703142b3525186721eea927c0c7069949360ed913ea497072c34b524993460f32923c3550f75491600a80ec994b010c6528daca4871eb42b0524187ba286a91fc0d506fe0d2a91ec37f1b5948ee0749239872e0d7291bc98d197a36e291ac3dd0fd948ce101923187220d62917c7c30f7548b60ea822a94d729ac115522b839608aa531ca630979480e04889408fcb1a7c3df87e49ee3154476a4ed186fa07a480b8c551bc13ae60ea82309cc307341044dcd890e36c60ed8c7f8ace29de062836094e70a5c36c4a6f87ae465a248cc5919961242535c1d50f75299e37a87ea94c700641154a5f8642)) (q (ReplayFast.packedGroup 6 0x16d44975451811a5142a3acad301fe29f29e6d3cd158951ce5ac8b0b165a2d446258b5ea8e34c549be52e981fe4ba2a37cad1278234e2a36ccbd28d7449c57a5469888a185aa33cad1163e0ad455c4c6d98da3862a32c53b0025518e74c8d7d010951861ee8ab4a8bf030c042545d9f1a2bd2887ce29197a1f3c56f8aad221e2d3aa2dc5b528a5516698a835aa6870bcc9a14e018dd63802a2bc01708d6513a45cc08d032622e42d95455968a2d8c6cf8b5ca8a7143c24e5451811e10f2a27d4470b6551361948dfaa8972c74596807f16c551262a893d0a88f05a40c98152a88b1ce46a35443a3ce0d7aa20c6f515d94fae5a28b6516c64fac5a7543f870e2a22a1dc96f0bae50eaa1ece27146d50ee4008d4d12e150e65b2940b0f9d50de5718b6715622b2ca0f838b233143765828aa916962c9c86e8a8ca86b28dc56c832307ba3a7c91a5423a78e1544a11543396b22d447698aae93230df44c853f195762b145598ac315722a5c9f88ac0a6ab0c8c9aa535395c64d4c5b34fd58aa23f527d9cfb30f9947ce56c91f3153150c63bc9260a0fb41f4565542f95be2d9415a8ac6a85b25dc4ba8c91188a1ffc571935396b62d849a98acaa857140c2358498881310245505429a62a0d7aa13cae116ce0ad4564542595a60ad455d54238dca2c9a756cb5b161a2d845978b530952154431187351d59437625490dca1532d945ab8b0916562d3c51b84a91c4e374a4d8d0a91361508656d86e515b9507e5ad86e516c1507658b8b0f15f62c5454193e31631506e5788ae915ca2bbc6258af2a8332c6c56f8b5716562d3c56383230aa23e5e3118f97146d505e6229414984f309c4de541595e2504e51b8aeea823023c21a540f8b2e3c0aa06c8b908d60222941d28315654ae695c8ac0a8170e04565540995ba4904562540788d212f2a02cb590e862d42a01c39706b5500610582caa7ff178c00940678d4e1efc03353fd801e006a9fdc21b173d4fe65b58af4a7ef2d6c5b093e9165e2d4c586892b180a312a9fac4a9263d4f3e05c93cea7e7228c3d953f186524fbe2a891aca7db326c3f653eb9d8a2d729f4cecf16cd1426284849ca7cf07e416553e596162d645a88b2d16be2a4c9f1c0ff25994f865858b5916a22cb48d48b5ea7bb326c9ee8b4685230a440ec53df886210cc00853dd96b21b8c5af53dba6261f3a9ecce271da54f5e56f8ad119ce29f29eac2f305d61b629e9cab116ca2b2c1c58ab116a62e345b253d18652424a9e7c16502a5205e5978b53102e2c325c7cb47171e2d7a68cc3231a312e3e5c78b589da30f7476853cd95822aec5618c4b156d4f2e098813302d603c29e4c6230cf54f1e58c855116514f1658b862316294f0e58c8ac5181a2a3a9e0cad30aa22b429dfcb6716b24c345a853bd8f9a2d5a9ddced91c4a4ee49dacddb27694ee65a08b23167e2c049dbc4a91ba54ed63288df7158607a455453b387264572682cb57168a2d3c5b18a371a0a37da855d0ab16ad4ec65a08743167d4ebe3e68b4ea75b023c046835f01de347421d4cdb968e28c45388b51155e2b241908cdaa75718ec5f3516b96522d845a68b5527521d0c8b553a9969a12a45834ddb9bb62d043118b3e845f08bc0ec53a7861e1ada479cb5911e62d1a9d2c7c90f754e8e1ac835f072e03ba9d0c61d09154e7e5898b1f162e1ba458c539d86420dc29ccc32117194e5e19091ac99d31f0c67450598f8e163a809d05912ce1084809539582e605d400780130f6e4e649ca89170fa20ca44bb897519222e24738897b12c20d6c1c983911476248c9cb841b26821f0c3e29265130a086c33e5397801e004c5c68bc3272d4e66009800f02e605d49ca87d102d201b48ec939926824e6e2159262a73301ac3db817502d20f4c14d806d23b210544ba8c4512ee324400987b50fd61ffc37087330dae16ec277539792521f1c99a53958f6e0dec1c0835b12c12eee3da84e51775333e66789269e6301c42728f30a7270ccc36c870b0c8e4af68f392bca7230bbc21d538f832202f4089538d8dc64e2e30e9092a71312a42a884cb184221629c3c06d00de10429c2c13504ce01329c1d36f01454e0619d83d4a6ff105c20c8b74a6fb080c1c883609b0b173c6c2537b84321d1c33d534180224d0293ac62324e94de618a86a504e949de600908f0ace49dc2af5377880e1c843fb53758eae1d6475053738f4e1e8417082b70d560c5a9b8ce1916414c5e0389315262d4a660fa9298a6df30fc3e9536d8d564bba9b5c7bb066a0cdc01f53698f720d729a3c62f044a4d1a9b3c62f0d221a6c350822aa6cb07dc5f9536388ee316a9b0c337066a4d2a9afc1ff06c14d760848ea0916b03a445a535b8d361a5431786b8a6b318bc3508692a6af17fc2fe8f82a6ab0f7491a886d07694d4e1ee8f2ca6a3012c13640ed8ade28bc076534f8bde20329a6c4ed0dad4d2e25c803ea69340a434b53478d421a5a9a2c4b90d354d0e17287a6a683003c009896e9edf03247b7533f8ed21d9c750533d8f521e841618316a677221c42153398eb6204a99bc4b90976003c01f53358026003c0088984a6674be493086850b25012641c8048a663144c03852c5a58a185c2ca932f82e603ba4ddc4d113761352996c63b0c7200ea995cf0101de01ac1044cc5871e010c3ea8cc5023132061c780431901) (ReplayFast.packedGroup 6 0x53b2a97cadf16ae2ab45a787431fbf3f7c769552d95b652bc55454eda9da1f4a40bcae316b62d4c558906f0652086c311881710a554ae3cf8452aa532c2458d8fd51655549ea918af0aa4b2b8c5b28b5b16a62ac48378acb06460e2c98355238e862bbaa90c537097d547e3e68c33204154763728784aa370d74224835eaa332dec5665517a62a48c2a8ac37b06c154266e5950915b5544e062835eaa230f1466a550f95ba0ad4562550d95b60ad4561550b817a00ea961d2c31589258e6108962902f2f3440b506fa0de2c7aa6cd4d90ff954267098adcaa0f1834228416382c60302a82c2892a070c1416554af86520e14a5749d789d6275a822d04515e554060b380c0a9ff19643dd54fd8c4646da1d3c04b074e09b2a7dcb251c162a2aa7cc78b055a1e0aa7bc3b9076a0b5c14154f5a8c22b32a79c755102553c661289b8a9df1b948cc54ed92fa53ae5e68df2a9d312a46f954e781aa355a9ebd3d715654cee99d81eca9cb0ca44654f45a4c23d1450954e38202454aa70cb2f163e267c54a54df816e00eaa6ec6d705da1b72a6dcb7b15ad5366a6b87391b962b72a6bcdcb15b153565b587ce999f003c93392650022333c9a054d38512021c11181d8a9a32cb458e8ac9181a2a4aa67c14d0109533637a923487930f244c654c988362b6aa62c1ff06b152fe7628af2a967154484954af88362e32149c63f05261b62a4cc63f051a1b72a32cf8d19a94fa69e7835ea50f0c8494353cb8ebe26428c3c41b15c139de20d8e7693ef04d44fb9186a77b2d245ad8b6727d2207448253ad95c22d447f78b589cef2b5c73b8adaa74f07a45644991861a1e9a299c00f02a50f2676c8cbd1bee4ef21dfcaed120a2bc2134c4150a1e14cc1349477002e11ac234846d28ca22e4a2d86630d521a7c35689910ee6524c1df801308760fb44bc85e30b6614f41e483c70a7e0b2c3dd82f70f824e9c1de50f5969a2c1c5558b29278e43d454753a7878a1ffc71393a6878b0f1439c873716954e9e3ff899d1d3a1e2c5a68b071652319c5aa43c5969a1d0c5aa43bd877a2b2a1dfc04d082a0b949e183c507ae0efc8f383f90f7616cc3eb87c10fb2175c303811302664f943f7898d130e389462293cd10020ef2917c5e30a792646a6587bd29910ef65a98b0d16c22cbc5ad8ab10c4612a439a832113210c7619994b284d316e4a3b945b092a198c2999465117211b4234846b0a1e11dca4c85bb00e209a418e8da9245e1f243dd83c7077a16cc9e193fea45f005c08985bb00e21054350804d274e4f0c009843b0bc652bc2d9853f0c1e0f241e382cb275a110c9e5922ea95f178c2d9853d078e53329e1c2eb05ca0b2a9d3c415077e479c2d98f891f16175c62394c09b532c6c5ab8b5d165636a45b1522f9f123e2ca60897712fa25d462c8d49188a1ffca62873727862ca218ec5e10b660f241df83c705961eec17287c7274e10ea134c5bb002e10c421594cb002616cc1e483bf078e0b2c3dd922f063a09a440487c5274614f408980f10c1e184c09694b1295e4f6aa4cd45b0cc614cca3b9465117211a4235850f0b7601c4a4c85b307920efc165879f297d5196236846b0dba4f545b683c90b66066ca3254cd8d0e1eeaa2acb4516ae1874a2a54cb886217e400954c98b660f1c3dd54c787022afaa62caa9160a408454654c3851e1b72a60cb1f18da2cbaa5fc2cb26861e54a5ec53d0025505ea0b892aa97710c421980130bf21d8429e54b996b62d845b28d9b16cd22e60cd88b8a96f1f1c3dd833b06723c0aa5acb4b27322aa29e9cacb06424f4aa59c3390415517e3dc863f28bd4dd6750937509d61b6aa58cb5716122d3c5ae8b2b16c639f472b8c4aa95f25dc4be8c91179a52b6a1a9472a95717d4a5589131d2d52ae2fa8e9aa8870ccca2154a9a7aa0a3c36c86dd09d61deaa53c1971d414e569ca9266a94b0ea422a54a3976252861fc8d70a93f01fc4c1543595e239f457943c5878a0ef41654533a8b61964a1a93d528ee0064a2785330336004aa4ed425165d526e2d586d70a761deaa4bc569125d525656f8e71158d523e1ac8361066e03baa3fd4630869515e1c28b8ca89f005c276944ea86b516c331850f082a11dca2b819b28ee1254a47947f0d521a7c35685e10bc616ec2dc801300e20bac17282cb286a4c5421b549195622b2c6d08a94a8ff523ca2d9477092a515c2878477292252542dc819b082a525c35b947f086e10f41c8931505ca181c22a54998bc618149a18012a92f066c21e82f305ca18143d354958bc2515aa48d48f28b651dc24a846928ae198c32c850f08ee1a743509491292a16e4a1b5495833610dc21e931505d60b9416594938b7601c2a48c19b0f8e17cc672801305e61a6aa47c5e528ad522ea4594210fd5523658e85511659515ea2b9476a86b509ca33948d284a38644818ee1188a30144c693cd291650d456d548d96b62cbc5b08da98aa236a2a3ecb1728fa2c7aa3fd0a91b2e51bca3f948b9ce252265628e7d1585521e672869aa86f50bca1b946f284a0ad403f8ab8a90b2c6c56f8b5716562d3c56385511c32188c191845ea90752043f78ae1163a2d8c5648a930646339aa40c98d130e32f462287cd0ffe2d92a3fcb1d00fe2cb2a3eca37162951ee3e7897712ea32446228dc716b22d4451b8b66a8f305cc0ba835ea8ef))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52f4399879515ee51ac3f783d705961b34577546ba8da2632366c8f50542115c13c82870d9a145400948f5979a25f4a3546cd8d9a2d945568ed316ad1b367c5897712fa316464888dd1a921fbc5788623279213e433c86cd09b223d420688e32b9e12bc47d8d311376159c00f81611b91573e10d8a9ea97b16cc0a794bd245e212c00955438b6a1964a15850f0dd212642d9816900e2530c355866304d211dca2595cf2a861ccc57495d5169e01fc58a55d5abaa24e45e68c5912fa449c70c8b1aabab574c6338b0900fe2beaae9cb5700fe2c5aae8d3c90d0212a458255438a1e1ba42d9816900e2053c2348269297a48bc009828705ea0b2c10883d70fde26347128cbd224e2d3caa18b64a45f152c91754bd8f3e0c1ca5e55cf8a1e01c435595cd86264c0c228844d03620ea2ae5d44306660ae4acf55c98eaa2db2ae3c7611025571601f803b0b1556a62d995c5225a0ceca06551186264c0c16554ad8d3e1272a32c6a90939516e15d86dc8dd317843745419a6060f42374d41904d2551437454198b725062a2acaed0fd61bd45795419a8b61ba4356869f0cb250642d585d70a1e09a42da85bb0bc6179c303849900e2557c00980191d5a1dccac4899b1332389464894ad060a114411682bb05e95066374850f0d5216d424e53ff85da0ba488353bd824a112a9cfd5930f9d2f6e1fc8bda8dd316e42da95c70bae11dc2f285e128324ffc9cf9455277a01fc5938b290dd22c8a9ffc4770bc217942da94190a1e16ec038860728ee56f4ae385d704d236a49ff94650d4250dca9d8305262a1142a32cead0d6e0f1466a830306f6114ca9d53ff88ee5064ae385e10b6a51dc6d485e50a1e16ec03895bd0bce16b42eb8269050e0f44ad883f327fe2daca888eaca833143c2dd80710c0e1814a3b95bd0b6a571c1348477060e1e9c399941928c954963e48ea8a8cb17942f085e70bae512c9de87fd133232441df87ef07ae56a2a0cd4772b7a181428785bb00e20c1c3d3875f05da571c2f285e10c0e16d42eb826908ee198c35582cb28ca5064a259525130e371aa32c50f0b7601c4a3b95bd060e18143d382ed0cc60b2c355875f0e66571c2f285e10bae56c41f9946529d9561e5638b6315be0f74ac355c7a8ee11b42d594dd2b795306a608b64ab8b0ce414583d4ab8703bc4fa55c1872a0d62adfc53b0ef156f62f185e7002556ee58c8b291c1e2a3aadcd3dd13363b6457695b5ab6a396456155b795de2bb4a5f8af6ab6b396480b8aa8ab670f34170844c9ca32c145548b2715862c5c7288a8cab63198c2499503a606540c03855af87860c7416551918f6e0f320a1d31523220d7c1ac8143072603ba42acaf5078a1f344be89751a922f346228d312b121ffc5788aef030e15ac2ee803505b621529f4ccd7069146468c893e8ab5b1bac56d552996ae54a45a75525988a3494a938b0d165e2d4c8378daaa833178c2f38013061a17842eb95a908a64c541bd95252b5a2b7c20d9418ab5b54943e68cd512ea311469288012b2e1d0cad5c41b15b14c163e193048cfb19f454155a98bc611441868012ab4f0c3422855a5957207a454f5597ab2e2c12ad1c0ff14bd56861eb82caab3f479c1e6559d87221132accc31d07994ffe13486630d42124c03893ff0666479cacc83cca7ff4ffc5b28b672816507c2f1845900260f5ca818af8a7ff56749ff8af4ab3b175c7c58975188a410c9ffd3ff2b370fb4a81c2872a05566614393fe9c874ec47215597962e2d2c59395958aa236aa12ac28704aa0b2aac9c385153514b6296853b0f4d5196a3287fd16ae2c245a78b2b1336188c71289a0ab233694552558f8f7a3bd279ccb271c1e2a32798cf3b15513b063dc85b11d813846ab18f311c224d026a0c3391e710f0619d83c112e225bc7c48d410db155c619c9570ab1b0c5c3d35527aa4e1ff2ac5caa70e862aa2ac4c3c50ff926463b18990ab0f2d5c5b18819168955761908ce6a07755745b587cf12fa2f3481d83c52b0d40ee5a98b5b20764f22ac3caef27922bc2aaecb5716ba55745b1557d96ae2d04561957d155156161be804301fe26aaac1ce130e6e3d32ac0c5370a761a6aabfc28b03b153463db83392af538cea398e3329a14e5e5b093971561095612a82f4a74f4e9c557557d83d244faabdc08701120214a18557996be1cdc5b3503ba0762be269dcd3b139155de6338ae4aaeb303454a5573963246a457d5571852e0f529d9c33307d64ecaab6d56d15d955be24b9442aadb1bac5784819903237daab5ca4f104d55a60628d5685230a440085567829e498aab2cbcd1da5296e19983eb1a3a296aab1c7551e6155868f580892abf1b5ca6e877aaabb3cb44c68e25173e2bbaaadc08701120214667554f8f6e1f64aa782c506b555667628ad6aaaf0ad455f555584362a6a756cead163d554e15a8ac515822a5c53d821b0e720e0c716c41b1c5a2deaaa8c7390d01553e3db87d906b955366d28a96a7df2d445af8aaf16b22cb49f78b1caa9723c41ee8da0aa93169c66c4ed18dea3b42aa3c35f06b20e6c07755458f7a2f02aa1c56b16ad55061c58cd4aa7f53d43f7553d9b2e50d2a9dcae700fe2ba2a9cc55115cd54de82287fcaa6b3fb433f553395f22b3415a8ab4a75b50cc71393acaa6303fc7e254ed96ca2d6c5a98ab1161a2cbc31183850952) (ReplayFast.packedGroup 6 0x344c19982052852296c0a88e7b016e011c2d94d138b6e16ec03886ab1a261624669809f0b66054463b87bb078e5732689c5b70b7601c418993030c221674a524bb38b6e4c0c2dd80710f6a1edc33781fb040a268cae683d3082a109c0a885af1766449c23a4bb392c224a44b8892311eb0e149cc46cd95ee050c35585b70b7601c436688f523ce0ccc10291e906be19bc1bd80c50c6618d45d9841521521f3c4bb897518b23114a3e8e03165e2c9451b8b26976732dc0a88af5130a18044c148f595d22bc4a7688f52a4655dc57746cd82861aac2db85bb00e21b345d991e7066608143dd835f0c6618d4a6f8593013e344c01f4bb382861aac2db85bb00e21b3469f849f013e43d44cd8af11c7a10545d94e3da826127c87a898d0fde0f5c57885b302a20f343dc83390cde00fc11688f5057e12d433182f50e6650dc71e8b52a86f374c57754138b6605441458287007e449e25a8662a1eb389465e91270dd22d9269fc5b70b7601c435581430b12164c307859d1a7e065c9a1843a9a7f34fc3dc866f209a268c6d4c2c507a134fe826912c98ef18cc31a803a8d9b1ed43db866f03f608144d182c507a60f340a885af03261b325d9d41315f11b3620a87b508764f4c47a808708ea127ca2e86cd25721ba4a9194b48dd32d3c6e98b568d9b23d49e987ff13362bc465e8dd30f9e2d3a134c77900cd050e09481430a1e16d4a56414384d204a437481430f862042331c013029e16ca0a1c5b90b6a050ca294659a7ba36620a1c5b502521a7435086630cb21ba4287826908ee50ac24c8017003211a42d9816900e243d493e8153011a022c0c48c7702862db45cc87330d0e0aec15b86cd08960deca608d3f16362cac56f8e1917662dea69fd46f0f9e25d46228b891a7d050e3bc94371b5254ec9b387b7028531de3e38c76a1eb01c42d980172986053ca35944b1b5254f452d8f8b12ee324486e8e7d21e951ae8a1859d193104a62da94530b7204a212ac7c10b2504a612a82692a8a143c37485b5025251dc235846904aa519442586ad002e196413485b302d2054c038808d0312557ca3592eb0fba51ee22782c108a551ae57c946d27594fbe3eb92eaa7af05a42d942558b7209529d1c41b15f14b762dd8611192601c212ac12928ee11a423580170b6a1ba428782690b6605a40a98071011a022c0c4825525ba4e8c9eb8b9905760adc22884770d994f5e3bb8812a74704a4a3b846b0dd211a412a92dd0b66005c0b48153031216d4287866304d211dc35595c91022204c3db87330f2a1b34229814306f652143e9897d179a21546368b17162a319c57d485595422c9459383a784364f2212ac12928ee11ac37485b3002e05a40a9808b011a143c03885b508d20064331865904d211dc12a86b72abe0a7c1d394b1289654ec1878a4b05950e9e287816902a60624045807124fa11dc2b8858b0b2616743db91ef297208c41e283a7061e1144a1483d7250e520c20d93d6874f52e41e283a727460d741bd8855286a2d8c8c3947a90ab2634a408cbd08364f6c56f43a7a9720f1457b83a72a7e215417b898f130e3a746228af3048a1e2a12ac12928ee11ac37485b3002e05a40a981890b6a143c03884690032198c32c826908ee1aac9f78b6d17321e4c3ca82bb0c2e1144366816924fa164c2ce87b723de095457b53ef8b6605a40a9808b011a143c0388477053e1df49f786cd06260b2c98a9524a7df143c0b4807124fa162c2c9860f0b3a1edc4ff87a723de2bdc160825586be51aca9f412984d204a4aa285b904a943d65ae8b19278e34e2719c2b708991b36a9d8af484ab04a436686630cb216d4374850f04d211dca1584990d6e005c2d9816900e2530c660825523ce0ccc9d1425584aa4c0c12d830f08a211340d8837b1c6652c43e78c6d12ee2ca49098b26a1bb574c59341298d9a198c32c85b50dd2143c134847702521ab4880942b002e11a42d98169029e01c4a6194970b7205a400b80f10ee601c4026884b271e4fbc9819503002614f429f860f0c2604b422890f505ee38cc86e878b0f1a0f14a0f50dd92ba256c4758c911cfa4372a4bd1e70666551a9f7c773003208b400b80f1292e14f4009828705ea0b041e6831f28da4fbaa4bc04d0c1e184c0968e3328db50d4a06c98d20773894a0d484b8f824a5a094c5b90b6a1ba4287826908ee04a4038814902ea46bc8ec83cf06720cec2d9940d09da13ac14a94971e0602148588011293e4cd2094c5b50a1e1b3432c86e904d211dca1584990d6e530c3b995a9029e212c0948255aa7636a2094c2690dd216d4287806b2856126436686b70cb2530c3b995a9029e212c00b8469025215c412a484b88d201ac28793032b620c3c009853d0607184c22842558d6e2bdca1a8255131a0f1465e943884ab1dcca1a898d131e261c65e8e9d188a50e48218af31096004c143830305ea095410883d72075212e7db87ff030e145429e853f0f161e0c2ee8c9f0dca2494512882a8d9b16d4374850f04d21aa435586cd0932204400c91d92b8e08b40b4814f002601c43b1830710951b362da86e90a1e50ac24c801708d216cc0b480710252528436641298cc6510c19991e901de04a4a7f81210b161f22366c5b50a1e50ac37484990b6605a432c80712986053c23480190d561dfc331826908ee550c2b8822d2b9a)) (q (ReplayFast.packedGroup 6 0x40ec4cd5399a5624e62a1dd2b316cd4e6657b9435131a32f4a6a8af4a563011c90ec71d1d4d42f64bb897d19222f343f5943297831ed45e04ee98c6a18cc30c86ab1dd21054215921d0bf242f290ec4330862003c47a50bd811205442d9809f25622bd47c6cf8d0fa642f44be8ac1152e2aec5e6921d17194ac661c80f528ba2bd43e990bd12ea2b0454b8b8904360dda774c6350c661ed440885f90bf617d477a880f21863ba4932800f266a1ccc1c087d312da25ac61f8c66a43b0c8455b94e9152d42c618682f491eb1054218843324ca42c485988f5218542f65779399153542b62fc92b09c7b2c2c2548b2c93af050c33786ab008e42b45b189d7040a07f485e83d723ce0fac2858e3d0fde2634712921d086210cc18b9293286f1d843d3521da43a011a4ebcea70d56268c02382bf058a07ec65589d70bee10c421990b0a15b050c33786ab008e42b410281fd217a479c1f5850b0a0a38f43e6897d179a48742188433062e1e9c39989130ec252ec932800f12da0e9c491521d86661aac1ea81510b5a053c40888130f8a1ccc3b1876110aa42cc932821b2ba142f61998d13029216b403887bb0a1642f4218842b1012563285ec3cd10261d8c14d50ada15a011a4ebc9a3078216b44eb50ad8d56268c2f28ea7057e0b142fb8f8913ae10542188433195642cc93293992185275e1e687b71021011e2dc80468bef0cec90e40478bee18c402390ad13ae16acaaf50ad8286011c2fb90ad0c624dd485e9561286e1394275829703f61b64038877b27aa46ba85ec33b02a236a42d994a927aa13942758071217a003aa1bc14326ea0224043877b0db24f4e1478ea6a6eb13b423a86d70a72557a2fbc0470bee52e2979cb5b24262d82959cb5b1b362d827b2cd2f0ffd17de02385f726ea1ee41e292b316ba2d8c5ab92f31b5210547b287fea5671ee41e28c77125a36a263bc6350c661ed463b8089125225b401f8085010e25ac00d859325654e965b18e7d16ad4dd62eb95891336389465e87cd169e2c245ae8b571896178459545f78bee3a9a98bc5b30a0a4762959d1a9266938465ac8e3f16bd17de2fb8143040219ba6d4c151140744b475345f7808e1ada0cacc911e5904e61f68f512afd011e0a186ab008e18c4893908702724d042f38631224e421c9a0814f032a0ccc337820503fa246c2d984e509da01c48ec90bd12dd06563189127210e4d040a781952ae2280a0cac41527a504e60238631210e449c355814302720654949814f033617dcab88da906664e926d4c19b140719bc1e0c9a31b52081a0cac139008e18c43558143032a0ccc337820503fa0f042fb93a48783175c3189087224e004c007943b082a1f344ba8c451c2205241fa8cb6842b0e4c98b41958c62421c8938a030bae2e6436c86dd0e6616c410a819b032a55c41e083d4842b175c008800f218655044914139808e18c484391270d56050c10a9293029e4acc3378205027216ca85ec19721794ace3189127210e4a4c337814f0c62268c5cc86dd09ca268c959820700e20ce40ba83d2a5670b140fd83d3067625c2949c00f2161085602386310286085433790f5840a3a9a85ec173018531262a88e80842b011c3189087224e1aac0a182150c621f34337897d179a268c5cc86d90dba1ccc6248415134643d49328011001e4cd449190bd12d5421e3ac90869d4f16dca4942158d56050c3e6897712ea335c62282151d4e2b043558aa707162c5431881430cde076c4d183210db236b43c98aef15163abe2ce92b2842b18c4893866f13461b6439987591d5e268c10a814f25253a9e3e68975188a25dc66b86310d56050c3378ea71f12076c4d18afb156e1b6436e913f06421ccc3c984e50ffe0f5c6d68ae5082a2a0496e92b2a527268c42480110f6e4a4c1034ea78f9a25d46228ea6a6e7027c2c9484980263a84424512789d61d5c36b4ea78c6219bc4d186d90dba1ccc29a875909ca027c3ff841521ea474c75390b2a1eb053c6d481389d4f10544d181db26ea00442c5821b040e167464095cd14fd011e75386ab008e1784a764ea7808e175c355912726e643d475353af884e569a87ac5b5067e175c87a8a6114422d445a58b15164a4ebc4bb897518b232446228d250ffa20048178183119a216ca1b81151c061fbc0b080a701b150de592855129f54dce8939373008d3a9e5a78b0916ae2cac3a18ea718cd4dce2eb85b526e543d63e6897d12ea2f346228d250ffa2004683874314ca27745828b27155243f42548f1321ea36aa9b9d5290f9a25dc4ba8c591922311469293730ffa2004acb8b5116062c545608b2505be1d242a8902f0106060ca1b511587c64452a1bce030fde035c1f18ff6a6e7311469287fd0e86565a893c5e1008d43d60c187ad0ab254d269fc333002a05440728d3f0b7a0814a2150a99dca229417f421587a20b1497b40478b6a011a0efc1df064a08540e44f0b89ce004a71ecf0b26e532965a98ca516c934fe2d9850523ce344e65b83d305d60a6a652cab1161a2a5410d8c8097670df4190821b19491b36319863512f516a61628412808f16dc2dd80710d561b340238bb3066608148f48d1d14b616a40a88e7b225a152ca344bb3ab9a1054213842921524f4c7c487cf12ea31143ff8733257227fca5a854b146e4992023c5b70b7601c435581431766) (ReplayFast.packedGroup 6 0xa3c0ff82caab1b24e47695589969e2d5c724c7431c9155fe82d8938a69b3e044b8863d26993e0631f83391f0155de8f58d4109ca4c0aaa1c33b1b5155063a684ad0cf154f602386b4a7cf0a349f3552f801e42caa96c5170cf154a66838faf1001549605c835eaa47448c7d754ffa62a113a8d1cba5234553c68f3833329830f3c1e681492981418683087ff05a20b6c12349eb8c7a27aaa76c2190e9e028aa6ac099012a086c12654c1851e01c2a5ecc911d1d52ee01b80350cfd52e630d8977199612244ba8c4512fa2f345278cfd192231643fd8187014619e401a85232943528441154b58e9e24f2a58c4ff0fd552be4398b9b027e242a730c2b91cc1529624f80f50b1552862ed8b75174a527e8b187ee8913122437f864c8a3f147c19e5493a64225daa42c1e924354c866488904a6130e2c99087ce832b26649848194a90748d49e65481969a15ac5aa542d80de4c8a9d6cad90e862b6a9d2cd7315e924a649487cea3e72dec56e41c9985e5462040c9451339011e2dc81c901022d9c0238ae316ca04a457c91f3287618c49d282030cde1c448b0817328e14e965b28acb281650e4990c4fb12ed485e31884ed26ea16cc0b49160875f324446e83af1e5902060408b4f03922d7439c804715be2d8c53689e502522dec4cc899d19223a748f9823316124c8410193a50c6219bc37091611e1e1e140ab854305ee44843f6884715ea0f5c455839126fa0bf483980e7059a0cd40259216a74b2b7c5a7873916f6266464893a4a64352545b151f383921ada839c2030c6241cc337501594aa28544114f298cc21c448f14e8b81ce0d826dfc6250cf1362e1c28aab0dca2aa25e4ca470a4625747128dd28103020402381c902521adc5e48d8b16a22d7c8c394449b17080c318945d0cdd2dce3708b729793362c3e68adb15c236fc56e44fb99ae324491a8c090dc22f22040c1c909f6011c04092870c621f3420d8975188a1ffc83f901512ee324465e83dd246a1b848f94081808e4a1c0e48acf15b22b74559873907021f3c4be8975179a311469287ff010239be2548e8b17f1020656c81c915ba1ce455983810f9e25d462287ff159a10545c48ef3244625f474e8cd5148a281427d80810dc2291c411408183921adc3188129010219bc0ed82631e5244fa27dc047039213ec6c5c7cd12530f146c5492187022ae227dc3c5140a29145708acf15b22b7456d8ab323521b941c087cf22063354a1685410846108441141c9808e04a435581c90c621c1c27d8ae315622c34490866f03b608140fe92d509ca13b4038932112de051c07187bb018603d45b28b530f920ca410d8385020e26ac0218a9492432d9c57186ab0e0e18c40948acb06460f743378b6515622b2c1c581db18f513ee0e487070c621aac023812909f619bc0ed820503fa4b5427284ed00e224845568b0915be25c419b814701c61eec06180f5169e1f24194821b020e2a4402183831355248609484fb03921c1c318866f040a011c0fe86ab25aa139403884ed03b6248473787c9125252bc74c892292533a644944e6f83b64b5427684e500e2248473789230652106c19b814701c61f34061897501ea041c5c48f7306e539be1c292d509ca01c427681db12421f3c4ba8b89275a24a47e28337028e038c73753ada5aa139403884ed03b62e2c490510f81ea3f12490cacf15b22a6448b8fef066e051c071821b0f9e1eec061897d0f92328c083824b008629f227dc04703921c1c35584fb221e2d8a27cc82b120213e2410c8211241443e5638adf06460f74318841b23e62ab41be910ea3e723244cd83b30ffe09e475e44fb808e072438386ab025213ea28cc51909a5433e1ee8323076542ee313915e940f0e2c1c78a7a8cbf086485d44fb9f1625d4622865f09f62b6232fc6310cbe2dea27dd2871f123e2c4bb8cd729e225d45c4897d179a18c45028a4515322acc10d8b8d06ea108427d865f8e66281a27dccd50cf6443434090390c4a206c0538bc9069913e626884d309f6151a17fc5db1009072602386ab0efe13e45718b5316b6188c5868ab116ca28d44f68a7529da15c4194838504362e343e78419082e25dc4be897520b6328c5e68b89279237cc1ba8745094602c49bf807d1d0a206c455886304fe07240ee810505fe409a27cc0470d564eb402386ab0cbd0ebe1ef83e1075e13e47d750bd91ae432a32fd52f0cbe1f327f7c3851531197e4bb897d12ea32f46488bcd188a47cc7f7865f16960ca420d90bd1d3e1fb285ec975188a0ca47f78385171225dc4638c910836433c1f094812179197e769952c8253197c0944fef954e3fbc554548194c228844ec8b4b0de20ca47798b7b119a3722725c3dd1b1d011e0238e4b258b1c4c75352b18fd62bda725ce4b2562011c330865f0cae1adc9cc8959066601bc99183f3057a510c1cb85f7079a0f4c0a7843b0f76023c3e4854f0b5a4b12a3ec3c50ffd51de1f6946f857a0f329ccc5130e59392e95886b72732011c370946f158e0c842da8b4f16ae2d745b18b6514da279412d86230e6a39f4725916d131a263c4c385530aaa389474e8c450ad6291c3ff8423179551be2da92b10d6e4e6402386e104b651bc4f48a7116a22d9c5ac8ac916be0f141c0832122061f3466a8c4d260e14644be818725f62f345cf546f808e51763708d98a077))) (q (q (ReplayFast.packedGroup 6 0x3ebe35d82330efe186c7d7870596162c745648e0703d61c127d7c61b0b6e1f344bb897d12ea35245e68c45149e341c3fe88011f5e52ec39986e9082a332c67e94bd1922316430d84871c0e36ec69882b10dc242f455a831526061e9c68a84510a960a5495050bd9e5e078c6e48fff12ce427e1a185629f5f2adc5268a0d138a3244a5e905f1e5e468a4a5c07f2a7a252c3e68975188a200420a8d0515ed252e03f80472a7a3ebc4a587cd12ea311440084151a0a2bba7d7c7cd12ea3114400841515da34162db8e789297427c4a5807f2a7a16dc682807102ae353430d8e1b1002105473c8ae70c36121c70387cd004625dc4be8ccb297a35245e68dbb1a6252ec3808faf159934166a682a10c36386c40084151a0a2b345048a4913821f344bb8c91297a548a682c3111a09427e03f953d0b6e35344008ae5082a39e618a8391262a1132682c39107fa11324a5c07f0f9a25d46228801082a16dca7846e984b62b9a03fc0472a7a01fc5168a6d169e2d145848b630c36252c5ab86eb0e86341458d909f158e39e456f9587246a121423d898d131e261c7128945188a1ba436287ff0a4642f426c4e7996ae43e45a787430c362c245368a2d13ca0eb4990893913321ba42b587ff0a460b6c0c3807d1dca228473c50f98eea207482f4e798dd643e473c86c707ca251c6e48ed91bf1427e5a7874316c6427c56f93212549427e97b833300de07fca8b8af49a0b2d3c5ab8743168a2d8c3758a6d145a121c67b8d051bee4a2c29181871256208c60282db0ad5252e2da807f16c6011c5a28b4f0c362c2458d84871296427c563952520be1c048a0552593ca28b45368adf0646186c93c898d1db23b8442b8df9180215542a981e3103e210c06b8ebaa4f339c456f509fa3a63a9c03f894b16c60a8419f8adf2a7a2c240238b451636121c5a7861b14da28b44f2823312c226344c38ed91dc238944628df91802157c8bb8553036e06e405187fb0a4e0edc0c0909e92c307fc188806b12c1252e03f85d723a6252c7535277890e332c62c9276929756c4a9e831112960fb457a4df18ace157c06b8df092e31c34acb494b851e17dc4a5897092c3371c4b08af480ff16d403f511995860f7456d4d978e02446263fc7fb129101fe03f804718fe297450e8b3f27622c045a087cd12fa25d45e68c450ad6374c63395249abb357493c4c7f808e01fc6ed953d1b2e1f344be897518fe2f3462289e9146229c45a88b5916162c74570856b1ba628dc70384872a7531fe6ed8977068e25dc64889052b9a376c5828e0703b631fa6cbc07f008e376c3e6897d12ea365c5e68c4513d228c45388b5116b22c2c58e856b1ba628dc70384872b8d365e4bb834712ee0eb46cb553b836e148ca9d90ca98ff31fc4bb55cda9262c5a63fcc9118b224146e383bf160a2c5c1c8848718fd571e16d81b7207254ee83a8d38aa4b28dc16d852311fb061c411483b907623f402289ba868f332c62c8c91120a1fbc5828b171586300424383470acd365e19f8c59192224143f587ef14ca27745828b170dfe365a03fc07f23a71c34753509f8f6215548bb81b70372028c3fd874f07760ecc422815b213d01fe03f8ea6852718fc8938293002129de0ed8a769b2f121c2b3816125f9292ea9d8ae5090e2b9a149c759052501fe52580472a7a01fc5a38ad70f9a25dc6488d971ce22afa6cbc5b5062201ac0ff8dc715da25861c88c7d29420d848e980ee80ff16d403f494b83e60a34165407f8542292c35d953d04661dfc03f87051b2e2582382c9e914622d445858b1d1592186c2438e070f9a34e40f1897712fa15542a9881f1ffe31642488d49129620e42b3870501aa571a4b0c3110bae54fc3f783d70f9a25dc4be8975179a31144b0863d09da513c89394dd08a206a40094961aa7e0c44a9281a90c26474c3d389610eae1d64008552598b20c44a9f87ef07ae52842eb845108aa105413287ff19725414943843d28a21ccc0bb8d67097e1e9c307858b2a4a2c9458a8ac11b7a2a2aa92c61b149e232c9e090151ce2154455c51d38352184c8e987a6a9430e748d24961922e39c44b0407f9b2e01fa954c63d09da269a03fd53d0466292c150833f00fe07fc1888dc725520b2c31e8289224e5284009407f93d228c45388b5116162c74570861b090e381c3e6807f1a7225dc4be87b1118e2f348bb81b70372028c3fd85270e9e0eec0c08822a55307fc18882a10bae371c165828d05124aa4a9285b309d6003ca50c17729722bbca5087cca97306a463e54a195ce2b944be8bcd0c3652ec4ba8c45149e25dc6658cfd1a9231643f586ff090e34c4a5094b91971549619b9524a55302140448039007a09b41c892629497011c52586e10e1a4bdc3e68977199632440e28b4724f32d445858b1d090e49e2525c047149654f42eb92a90f99572627291eaa55325dc6488b470b6e3a9cad8828f0fde2bb41eb95110bee07cc4934a4b8b6a292a6d4c33b1b524aa400755b18c7a13b489390870cc556a60a485b2a57b0ccc95e8070949754f4ad48ea7162a2c0c5a8848706220a3c5cc87cd12ee31642af87ad149556a6a9e8ea70c3616dc1478311173256a41478b992b6156a698195a904b556c6ad88af6ab8f011427e84d4ab632b9c525ca4b2b530b2c2fb81db03e6381c4b555a7835e31f2acbc3f30622) (ReplayFast.packedGroup 6 0x4f5e27593d72ac54dce9b98d6d28954dce1358b4f168a186c0238b63289617d459585b5163615449b98adf16c610bc2169293065242b442b87b5131a16ecab1890516ad4dce2f283bf8c36204c1df875526e624e2776c32907ba3bb2ab1c647224d512e1358af4a6e74c845ab43bf90261ccc4d08b0884d7011c1358ddb0bea16d41df944b0f990efe2da8047077e17d41358ddb0bca35b4ab1842b26e6204c3998b4b164e1f344be8bcd13422c12ab1c0470b6a17d41358ddb26e64aae58b8b270f9a4aac56d4a0f92ea2e244be8bcd12ee0e1410d8329141d252e530894b149954ee9bb8bb0a99700440098926a89725f44ba8bcd28954dce3e6897719224dca8e6cbb10e424732970d2e11601512e6928b3f16022c4c59184a90aa231249cac67f06da259a9b9c905163a2c2c243944a877f16e41df52e1967e2c4caca8b229d532bec57e8ab70aa2468a6f2cb15161e3a5457d4473802e00642398ea88a6714cc0098de4877f2bdc3e68977192209ac1df50df86520ed22fac5f50f8a54ec85688110ec6414e4248ec18bea065c0c98ec10b65354e2a88d529d831f149b94a4b873a114a135d1d304d51c162188f81010d0a4ea3087ec84d716d413580470d6a0a4c38283150b72292c82987cc94971d54a9485e51956203440992870f6a105421692af0db24b4c93383dd21bd1c1602387552a76292c5764293808e1d54149842b0bca204a149c0470eaa3b04149870510250a4e3aa843108660a4c3e689751a4a532c9708bb09d83011c3aa87cd12ea3494760880f10261ed42fc85fb210e498a760c755086210cc1498ec129961ed489393952ac53b063aa828f0db21b6c2758ec12b2f10c42199262ab1318fc36c81d70f75561e36c87b907a94b8603587550f6a4b8415d87f69d831ed4760881084d716d4135553d8f6e0d6aa01c7b701ce500aa65c4332a76203485685d72996003c99a9265130656544b5553b8bea3a5aa94c42f0bf6204aa92c43327be004c00789829a0b041c01d426b808e1d542f285b7102620343da87b723a6449c9ea86d92a4a10ac98a91890d6a0d641358d04aa4b1d542f2880d0f6e1ed474b86d915ce3a9c15d82b906b20d7c1bd80c51b46154457442cf979a3a7439e80a3059e1e124b7c28f29722e644b7436986d2232aa91c8d91155545e3e68975188a2dec55954b9851e17daa4cc2e903a608c27dfcfa11f7d524e0a88088a91f0b14160826c9bff186c6ff53bf872210045d881ff061e27141ac833504620bbc2264a3f8dc228fa93bc391080216fc5d885c503fe523a03fce4516a1011e03f80470d6137561c08dd4a10b0e1c54741d9852e0762818c16b02da0d6a5c3cb191d8a2c7218ecb291d8a2cb203fc07f161a0c742eb8b6516a617845978b870b6a2c7a5c3cb872b290c76a4c8d6d0b6a0c726e6c38715290c7603f831d15c62d9c5b28dcd210a2b2a6e6c07f163e2d9ca4c804716922d4c30d8b650f9a25dc62c8c910fde0f5c35a83911b9916f638595c8863b01fc5b39499008e2d948188b1f25ee16f49df83ed0e1a0a3cad885f72a22524c4b781f3063a0f4a818c07f20622d9c0238b5316922d943e689771922186c6658489159628d44f68a7520be49dc586503180fe52641f5804720622d926e6cb0d1b9a381a818cb6720624efaa4cc07f15f1524e2d78151293225ba6a5cd4b16c94efe76f8d98a06316ec753864720620a3cad887570eb217dc9a0896f029e4d3619c83d2a0630a3cad890310bee25ba952c3210c3607a41be8ed32543392449c529b85d60f3a8d1c32312cd45061f68ea6a17b0aec3da8baca00f0c343ac929a9f67230c1bb4faf850e0f32682c3150b6e341463e94b919ca06bc4e280709f234c0c21384509c93332c66b90071195390e00a80ee9abb36e406a8d20938b0e440ff826c92c32c0c79d8b0492a329442438d308e0b2ec42d585ad07f20a3ca6187b907a50d1e1a18d5680ff16e4023807f0e0a0d1c5a2958916c51bbea4987cc8ddb392459343478e0a01fca9e80470b6a0d1a1e4c2af0fd90d1e72182330dda0d1c5818b4b162a241424383c88ddb376c4f48a3114e22d645858b1d280a35749df84871c0e1ff437786ed036e34e44cc927722ed0d1e6a68ddb0ffa20043a184150f9a25dc1a38d0515e116065e985809297026c04a8a550952134a382c5b50e09214698194c08e0b1aec03f80472a7a1c144f28a2d14da2d3c5a28b0916c62c6c30d8e1b12962b1c20689990ffa200439988511b962b7a428c4152a86474c9a6440d890e186c6658c911802122482f8f2f03c63724421840d1ffe136c4658327103e128c428494b96c6252c56f8f911636186c58484871996324432686e112c23a9a4a5c9711d4d1c1635d807f008e54f4119877f129625447d787051f662b5a382c6bb12a2186c38289c5217a2b4487cd085157142f630d8e1b090e381c3e6802312ee25f44ba8ccb18b23244a5e8d49179a31146dd8d312976200438090bd2a462aca4e2c9c5141a29345678ab70f9a25dc4ba8c91297a31146cb8f2f2a51254653089d916062cfc58a8b5115821f344bb897d12ea332c62c8c911a92311482f8f2f0ffa200416f8df91b9225443a885250a364afa6fccdf90f5a020a7d7cfaf168e1f344bb8975192231143fe88010e6610547c09543124e18f427681c50dad)) (q (ReplayFast.packedGroup 6 0x4ec45a455d5962e1d0c58f45f595e22f9457644918b6a0ec43de880d0ec61ccc85685f51f3a1aa4ae986a90e66376c35784911d625754a24c32915993ac66ed8ad9169651245a844918e662bf45968b0f164621547588487092224e2aead53910a62f344d08ae4aba710bc4eb9265266a0044007801312d6249c4b689832b9312a43758cf6aa471dacae35495857e0b142285449967e2c545928b030dd6121ca244c7798ee54a2984c37d158d208619484fba11a37ca1d8c04704d613ec4108b5d15be2d5c9848b0907624aae3e292ab10190ec65b186e5169e1cd43118b2b18ce12a449c8c9111ba1b1c2da8b631636154479683b124e94b6e96d85b2a74b03fc1c18374a61313ec9d29308a24b08041654821a61213ec9d2826b10421ada5c6c37d19f52086ae4804709f62e343b5876d252610bc0bb873315be2d8c984812904d62d745a78a2d13ca1fe4a918b091636574c59584c30aa212a44f595d7158e5254aea8323131a261c2a08ee110ae44942ef908f0c4e189441055d78c6241cc3db9462abab154456f8a6d145a27945639495064626344c78ee110ae3a747018083211e189c31294f91729574e6608046971b13ec98495c9008e574c5c6952925252e365c68046aba718c4ad0512b8202033c89555c989f62bd2ae3c42d085e4a4aabfd02d1655528e102866ea9172b9c55a8dad14fd13ee2dc84faa7af14d427853cf964a1cd45944e6595a24f042b044e7811a005c27381530b65196e55f861b1581195e30d8dfa89f709ac35b93092afe04a4135804709f61ed43db87c52b8e39949f044fb808e09acabf93d709f62d7c5a88b0b16b246a49558b2c89f74c24094826b2afe4f5c63b865b0f764f3cae384fb04060cd419b866f29061ddc26182ed05ce195aa41c5390a6a11d404453cf808e09acabf93d725573b1c9358cc098ef023404587768cb709acabf9309008e4f5c63b94a32b8e18642da92ab2906196c29a926b1021196e32d87b9291616cc2db898d279e32f4a14923927b5520e3e6897712fa32445e38bcd0dca520aa51cec7017a11c42c953d7aafe09ac02393d716be2d445858b59101a1f14a5153d7a61255fc094826b008e57243da87b70f8a571c732ce6509f71f344bb897d179a13ec9e64e659d4e4f5c732942cab9320340234657810e11d427086570e5950460469410ab8f2b6456e8acf15a646a456d557f84d655fc35b55a1a6e63a9a5dcc76b177113ee1c084faaaff4c2409492dfa9ca3a9a763c53925bd02f605e8ec70a0a16caa45c7b90cb616cc9e787ef07ae0d7ca45465784021f344bb8c9127ae1fbc32b95a0aa474bdca72c2012045528e8d48b2ca8b31ee432d8358a7af1fac370866f0406522a1dfc631077d41ce1c890729dbb188c76e537389d6269a984c26b0d6123ce3e688f312e94786179842f23634b4c932801300224cd40078983124e0ca42a891b0a2bf275c57b514989d6282a207cbad0576103a893c18d032e04ca7c6d52305f939ae1c881f506c1354e0818dd49a7f0e44a2c4bc7a78e53924ebc42d085e499a47ac30f089523ce5708b1d1aa62cb2299c8f316bd09ae02385e5008e09ac5e394a30a661aac4eb88f50c621d543838d3e93af09ac2998b09169e011c5e385f5165612a4a518b630d562ab485687b527ae2d5c4eb86230dc239ac6f94d3fa3c256c436c9293052e3ba25e3c0470bca14cc2da8b1b15be09ac58486ab155a2d3c09480470bea2cac2548551178e0ca410d8af517824a4ca9487330eaa5744abf8b56978f2b7c3b0881326e62d5c194821b0c46416c8a44bc18ec62e3621688128a6709ac02385332946179413585331a7e011c3558b8d178e23d65e089d70e361ca43c78e7b0292204c40688f527be1edc8f390e29783011c3da86330c6a2f0477a8ee927352f1e023826b0d5614cc69f8b8d0ec242b440987b50856275c3e686e112ee32449584b8d8c621d5438391e12b621b645c68297178e3ba499a800f24ca1f3446d802f12d6248c46a89830952086c1c2897d12ea15444d78bcd171234946d581851be61a043d7862722be3de42938e849dd310ccaa18084978f1f145e388489a7f528c0238ee91f1a275c5e08d3f0856565a774c71d25ed34fe0238f8d0c6618d47748d3f01113e3631887550e0e1b6414792f6971b18c48934533808e17942dc826b0d5604a40238b8d10221ed4409878f0f2a19bc40987550ec61ccc3e28ea71f1a14cc162912e9f1b1f344be8bcd10aa2b945788c6715dd2e3613586ab0252011c2fa9373171a2d445708b59155e1f347c68b2c971b011c135812926e616d45c6842f085a14ca7c6c623141d14ce75385bb0b6e1c741898cab0a652e365c6812926e617d420a86ab0f9a25f44ba8bcd17122b94ae48ea715de1c741028af10cde319c3da8e08971b04a49b985f5082a1aac3e6897d12ea2f345c48f8d085e10b49438f892b922e34ae34f8d8d5604a42fa841526e63e325c6c7b5171a2a9c560930915b12e364ba8b8912ee2e34ae6855120b53e365778f8d0c462bc2ae6cad12b9e3e1a5c6d2ab15521ebc5c655c988120e1455055c7a15a203499a800f24ca0044009873312da319c4b5544ba1860f7496953738eaa1c1c8e6c63127aa0efe36c91890cdd09ae9b991cd008e17941358b6326e62d145a78047289610ac2fa83bf1655) (ReplayFast.packedGroup 6 0x42ca1d7c5b5075d4f664f584e7098542ce7ce880d282249aa5d0d4db1691205e1e2873516b50ebe40b83b10f7a0ebc094840d21665514406926b282216dc2dd839519b24c540389459040a18445d0866ea167205c1d887bd075e1ab409486312bce5514406876d0ed6130c4f5947f2a8a10543de843f238e00440079335216628ec4c1896b270b12a42a892178436208271fc01127f9205e40b921707620ebc356840d1c7e482e8c18af89c7f1f041e29183252e127c9058af11c7e2f344ce9518a4172d5455593d923e5389e98a9031089d205e90b83b1075e04a42068817163a2cb458594730aa212a449f915b11022bdc6db95491525205e90b83b1075e1ab4094840d22b6205c7138afd160a188c9054e27878a389c92a95491599456e3da87b70fb250b47534e27878a1e44afd915b164e21547139384a2b712a48ad8aa9162e2bc410d85512a92106caf255fb8dca2aa458b8b2715e2106c10d855109525524af2c82115191e4656e8b550c461e429c2c7fd0ffe3eac5e4841f2029456e3118c4b12722f3464888dd133a3cb48ad86c6a42f0ec41d78129081a4e1412ac6310f82579490b94630f76167c9b580bf04a94e1620683af0252051c9629374a4ab2b4c9e08a9914fa12a410d8db71d573aac3404f29866a49521dfc39b0b4e039c0d69384828f0ec431886ad009a04a43db87d90fae485ca168f290cde07f496a84eb09ca0efc038808b010e40c4071814723fa57e608880c2a6eb18c43379375040a07f496a84eb077e3a6404343bf8ef60efa760d5e7076121267ce92ab1d2e3b0493982f310910ebe1d895e7075d3a1e2438b0c97030afc160835e875f0ec41d78b47163a2cb474387bd101a1ccc5c04f0d99b22bda743cb47081a2d7c5b3873917032c2c4d2c4871d2a269449c43af881a3a1c6ed95f72a962e044ea8a1d168629745898b4116462d24aeb855116024ee4254893912be49d41d78f0cabef0ec43de9545101a49ac2db86b307321f8ca0893150b7601c4187861108a94fde58f8b0d090e4fda743c3b12bee2c4caf18b230aa22b5c52e840d168628744ea8b490e722c04254895f29b6106c194899b06cf34a47128e870afe0d9c34055f78762103430d955907322e043de954517fa2034399876d0ed63aa48f0929115cd57d69468acea5232b9437a848725162ba28f0cadd16524f1c9d48a8f1b6e2f1c4884ea9a38e47840098011001e24ac00d896b1d7e260a5c0c61b081a552c75495f316522d845148a6916324f1c58393a9090e34b45e38329122224e44cc909327123a5494886ff0a8e1d3c5c055f39d8a2be2754c40d2a960ec430d8ea90dea3b1458f906f161a57c624393d09d53186c58c93c7160e16dc754554baa962b8aaf7d4bf15f157b63de8f9d101a1dac4eb479195562f1c3c855e395da57863de8f9d101a10b4217876b2997003ca655559881a1acaaa5d55915b910362da840c8923266c1c18e29236910361d886a9081a2cfc5818b15090e124469b8b530d5e2a9c56c95e7083654e4a958aeeaa732b641948b2515160e0c4d691b4a4533114a6b440d8b6a0ec435484911a6e10345a4861b15c62c343578ab1163e16dcaf3906f245257845655229a0de2c7c5a4861b1d522be2206c5b5081a2c741d886a9168e186c5858ae10d5e16dcaf38b2d0aa248a4aee8af6a4532b249d383232bbd10362da840c93ef03a41cd85a513ed38de71b89389f673e7c074954f25ed304e191954a881b0ec4af386a9081a304c56b4db591e23682609c6a916262c8c2a88b0109521abc552841b04362084544952b15d920866db80ff07063ecc48c440d87621244af3840d10422b9c30d8ae90aa24a1c42b898d2a7d2086248840d159a0ec435784912bce10345728ae90836186c2548ae72a72304c39988211b6a29e48c7c329231d36d62438fc714fd20861cd85a7104233bc3da85bb081d103630d83b12bce16dc35d86af1b6a26f45228ad315322b449e08a05159e12a46968ea9156610349144ea9872a4c5453b4db58c360ec4af385b70d5e57746da8ea9156e57664c38e709b6b1abc943952b2bb2186c3579585090e1544af189671b6a240c6068a96ab0b2a7cae78ab92b4a5614541552b8d5e01341d081b10b4e04cc30b91fd032e54aaaf4c3891c4536d62438db5134a23a2af1ca7b14f2578619181e92bbf259c4958c00abbb186c0268395262a3404aee8a81153a2bec57e80ff0aa20ca410d88ef2545577641095d995422c3c54293b5890e3f1a680c1b10b4e04cc8fe8197089d208630d84a910420f6c2a895eb1be625045e688c3133a577c6e548218c3629dc4108a9e94ef121c680831f12ce24ac4818c0114ee158a680c48706b60d6406281db1a010f6e1ed8aa0903b207472c4fc78086106c1c18fc69d63121c9da4e77802e0432248c49107621abc35495e70b6a39dc5928afd165a2c9c5878b232bba121caf48df69cef3ac46ed95e3102e57649059187134224e45e68ccb1cee57ac2a884872bc2214aaf5c41b15a157a64958c0510a9579e3e0859b2bcb334c2c4809f25b5578e2b88ddb102e5764609920b953a2c1457d8acf0aa2482c7694c1398262682af0c32915ad577e56895cf06520de42ba8852abb35754aec93ad0e8615442548821155157765978743164d576e95c8acaabb32c143a18b0cabaf)))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c53e8ad327822b3c30d84a9159a2b6490f8a9901fe086c8ab52778aa242361c48e4088bf423422f5255abd22a8290bc0d507ba0c8c2a889671206261c4568c0d246a192c1a7515b862a09d413b81cb25ea083422a82c719a1423609487e70b3642342d3804b243e456c5538b15167e2c0c5a9841b090e54e28adc1290fce169c025921f211a456c5898d7b15122c045a48aa50aa2106c8ddc4a9242d456e09487e70b4e012c90f859b211a186c7e6915b231e49548dd92870b6e577292acd79276a2a8290fc31504ea09dc0e5823105e20bbc3d4861508a546ee30d85510f66216446588c31102266420d80ff16f60de433b857ea31f0ca46ca515b809627245288a8315f62c3caf58329095203fc8ad8379042231ccae7515b8c3622ec45f8e2911962f344cd85570ab255046788f11179542362cd87bd2a8a34dc5ef90ad17821cccae94fcda0de2c345978a950952463a6cac61b15022a142a88d71a11a2f3a22fcaed02522b9c57787e70b36186c1948ae915ca154422f4d6b86fe29fa5c3cb871625314e7e28ab298270b140384bcf8aa2186c4298bc5090e3a549c4864d0e664a9a491c0b902ca03ba478c61b08bd2126289850b0f551e461ee8e2289230c8c2a8800d190e2a0222fc487076110365608ab9157e2aec6ca8ab6877f35c42e180088763117c2af41298b7204a21d7c3992a7635ac93b93bf261e2ec4677812725c90536a9d8d6b072a1714200930f1762314c0a3c2c725ca0efc1ac41298b6a053420683b1162a051c0948ac110922c94aa2841515de10fc9348a8a8253051c1d8814d075e04a42db8aef072a10fc2dd931500e251649ba9323077f02ec07743af8762051c0a6840d2a8a57dc3de880d05e61dac932842f15dd051e0a68b15028e2b04206814d16a62b641d883af167e1ab415a43af829a2d442068b4d07622c0caf382559ee22c920a3c40d029a2d4c56c83b1028e0f1412a81290d5a456c5538aef230655245458329083612445bd4255829a10345a68b51028e2c5459f8ddb1606121c6cf4147881a05345a88b53162a2b645a683b10652106c1d781290d5a3f348ad8255154e2c940a3855102ae0efc4af8a8b07062f0c45d88c11c52316464888811336020c890921f1f563fda1d7c14d07620ebcaf38b24875f053458a8b3f081a2d445818f71169905362da840d0762053447888490f7a1ab41d79545082a2034399879115c22c2c5578b2d159212a41be821b23761a023c8c40d076205344788849075e1ab494395450f7a20343998415124642cc3c88db5087e4fc41be8bcf18260f74760d255159d2f3e42a8bcf0811304e1be8b8d001a304c5404b8d95f62a0c58b84a925d1248e1d888492a8a1ef440682f30e661ab4094876b098627ac4918acf25a649540c685a725d5248e35695450f7a20343b58ec10c624a1c179841507ba248c21a92c5031a19bc97581db0b4e2b9c5c68aa124d229e2491c7bd238e10fc99a8011001e248c51d4ec1a55e2ad26dac3db153a2a84a398aa8982715446da84a924ea2a32491c9831b6a248a478cec10b6a0ec40a686ad075e1034a1383af07620534356804d081a23c4a69953291e34a1c609950f2a7e519c478949caa7f2b8c567873924a9543e9438ab32aa62b2aa69c5a703620e84975808d23f951ce3118c869827304c56248f187ba0ad4a4888f11529304e56e8b2916322aac6098a8e829b16d4206814d28e621261d887bd109151ce0a683b10f7a51cc5a38b1d16162cb470489a4a8e710341d79287029a0ec4a398b4316262c0459184a90aa249d4af18b40a91f03fc00e528b959e121c704928aa8e705341d887bd075e1034406873328e61bd4a478ad32bea2b42a47c40d075e05341d887bd101a1ccca3986f5250e1fcc4988abb15fa0f74a3fcb711d7d24c630d85511b2a215c4988ab68fe72ae46f283dd0fe508d6574855128c21bd430d82931e32263476c8e2510ae32d433d8323046a2a5aa39c61b15ba2ca49e38b07158a3a54191908c829b16dc0a65447863a3b145c38b07275233da0a6c49d02990d9eaa5944716262c045a48b2303e6154420d84a914ba28744ea94db1336257c1b354478c363b1437a8b1f161a41bc2439092943f2b2c1be8a1e83af511ca13954b03ae2be2a23d50f16c105361d7840d076205349ee92872bce51cca2353f7a7ee2d22a39cddb0fd645b44c393c720de311440b8ec529b54f665a38b0b165a38cc4d241d79d8a555a0a6c3af081a0ec4aac95e703ae0e7caac8ea7081a0ebc1d895e703ae0c3c2dd93d9029a1ed431f87e30b4e1844025845508a6523c897c2ef0461075e0eb81f32bde38ce5af873916cd07ce5a187391691075ea39954b2a7e261c6228ba116f657cc5b0414d8b760ec4af38ea7081a0c3c0eb87b7029a13ac2d793ef035206c4667811101e6030caad81f329a505362dd85b71d4e16cc0a68e33059244ba0ebcea7061e1eec3f185a70c22012c22a84530592523c9ea81d7046151ce5a38b1d1616269459641d783ae073cac481d50dba14d413682e70ef5511e5af8b47163a2c2c5b38b2d0e72269293dd27b157d50b62898730a25f511c8978152a7fb2ca458c800d151d05362d98a0b029a38cc16182c9089a0bcc21e4e33aabe1b74a2882bb1c654dd6102936925ca19ba0a3c12922c2051c9ba50b38f7a) (ReplayFast.packedGroup 6 0x434e39089fe902b1f0c40a4f3f8716434a28fc63f1e7d09562f0825489ef13dc28f52c7811e4b2219ec4f7067947be2b691ee83130f0ca8041638312058a957c333258d47460c491d0a32b11ac8ca405f8592017a953c04915e94a5e39d8b74a517186c8db47478e8e087c9e452759af219a2908cddb119543c676c8f4b95da2bc480c8ae4809316e4024445f9e962c3a024d5e70091075e419820304ee09cc18482308093075c094845f00920e5460887b721e247962db9314a1e343d41ac4ec195a22c545878b1f150657ac57d8a9f2b9e03fc25492a3104222fc3d694ea9bdf15646f7483383fa4792248c67506f110264198e708093117c0eb8129250e2f3c0248ae116a22c745968ac9152615441bf80ff08122d9c7e288bb18b236f2204d21124ea2d7a024c129179e4a1c0248491164a2c3c5698b2915762a141ee80d506fe0d2c4568c45171243c43de954517d610542044491809204a45e792870922222c76089bd148a2b645028ae315662b7453e8acf1fc703fc1bf87390aa23a44254801d190e176c6db83e307ca18943138911123252bc62c80831b913b060948bcf111615447608ac1159629ec83f8b7b13362adc6948e829d8304a45e7888b250e0f747f18ec107ba106c5db8fcb15153f8e1ee8bcf152a0dfc07f801d1619222e58a8b1f15722c64af58a830e72222c4a44fcd88363e5a760d2a7151d2e367f18b1e892301240948bcf250e1ef4aa291c7101a1f845f58415085a0dec248876b255e0044007944b002628ec5db898289231ccc5c68415250e12449f84b8d9d822b62248c3dd27fa2e340068a8b151a188c2484b8d971a2c52024c129179e4a1c9458d8f00922c3c5698abb165e2a1420d83dd01aa0dfc1a588ad171223142048d1917d604dc8f0404982524a2c5e792871f9a4a5c5228ad915a228149e08ab315b629f482d80d506fe03fc43488bb122204646bf8ff114be15fc82b8ee5043612a4024529782522f3c9458fcd250e3f8c94b8ac115160f74953c41b176d4a5e0948bcf25163f347f18551250e4a5c5618a7b20b603fc488857f09522ada94bc3dd0aa204a45e7841b176e2a34311905b0f6624e44518d19026e2a048f084a917d64a466f98a78976f03541bf8bb69fc74a1c58a89c914a2284455c95eb162e575454183dd12920dfc45d8e2919ae231c82d899b1fc630248678557100a06e413e85d90bb62dda7e6cfcd15c54a2e5e792870f7a55148e38bc10fc242b4008800f2896004c1bd92af266a28ec4c1948f12d549d63de95ed17d62d648d68aaea4231ef47ce90ad13ad3f2e39c8e4a88bf117c57b4d8f9f9643aa5ebc5a72421117e566812903ae363c22f927515ce2ba457c90450aa20ca45bd899b10ae18645eb527588be04a467e8acd2167012c8598af90836463e5778ae715d229fc5729385153542ce101839923ca09dc139830b04613f365a98b5b0c463f3267ec5a707361f9a22fc7bd2a8a20341798cfd08be10d26c7d18f21662b34a308af9208a363a859d18f03ae33f609487bd2a8a203417990b30c624b143338669285633f28c7d18f03ad43ae31887070cce19a4a1590eaa31f04a48c78ae8a4230e8c3f3518fa50e463c3da91e1117a4e3c9088acd15ce29fc5728ab528c203fc1bf801ca423169c3f383a3009a04b40d681a70e52054c3338017125d47863da85b31d4e50ac38e8666a31f4a1c3f087df06f6169c5668ae714fe2b9455a9461291d451631887070cce19a4a15820503fa4b52878d005165d3f2e31887070cce3b5e334942b040207dc96a4ea9a856199a4b2c83512c936560fe8bf29af350ac6b8d4dd19fb462436e47f39c322ba222fcf9d0f7a04a43f08bdf0ec234dc0c988b90b66141427886331dad075e0948c8f03ae2d1c58e8b5115c204a459685510fe633f4585845f27b133f65a3861b0f7a2034608873316164a1c64347f383ae2bda22fc32906cf154430d8d7084ab1f0411ac59b0b1a484494b41d7abce117c0eb8235167e2c8c58084a916862c4c2a88ad706520d9c93a95e1168108d622f825515b208d456842558fe62c5422f8b0304aa2d325e7c5a71f9524c619483dd06fe45123f9c61b03ae117c09487f30fce0e541d0928723c20d9c3de9545101a10b4a34852f1d511fce30d81290b4e478476286f51f9a1ef4406873318224a1c20687f312620f74a3f8d7883af2bb4573845f03ae2b6411ad27f2a962b4c3de928a83af2bbc573845f025208d42d381d6846b186c8f08ec51f9a1ef440687332521075e3f383a307362bcc0eb87bd101a1ccc11a4791a78e3b14837445f8252117c1bd92a7231e0e541cf83a1191e4a1c3c88ad716462afc5448b0101fe0f7400e4791a50e4c3c3c893c115662a6453e908d159d1e4630d8bcf15fa2aec3c88aa0979f186c2a889671196365449588ad11ce244449c92e9091233f44a5913918322f3c9bf8a9d21e22ada987cb2515822a9c54592771605463e0948c8f159a2bbc576845f26462ba430d92a7025215448c7839b250e232c49c8bcf15c9463e30d837b0252241c987918ea6eb1eac3d4870d0ef94c8e22f92a702522ba42d3918f0c360dec991930f9f9a106c987532386f6551420a930f86524ba62a8861b24114a9e58a8b1315ce0e541cf83a1250e2becac295e7161d117e09487e70b36169c025845f15b2)) (q (ReplayFast.packedGroup 6 0x41bc4d246ed970e2c7a2c0c0490bce178c2f283950bae160458a8b2524ca2d4c2a88bbd1bb6383a2c0c0490bca160402485e3029a17941ca85e70bae2e545978b2d16464cd43768bbd861a401c8f28454972b01242f285d70aa226947d3861b1602565460a8dca971b191c3d349a596922c3430d8d8e8b032c4c57d8b1f161e175c254861b139229446e5888b1c36266c2ab8d291c4a16046784583809217942eb8ac115762ae45658583134a41fc3fe899b1a52565455b49a5877e2ae455d8ac10092179c2eb950f295e4a1c56186231719160e02485e515962ae455d8ac1077e179c2eb8abf0b0641fc4d28ab68b07196c55c8abb0aa2543c5de8a7a877f2b3455a8b95077e2bbc91490b300923f2c5748af70bae54dc4cc8c91133634a471486270c4a27045048a4915e6160c0808b9b23b5160e3d685830cea4a8a914c0490bae3f2c5738fa715d143b635690a6a16701242f286a919fa42ca7e5c0490bca2be25cacaef15d251fc5ca4fbfa97e2bb25cacae7009217942eb8b949f4f15444454f439022548c4064f39840620cc754c27704e60b8c1184e278c6243b2707cad91f4e535a1d7c6a9072a30443d087b70e36389c394414d9ae6360c1d7814c9b1f0ca49804ca189522b925cac55115f2222e7d38dca881310243c88b1b169e2b7c2f385e30bca4a4c5b2804711162e5430d8623168a2d5c7a18b63191a3f2c5ae4c8d861a1c1c3ac87a2972b2cac5a785d70aa23e8448895951611222e57a87918812175c19f85e50f22222c5698ad915a22b8c30d862315ae2b6ca578add0e721ff44cd8d292b2a2b3a445c6190bca178c2f385d71942523c4458b5316a20f745ca8b4d056a32343f68f2d0dc21bd45a5955f167e50ac3568666991b48a44c34b95964a2c542eb8e0e9117523c3d78619067e186c311888b172a363c6d08ea9165a38cc58595951a52266c6464ea987ba0ad43568bcf2b763ce439c87fd133232443f686e11d52557a6d0c61b0f5a3efc5914d8f867e543c6d086a91b1e3ce26d0c04b067e2d1c5918b0115120f74aca891119ae3684a758aa4972b0cfca47888b0c4e18943d68b2f146a27b453a8b0d2b2a244462c80831729485e0d885a723f932862dc8ca09f7f2d0c7488b0099432bbc2eb85e515ce1eb430c85e3067e186c3118fbf15f254dc15a8aed13361ab4694921719422cb290bd5371332324419f82930dc2199ca15955f16aa2c9c7488b049f7f2bb43548d8f15e11e463c88b15164a2b642a8832312ce24ac5778fbf16a235cc6c18d6d167e2d2ca2c8b4c9f7f2c5459285511f7d383ea878e0f15153efe56c83dd0646259c4c387ee8f2310242eb879115a22b4c19f8acf09524a1c98f47918b721e4276dc3a50fcd1e4619184090bca179c2eb833f29a2222c3c8927916593286aca8b0a991b461c4024b8d8aa2216476d8881095240bc4b0c0ff15011e4619f85e70bc617942eb94d1111625843c88b8d191a2c8c356949c971b175c5e78b8d073e1f9c305804b191a4cd4184845319ca09d2646c3230aa23b6c25493a91f7e2c325c6c3dd06460cfc15a906f194252423c8c3230f2251824b0c3dd067e534444583232a1e2e34646855110b22204aca89610d522c02646c323165e2a146e58c8d247d25862a8885911963b6c440899909524b845868d8f12c12e361ee8323171a1abc90b8a85154257a457e52178646154476d921709522a025c6c64307ba0c8c19f8b8d150a2bf4025915b24a92e36191946a91172c7458f8b0f171a2e1ca3386ad179e222a5c6cb0f2a022c4c3548d8f179e2e32a80d5012a1f2f3c0d883a10b4e1abc02691fcaa03190c0258ec129d71abc8adc39f22b638e2a68cae715d215441918859110256545724bb986162ee2a57c6a91b1d3ce65ac83dd1e71523e6b98d831bb551fe30d8aeca8b34064581526f885a49ba953c00f00264a9a9fac00f002600444b552a78022260a93cd3f516152ee635787a2881301240948b4f254e49e4a2c8b5d15be186c5a286231e862d8c5ab861908123f2c5b2440995be10240d885bb1d4e45845dc95c7292a19a2204cb2b1636102454854598c362d143118b57067e363a5cacea70ac2423c1508b94a4f34a9c0249459168a36140248adf06462cac58d855116c6259c4c39278a8d71544a30c9672bb151660248adf025216e4a2c545f928a214aa2cc32316562c6c2a88b4f16c60f744b3898728b23c745ae545996362cac1b38b08a39b1c1c3aa88130dae50ac8e64fbf8e723efa9c2c6f903d62ffa0cac6e50329476e89091da976f0c845db531d86764e127acc7c726391fd63fa8f58a5c70ffc97154238c7a517a485c3271215205e3bf8816a4e71f149395377a6ee274a9fec5cd18d14b2e3b287bd101a179431b85ef101e066c672908324c20bac36f93d50a0e4b2a05ad075016936a60a88da8a40317649004d2d895a34b29f8d52b179d42a604c90a8a2ef008c8bb53bf897251aa9c2c7b929a14cce21395b29a270ccc6894139867204e296ec5b725b9333e0098ccea63b3a8499947f58fea4c725d5c6d117554bc603792f0a5db086c97652e380d64b8a871c33321c54dee0379510a64701bcae552e98ab6508a148c33905214b26311937aa4830c8c920490b8aaa242a382c76d0e09471e2f891c6938b0c3c4e248178ce6205a0efc62703bd) (ReplayFast.packedGroup 6 0x4d0426e8d01247e51b42a88db4a2930c147c84e4d8bce178c2eb95bd001e004499a93f524ca28ec00d93e312d934065e783a10362169c8fe86ad009931be1d09216975705ac22a46cd874234022d5c3bd0bce178c2eb85ad0b7216ac66786ed25be31bc7268bab07ae0ccc94d45ab9d4e0ef42dd85ab0bae1b3481dc631051e458436e4efd8b4e3bf435987de9b43169c6774c6f96a62cbc8378b0d16c22d246d5920f1d7d2eae3769537172a266c2a88ed924f60c8442b8da115dd286e58b8b4b2b2a2c12366cead2076549a1dec5b90d9a2eac1de86ed27ba376c9fb92df078a2e542a885b726061fac8b6898d130e0c7c7128c4528fa105498d83cd0d6639849dc8bcf12f2511c98743bd97561b342dc8c6f0b6e3a9c91f804d29a6286c91f83ad229210541de523f873e1ab41878201179e012c13b5149a6061edc3da931b28ee0f3415b89a3089a1f643344fe3ab12199c28380709df70e840d885a7025d31be5d586cd0b720eb45f5804d0b6e3f8c20a94d3077a286e1ca8f2924f10ef68a483bd14360f146378efa9fc73a9c2dd85b70d9a2fac02685b917560eb4aa1946d2292534c50d87ad20de0f6c1e28efb131a38946d288550aa22c5277dd3c70fd639f49748b169437452450d8efb078a36d45a68b030df6150c7664a1ba292286c77dcb5316b64e5c5654a1b9b6a2c9458a8b4d154e2b045818a8b16960df419080d501fe010c372895f1436046440383e507c6219c10b8ff7188a3c426dac3c51df60c846da8b0f278a321c57d4efba79a2adc53d8abb127e12a477d4db5864236d47f18b2916aa51cc5834fe3864246b459389dd144a29945828fe315194526564832116a22d9c5ac94050c46574a5d5c6cd0b722eac37692df0b6e3a9c98194b9247e10a42138ccf229218fcaea5149882a1bb4a5491490dc21ccc7b2940ca47f3a9ca5c8d412ba92e565ca8b24a2030c8491f4ca195162a3c7628a8897571b3426ec4dd0c6216ec7539161051e52a4a6185af28311b362dc86cd1942440437692df2bba1edc3da85b71d4e0a3c9ec8405087652a4ad98bab14154f663db87b52982476402f85af0db944062dc86cd19421ed43db910127b151b61029496a7b351b457b5101a20210ec96293d4a2031374aa194c129e24f644bd9571029245842d49100a7b313b4753805f298532862dc8ca127b157767df93f6abb31bd48fc55d5aab618f427685b7093a282c4f59483098550365a98b2f161a4a345a44fbf9f7e2bba650d40d0b723282ae9cb2d163a2c2cae7c551190d328657c8af715de395c6508ae89caf2bbc5798af11cae39f2a06c6310b763a9c8b094c3051e52a492884eb0b5e13b4ac39543010e1dea8c7c5a7231d1b362dc808d029e1b343da87b70b6616dc75391d9285606349f795890dda4b7cad993dd281956cea54828f00be0f4aac4c66d058e199aa06d40d0fd51b362dc86cd27b31bb496f86ed15d22b945798f7115d94b7e9ec8b508d9b562436692df2b9e10548c7814f011a1ab42db8ea7040256caae7c14f2a86043cae5c61103394b7eac484dd182a126496f95cb2b7730540a795432ae2021260ac08b011a3052366d5892b761b34ae5c415231d1b36aa186cd0f760ccc00555bb8d5a1f7aad9c5b3117213c4319866cab5316dc73d55898b4e02340d392ea9d6b0e8c1334d8796c22d2475a8d86aac74a9c96993f5268254bc51d9265276a532aab0cb610dea2d2294fcac115962b2494f8abeaab30dfc5d352a195622d246c3837d03d20c849504e579cae374aaabc9dd144a2994413554b93aa287452e8826aa7f00fc01d8592aa772b241908ac9247a2a4aa9ccb5120f22d1a928c63524a14a6e94d83d2aa671eac3d082e7062d54ae3d8908c99b72c745a38b0b090e336aa92c6eb1585438619c90e0992f325c2b5552381aa0472a35c5890b1a027ca355511946e2bc2a80cfc5159953aea47899aa9c71ab41cc8f38a9a30c845d35285a50a16caa1ed43d1ba552fe5778ab515364a9457854af840219c2a4dc04301aa201aa48c17101e5523e458948aa8ff17145d8872311d951ae82685b2a8c30b141074e4d9c9a54da209c2c908255166164942ca753144424e50ffa1fe1fba9c9ce610799401e3de9006a63f0cb440f45bd866618fc14b8e0f27261d5c008814f07a616f48f34e0f8eb20a549c94d8f9c1e363c9314e0f80d200449ef8e0ea603398410482c50bed1bb63768b14a4bb1b8492e52e180d608145fa52798666479c8f4835b040a248c68944dd8c621c4427294dd2abe526c26e85b302a2558292ac6ad07324bba914c33323ce47a41ad820501ce01c2859c66f028619a2803d58f215a3ba499a4dbfa25a0a6a255c4ab1b7d3f2e0808a5e9f4f1aa47134ee98bf6386e2198810934b1ef4ac790ad134a4a9c2fd8f9c8e0b10cc70740698e0a0cec0a880689c1f053cab88d8f811617ec7748c1589da198a382c76d052a1c1431e84ed0dbd26962189524911713acad49562875f01242f385e3072a179435487e7228a182c30483af061a114c17987a8875f1df421e83ae8b0301242f385e3029a0e542f285d70b02333c4458b15164a2d4c59f8b51169a154437a94d7133626646948c911c161fb454583d703621154172844e911705344d2888b172b0c74591488b8dda15446d0888a970f040ca7149a5965e))) (q (q (ReplayFast.packedGroup 6 0x68c14e814d239e16ac0778cdb15f2104c21d818d032e053c0468415009a15343cc85bb1d4e183c3698e7b15ca2b9c57680f1090e04b49dd930f13365442369c28f0db21ed4a1187e3018a0dec5738ae515da2ba454d8ab50aa2318a209c14d239e0a740d185ab075a104c399836719b6498c3ab8ae515ce2bb42438eb1125624cc6028c651c322152209c14d239e0a740d183ad19b62be43698413062e0b0c16085a9056e0c7c68a83d115ca2b9cab68bdc8827104c29f854b29964cd49fa92a724ca430c30d84871ae70c849c44413875a336c3d386e123a62b945739159082613041e683d1063e2f766ed85af24c648bc24f87db27623ac4243892b212630141ed85511be62c92260cf2717ba006400884c1245d1b4e14e85ab15f22b9457395bb029e3a9c896831f1bb62bbc57887432b9e2ba22d5c5e30617179c93140ef8346053418580ef087602340a785ab0efa30542de80850b6e3a9c8f394b88b570ccc99e854d23ce0f4c94e82bd1d4d03be0a6830b19fa0ccc0d1829d239e550c2d485ab06ce498c5d7875722b23a9c07793228b570ccc28687a323ce53c43979159058e551a185c1a3029a16ac76d83a50fc21edc185843b011a053c2d98ea70c1e4cf49ba877d0da60b041e94bb9965a2c745a38b0b15922abc93b8a928fb72b9c5778ae915ca4a34576477b947654bca65933527ea4a9c93b90c28b57068c026814d239e0a741d685a70fce1f7c66d830b082a10ec04681a7032e04b42db85bb1d4e03c473d94b90c8e0f5c16087a30e660d8c3ed430b8f6e0c2c2d4c317056e0b041e6430b8f6e0c2c1b39263175e3a9c02f946e86cf0234add877c86174cf4286854b2ace47620d1c14d0d5e2f5c02581a30bc6179c931830b06ce0e643f382750c120bc43d44367829a1abc5eb81a30bc6179c931830b00960a742d484050f5214fc5738ae90aa21dec5778ae506ce2bb22d4c30b0bce178c35791cf0b561f7c30487a90f5640a42d4827106720b1c10645ab86161abc3db85a9177214342d587b722660f5414a9158834705343578bd70096068c1858db5073235cc13b4db5829a068c185808b0d5e2f5c0258db5080a4e447808bb89b6b05340d1830b0116023c3578bd700960a748e78db50fbe1f841bd8e4d1d7240a4780c2711d830b1c7534eb98c1e1ea2726c30b0116023c3578bd700962ee43ac90290b5209c418f81db1c993ab676f940c9c9b376c5748ae70aa2259c456948a9b6b0c2c35787b70b522ee428691d90b57052403884131f5d16a6045808f05da40a41ea83cd04e205242d441a3829a1abc5eb81a306660e643f385ab0876550c7808d7383fe3a9a2d5c08d1d4e183c1889374834705343578bd70096473c0d1843b24c616ec7538311175e0af4163841304e23ae41e641a3829a1abc04681a30efa16ac3078d5b8f421ea41618ea68b57053c35791cf0fbe16ec75387b706221e8c15e841307a5068e0a691d3029a068c20a814f011a1abc5eb804b053a356c3db8ea706220a3c9ba87a307a614fc3078733058a1f9c138837b042216ac3edc7db159516ae5738ae90aa253442d54d5b829a1abc3ef88bd06223a9a45ec60f0f551dee19085ab94f62adc5608abf01fe12a424391088347053c3578bd7239e550c087819d034644cc30887de853b053435485ab0bc6179c3bd829d24c622f46ad840505ca0bac66487a30e3a4af26adcd730292248c394932300e215346ad8cc89ae70ccc65b83d523ce0b8466448bd8bce1aa41d28edb0fc2182445e8405199f0b943d4429d8ef616ac2f385e30bae053435485a719fa1f7c875829d117a101417286050f51286e00c8fe8917b1edc3da91cf117a05245fa85a9249122f62dd91328ef716ac2f385e3143605322d5c14d0d5216ac3bd808f0876550c66788bd0b6e16ec753872928da2ebc1d282b7058246443f04ccf8d5216ec753872906222eba3bdc14d0b561dec50d8ccf0b6e16ec7538e7b28d9333e45e86a9239e0e949318edb0fc21ed43db91e102921ca45fa85a913460f343079342917b013435491cf0b4e33f43ef87b50f6e47840a4938f117a2fd409685a913460f34202843b05ca184c3d44a1b8d522f5c0259263061633242dd830b0d521ca40388bb9040240a4138477b9f4e1c1cad8892e8b571aa4046808b029e47843ef85ab0efa16ec30787290f4116ae7d38c15125d0a76953829d26810ef62368498853b004c0078011266a4fd49328fd512d905363e583bd0f220efc26e829d0b0205342c1cad715b22b8c56e8ec515c10a763e58791077e13741ca80490bce178c2eb8d731a02012c79494e31d82160c75683c51c9a4f9414e85ab05ee113420a8805133634a471288550aa2286c70594fb0ee73b4c53c45ab9d5a16ac5948b270dca560a2d5cead078a15448b58ba3133626746948e9d2a3a286a14ecec11d5a0f143b9822d07ae0ff414e85ab05ee0bd420a8805133626646948e25192221542a88a1b1e5a45aa2d5cead0b562c945948b270dca46322d5cead078a15448b58ba31e32266c3728d291435160e31885830b561dec17293d508aa06bc8b0477b8c62113c22681af05ce0b848b086d88b5710f43bd8a2b0899160e318931507fa139438892d489bb160c55943bd875a0ef42f185e70b56181c2db85b90b763a9c8a48ccf001e499c99a92a724ca) (ReplayFast.packedGroup 6 0x262634b90290d210f1e35387bf097a26241e34bfd86662f9a5eec5350a621a4229cc6930a721a5a4d2d31d0f750f1e25e803d0d2d012623885e5009216e43de880d0e665514219843104aa0f1c5ee89a5215a34dc80393f527be004ca65800f24ca499cae4896c97bb11c42f280490b720f1c3de954522f209542f2880d0e66565c3b593dd0fb52f5e1cd8bfc878f11c42f280492a8a1ef48bc880d2b2e14d41d7c5b302a20f1c1d787ba977b14ac30b4a038b6e21423ccc6af17ad1e46399836288e303bc3e085e10b3611c466e946a88e303bc2f080490f221f042f0859b0b1a212c3ef87e3013e1aa43578ea70b66504ca3581230c2e152c3cc879f08e256bc3dd479181de178402485b90f22104a42acb611d7e2d223c8c5e10b72212c24f809f0b763a9c81d8af71cae2be23c7c92307a51b4e6508a928d9b063430b45f7880a333c21d45818c461b1a26ec21b174d130e94d85f70672021a209d5b715f10efe7df8af8877b524494d43af8c6618d404443678bce56ea0d1c33b1a11053610d8739174d03be3e5814d01de1e4402483bf09ba175c2f185e7072a0ebc2c08ad315b22b445718acf25a62b5c30d8bbd275a3f4a077c14d01de0d9c199897907d60e541ad83bd0826012c49183d31cc21abc0d14413979e1b34357804c877b43d44bc436781de05348e783ad06ce10542148427077a16ac0268cdb17ba1dec70784130eae474c6b944139bb6379426195db19a22c9c9348a8c877b1aa4680804b03460ef414e921d175d0ef69538a3b266a4fd493290c32a5e03fc06a837f00860c8410d880686cf05348e780ef06ce022ca8783bd0b562ee470784130e661d646ed8de50987376c67b8e51261e3ac44958c0513422152209c14d01de0d9c1de85ab011e022ca8791cf1c1e2ee4261830d0f1e104c6ed8a030dc23794369844d06f636d46688c971cf6084413c82f499a34ec43a1930e8da71b841eb86d2992f33dc6ed8cd11ca24c3c64b8eb08da7376c3698de596a62cbc5868acb09524a82369c6d3122933465a58b27251a2d02501c30d0f4e1534260478f861a14343d484c18c263e421dec30d0d520ef466482ed26063e441e681af0f6e1ca466887de86cf05348e780ef075a13043998a030b56013466d8bdd0b7a0d9c3bd87571bca1e3c3ca85b72606114422681af06f601c46da8eb904f2383c73d8eac9c1f2ae41908e0e9cf7376c3698cf7128e39ec3634eb9ab324dea73dcddb0dd639465918b3f157e1544726c321190d37960a691cf098203bc50185ab009a2f742de83670ef61d5c6ed83ad19b61ccc14e8baf0dc2017c226837b1b6a37944a386c704f20f343db92dd0fbd37966ed8e251c9a3794a0686d38da633da726cb2316022cfca748aa49b6b39445a04cf79b6a2ada501c6a9179e012c0d190eb0efa0a746648baf2606222e7b18728898305348e780ef077a16ac0268a031116376c5ee85bd2a86043c792877b1ae61b843cd9159098216dc98183cd089a0c7c19c837b01123c2c917840d093e383c67b92a09c1f2c3c58a8afb2b0a2c4a67bcddb1b6a33dc5918b3f2bae573a67bd30f1ca21d0c67b4db596062c1458092a5153935ce2a589ff1d4d2f769f885e718dd222e2d5804d0b6e4c0c42886cd0f7216f444595bb0ef5280e1de85ab179e16f4aa1810f1e4a1dec18bc54b062d16f62f185e70ef516ae357915b17ae012a1dec6a9179e012c0d183170a9a4c0c90e87a3077a0c4c4d1820706720f321dec6a91dde0ef433443178f520a761898ea683470e7c90f8e3881df03bc18b833303460bb417983cd045b16dc8f341a3829a0a740d1831701de08b420a82e505d616ac2de8a030a9a1e648f392bd2786076c57c8ddb15da2b9457394171801280e0a691cf01de0c5c14e81a3045a0bac2de934322b20bac199805f0bee3b04aa345bd9c1e16f42db863d23ce17dc04345ab8a1a1e8c8f392bd0bee01ac501422d8b56479c2a6822c8b570ccc65b83cd029205447309546862f03bc0d1814d239e0a741d683170e661d6466d8ae515ce2bb45748aef2ada4a322d4c3d70a133d1c4004413852a16dc28494652b0e054420945098e16191c24e81492702104a18bc0ef0346053414e83170a120bac57c85ab0f3216a429f86d90c322b9c5728aed090e2bbc5748d73156916ae57c85ab26851426077808f0986068c0a6829d2a8608b428484130b522be2369ced91c4a3ac49dc422d9d4e0a1c18387a705ea017c116431781de068c026814d053a2be418b82e50f4616ae8e985a995ce52fc5764317862e022caa181130b76184c30780f1025a3b6a116cf510459104e7c089eb010d0c5e3d483071d4d03be0d1829d029a16ac077841306660c5c2d4843b2a8616dc2dd91e72726525a2d4c78f02860234261877d0b7a16dc4f591e7010a52e47534317829a0a740d184130b5603bc18b854d0a96498c8f38333029e0f4c2dd8ea71cc20a3c73d9546862f0ccc18b86d30876550c2d487a70b6e16ec7538a03858e525a369c333011a1b4c0c686170b6e16ec75385a70fba39eca4b81f92b851b4e0a7833314050c5e2de85b723a6479ca7887a72b6210ec18b94b90109104e0a685ab01de104c3698793087602340c6877d0c2e30542dd85a70fae03cc8708da901091b4e2098415034616ac21d818d0da6463c30b46d3875a)) (q (ReplayFast.packedGroup 6 0x18bc07987bf0bc21f7c2d381a31dfe304426185bc834701243df80f302221a8c64b85e30bee0ef400781a305c235da1dec0490b62019a088c5c30092019c317863b0f7203cc2eb85e10bc622bc0268c6f02221fd40a89301001e030c4bc83bc8feb18bc31d86392096006c4c2898312d6249c4a985511c16483c80c45c381e6178c02480670f7216c40a8800f253603cc02480670c5e18dc2eb83d70b724f7453545b18c7618e44bd45ad887636a2033c0670bce03ca29bc08b010a0cec6d4418997d20042033c1890092019c35187bf01e60ebc26180111bc9130e3af830d1aee14343068f9080cf03cc2f3818900ce03cc0248bfd1b061efc2f085e30a6e1a9c34f84c3009a31bc3bd45378bc63ac44c48ccf0bc6395c6f24067831203cc02487bf0b621fd421385ad286256fc2e1853700ce0eba2d8c0491ca201242d886a70d3e2ff41058727031203cc3df85e32862566c75349a5a0de34022d8c0490f7e03cc1d78eb1286234dc0c485b108a2182c3ef45b1a282062607980490f7e062435183af0b622fa42f380108b6301240c480f30bce1efc35183af1d6216c473d800f12e6068a2d8c7bf0d460ebc009875f1a6e325c3d443af8a6e14ec34841898b720622185c511295906260248e5100920ebc34f818901e6269418584c39c5e1da414a86df0b6213b4a2c84c2934b03cc02483af0d3e1a9c5fe85d715da2b9c57c89a5208529ae57b8a6b0fd936a66df83d4875f01245fe818901e61efc2f389891d62379472b89731b52068c01f87bb08d20c7c7f4866d03b6175c75c85a7075e1f8275cc2671d6a0ebe1bd83ae9caf1da414a86df034613b401f4de58bce56f40078e7a9b534f7407985d714d64ac269bc2e705c61a4a64bc6090fbd29ae4c689871db231148218b1f16c22d6c5a49019161925ce17482ed0d250ebe57c94eb2085062607980490f7e023cac085370a761a443538a6a81e701243df81890c7218ec31b862f01e61a8c3ef859b0b4e0ebc77f8c1112e656a404380850ef525ce3ae8316875f18dc31d8639075e34da079c5b90092062431b862f0c7618e43dc87bf192e22bc07995a91bca021c042801b12e6260c49393351ee24fd2079c049011a0f0c0448151260216ec4bc804d29a603ccafc4c978092062431b863b0c72325c69bd5a912f5325e02481890c7618e41d7c08d011e022421d9542831301240c483af0d461d742a58d5a94272cbc56589491529269682395b8875f395c1d747f3992e2c621e5c48715fa36f454043c38976212a1d7c04903120f2c04785b90f7e0f0c1d7869f0e4e050c5bc957b02a216cc29a8eb8875f023c02487bf0a722f742d985b71d4e05449818089096e11d424e83af247e48121e1c04903120f2c2dc87bf07861a7c393814316f2269233ec48703d22a721e1c5b90092062404787bf0a722f742d985b71d4e054404483c3096e11d411587bf08ee08443dd8ec1063e2bdc025849d040219a437082c30fd609dc4c6837b1dc238a43f9867d161d0f2e3b395a0831301243df81890d460f2c509801917d2004467bc14f2509284e024818907961a8c3df95a91cf63a9c2db8a1326060c4c67b80130852359c7924a1380921efc0c486a3079656a473d8ea719ee198c2378a1299ef1a8c3df83070bea35da509c0490f7e062435183cb2b520f0c34889890d2e1ccc3af814f04221eec18f922d0fc21f7c3cc837b0c22043c0ce8415174e2be22fac60f0fbd0f2e3a983679d4e0a1e147870d0db1062672b818884d3486c69b41898b720d9c02481890d3e1c9c35387bf17fa082c1438ea72b360fb4a18814f04d10f0e9a5884a850f16e4024836703121a9c34f8bfd04161c9c9ee83c31d7e2bdc13483cb1d4e0b2c17b8af30fd6263c74e898d1db21e142a795b515ce121c5098b0c84d31efcad4957b0d4e1a7c5fe820b0b721c9c2d9846f1d4e09a414393c307a10f0e2dc804917fa0d9c34f93dd0d4e0f5c75f83c30b66135c57b87ef131a263c76c894519ee17d20c4c3670b7201243df8cdb17fa56a401f846908de16dc75386630b66022c7588da92b121c9c0c4959b26064c6c10541898b721c9c9ee80490f7e1a4c1738ea7050e2ff40c483cd05960c7c0ed820b1d82012c13a837b15ee1faca47898c9d830e8c5fd418980921efc04581889b530a1c0458bfd0f7e0b8c1138fe90e4e082c165818983121eea67bc54f2b6a2b9c2438b0d182b2c1c509c7371609153e81f8b4886cf395c0248cf70d3e1a9c2dc87bf0b6e3a9c5fe854f00d60d9c6d480f1142630543b48689267e212c77d877a9b5352e4007805f1c5d3056509876924c5284e50984ed14150d9e753806b00922ff40458c1506ce02146d4818d01e6169c30b4cf78b7201243df85b71d4e3b04758954319ee39ec38984ed00261da45054ec180921efc60a8f5701093afe5f380489763121c30e8db28b870ce42e18bb107f60a2c1e94eb98a62019a758c98919ca244c3494ead85e61de2040c6c501021ffa73dc03d007e1a5a5bcc4b716f1395e19c93ab00911fd645787f49ca30ce49d54e0f80260044a9f4de58c7218eca9f4d37a0922c12684c321157d340658f8b0d15962ac454a908d169133deaa195bb1c5e004c008803f1941336e34b869105e21de2668c7bf0d4e089c34b4ccf9f021da40084ca1a6923d1264bc737162d) (q (ReplayFast.packedGroup 6 0x204420a8641238e4b4c7c1801124ca0ca46f286231bf6515c1bd8c732a5d19062a88acd0c822bba377c1110f861bbc45cd335238e2ba2377c5b502221f0c15c85e510222f1c406875b04d61bbc8e392808ddf498c57993891b822dacac988b918b50ae695391c715cd09ae08885e51dd209ac3e28cc118723a5a135cee9022217942da826b12da2bc4215919d1022204caa187b51d4e0fb41e690dd051611dca41429b87d6296c14d83cc84d704445e38d9b231e17941358d5b15e610ac8ce88110dde16dc753930328ee0f3415c938e84d735442f281111dd2498c21588110f6a2f1c2da918f0026366c0078011003609ac64893210fd6532c37086670b6e12626adc26b1ab546b637886f31085463e77485e50f8617e49cd881092db004c007801112d9428e19191a30696033c851515f8df61faa5e3c1110bca2f1c3e28cc11d2e476461cce0f1227244c29a94ab187216cc2ce904c978f16e42da8bc7263604442dc8bc722be09ac77492671ab7152c3b08d5a9dd31794219814f262e3ba28afcbc70b6a2c7459685510bca2bdc3e6842b18ee46744bb88111026550c9338c590f6a16dc753855f260611dc1e6828b29052f1e2f287c30bf2457c408422da2820f32088c5e5272242b42da8111045a2f1c58d8b5716562d3c2048adf0aa2188c563832912ce261c8c7927716b9463e19491ad1e5a2ab41eb8af506120e44216844ca15b33041798e96978f16d42f2822d272242b48798bc1178d0db62a8862312ee25f44ba905b179a34941948acf09520db462450ad822208b42da85e527220b34879842d10261ccc8568b1713ba28945328adb164e2d2c19485510f9a25dc4be8975170e324446388cb179a2e24692912123b6189c44e91b10506106495a50ad9b360442479c6e5250e23cc6a88c9120b63cb42a893c107ba2aea479cad1157224848cc422d8b6a04442f29391086220444098cc10f6e1d8c17683cd07ae23cc58d8b5716562d745a785511e5a188c4c38967064208b456348f382221794218881305da20443db83cd07ae1d8c3f487cd12ee32443f686e127ba4e3c8c78ea6822317949c881110b722d8c8568b510bca16d495588f2a7231f0c3b8880c822317942188813198216e45b185e502221d8c9f0536b8c5e4daa879cae915ce2bbc2a890f2a71f1ed4859518f858a463a9c4c55128922bc49878aec9497069452553818d4e38129bad4792a8d4dce23784bca503004c0088153801e4a14940800f02a613c2477cae915e22f0c30e88eea69322042bf533f8e3a1e92791cb1d1e462c62960c62f0d3a1a428ecc197032614c461c4e0f801e383a14cc4eb0f6a4dcc36f91d9002a0a628d8c32911a612ac6f792c11736087c20b810106f12e0e8d88b82a6572ba45778ae70aa22bb4566928b86524a2a0e9c1d30455313e18a8391189e4c764198230a1f316d487c531b91e62d42987c61d236d4c061c08abaa5bf0e0456252a18cce56249cc4ffd908618a47fe487787024a821ecc8431b92207c96081011fe104f65cd881f1b9221dc13d83d9027a0ee296ec63b13e90a6e15c829aa5b7080c1cb835893b700dc01989db14294b067728b9b0202415a95ec037006626bc50a522fa66a003c009801125a6532c8618551245e25b293cd27915b54ac631d82250a714a962438d56a5430c846fd529d9612121c5a2527b8c5e4b0293ccacf20322b5a377c6ef168549de5e08af491e72d6431188f2a4932fd4100807086db0db433f50f3959a2bc4320c7cd0c4619025e3cadd0f9a2d545a686230b6a2f1c4bb502f8d3e18bc4c44b878aa225dc4ba88cb1a4a189c8798b87205d05b6226845326064c54164816d082148fe5e38adca45f18748d1522d961e2c6457d8c4b1629487e08d8a38a43b22ec52f45318a6216ca90bca41229628f2907c42b233a21428fecb4719ea2d428f0cb2d15262b241c695a2a3b302342759280a3ab2d44560919915b1474e1c0838714f5473e100826e8a6314c4237928482a701b4270808502a547260fe91d4a31f10c47d7518d8f6a20428bccb5f158a0f7456e4f519ea22b628b5cb590c3a2d1a8adc6390c76021a8a4cac3158a3cb45645133885a1db440951098e0a4a4a679cb0b165a33cc5a350eb969a2b0456c94cd167d42b65e08af6a08f081481150438c6256227abcf571699401e18881ff04ed39ce7398c089fab18d40fd86689fa703a41b049f393e61f327abcac116a20e04a774f5195820f745a84f478c7218ec0424f279bc62b6a785c63916f2004a75bc1a51d6d3c065ab8b450dd62d8a77dc22726b13ae696d84f1250a01b493e4e578666510c1f982b907a539462378d269c6f1d6c5ef4de5801e004c01c4dbf8c360c846f981e91c6d360e070856e999f16843ef4473886a202c0c985b308e64a12535caef14fe2ba45728953153517e62fc8ce8930b10b4982497b92a612a43d68db692d7249c30d89538952086c1c180ff240637ca2fdc5fb085e3e7240ac33717cd1fd63b491c88bef2fcc7f4820700de12622e1cbdd08de2622185c0490616050a2ded32b13e916c63b486de898700fc01e80871cf61a5431b8778877b3e1c56e40f381e6019c2159544834710c4982411188622052079c06700921794aa28ce92b2d019e02480f300ce18e431d86370222053c0cd85368223012408886a300ce) (ReplayFast.packedGroup 6 0x19643bb85b5022244cc094875529e62034a94842b0f6a47345c141298bca44cc32c87770b6a2c645948b4d053a1c148e3842f03522b743da87b7065216dc753822f02765254562938f0702195c5a14111803a02d42f28659022204a45798755101a1ed4248cea706cf1c3451387a285731ed41b3413b85860b2422840b5803a16d42dc85e50cb21ddc37781290d7620c405a82b90f6a1edc2db9133117212443998809122604ec75382a1045e275c3e692bd250e05dc39986bb12ee25f464888c71d3a2f347db8a31139a4c0455d91db11a60f7485b8f2f10e6227484894f694631ccc4be8e9d1f6e25d46928b89179a25dc6488c5902ee32b48d891da93af1dfc56083810f9e275c4bb422f8bca3a9c0d491330cb216d498a8451089e0c3c15f82b70586546c1c9822f1732537c491819c93af335c64891d5158239cc875413b8026003c0089265266a236c46a802f0aa20ca43e6897712fa25d464888c711962f345c48d252242476c8af86250c4e22745cd91b100f2106409d4913803a16d42dc82b9092220242f286590dde1ddc05a91330b6e4a9c0d489d70f9e32f44c6891293af0deca7f8920922700742da82b90bca196437781291d4e20c445c87b51ce21fac72f8ab90dc22c4c479c2050cd1124641888b90bca16d432c86ef0b721ddc05a9133102654a420a944f254e003c0089265266a236c46a802f0aa20ca43e6897712ea32444658b8923b618943138b9b020212444d748b98bca16d432c86ef0b721ddc05a913310622b444de8a05148a2b4c9e08ad90f9a25dc4be897518b232445e68b891a4a4b4c0bb842f035254a47538733054212ac469949f11720dec7f7830f08a522e61358dc907b20cb45cd42b98b6a179432c86ef0b721ddc05a88310d762034408926f1172471c3998415289e0ae42a892d3001e004493287cd11b62354017832912ee25f44ba89671922231c5e68b891a4a1894313912123b6457c44e91b1173601e409dc13b05060eda418c5e50cb21ddc37781290b7216d458e8b5115c22cb457b89d710261ccc3b685b724ce05dc0d48ea710620deca3d483185421f344be8bcd11a612ac4ba8d25171225dc66b8c590652154451889e914e209ac1ec902b1a722b2423b9315208611445a3830f0c36369455747778bca1f1466090ad20a51bbe08885b7241d19663e1883089cf13ac3b585e517e23a9c2d992a929250a760098e3e84d7469c1359102816b2bdc5748acd14922b9c50489c115de154419487cd12ee25d44c08c9111962e24692912123b6457c3128627173604044d780b520ae1962135c4ff18d908b635090a6822301a46c7401d8bca007408885f9045a2d743b0881304d604a418b941084d71794088801d045a2d743b0881308562bd2116c111011a17941168cc112263a5a116c5b5003a2c6c5958551022217e45ab85b916c61b945a78623045a4a2456f422d803a04442fc8b570b722d8c3728b4f0e6a2bd4215919d045a09e473e8be30b01075e4ad878c8223007408885e52526075c8ec8cc083af007408892931dd22b7c19485b516ae2c6c595855103ae2d3c204862320b62b1c49c826b15ea571c0d495291a461ccc6d28aac84d70074088929303ae31dc57a41d7803a044494987c3238e2bd200ec5e504d600740eb8ec71d2d075e13585e5003a17e40948515178e16d40eb8b17164e2b6c5a5829d09ce0ca42a88a65144a27745aa87cd12ee25d44c08c9111962e248ed912122be18943138b9b020226bc05a86598cea4dfc1bc41d784d6179400e85f902521bbc27381d70bca1bbc00e85f9164a188c2da826b02522f1c0888b29279e23cc5b48aa107221962377cae903af09ac2f2801d0bf204a414e81d709cf1d8418b41d782222f1c2da826b003a0a742fc81d709ce154431185e502521bbc1bd83810eee19647f78d8b251119663f48ea70cb20c3c98e91ce8eef23cc56246ef8c4616d43e88977242648fa273c5b52ae5075e2f281290b6e1fa42da8b1515b22d342a883291eae3704987837b070a0e1c59f8aa7151620cca3881d701be039c2738038853b09ac00e85f90b6a43ca00ec1110bca00743e28cc123b2383a00ecbc704d6044414e8b2712da2bc48e3842f035254a43e18777003a0dec1c28453062a2aa200ec96d15e2471c3e18b4b2a521ccc00e8aa904361f4c4be8bcd2ba100764b691c70f8654a43bb81a9085e2b6c19485b5162e0c546918a4b22322b0c54680ff003a2c1214ec1110dde0a7499a8b2515d2188c2178c77035254a43998b6b189e2a849b78da4989f4cd40d4842f0b6a2c3c18a8d231496114455d8a8507ae55725b5d301070a348c550429d84d61bbc088829d178d296e53e9101156519062dd8ea706db08045fa429d8b6a1794094864118721ed452d8b6b085e31dc0d4836d189e188ca26837b053a114a627cc39035231dc2178c4f06f60e142298315154d313e3f48c39085e31dc0d4836d065215442f281290fa237ec4bb89751bb6324466b8c4f154e31cc6a8d2e11d4d31ce5108a6113b21fa48ea8ac11ea21bc479790a2989f0c546278a4b15823d448808a8a86db2b641b6837b195e3fba1b6c36d0fa130e62f2928096d7179409485b515a24a9c63b87cd0b6a2c549e28977141e4c8454f8b13189e43e252dcacd15ce2bbc194855129f9190640682b90eee))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff24c0d33512ea2e241178c4512da0c844bb825513020e043db800f0022004c46d88d5005e37443158f2716ea206c0808dd51f8a105448b8da9026e242c70e4f27988a24f26e8c255119637445ba84211fe215d440242558aae09526e8c8d711ba232c6e88559037e206a5ddc7c724ca0fac1e687b50026003c39987390e860a744b68f2717765302793cb7d07d605548e8806d02ca346c27794431cc21c1c36b4bd382022f4c340867f0e7a4042774c1750ba900ee0848107031200ea76fc7c70b0e06644c44ce18f823382743c7bf0c5e3eec71fd2d90d2d38de3d8838d069538563db87b507224bba628c40118a137763e08bcf03624fc4637808d27dd35de0b781b29ab7017c0ba863d0a1e11aca2d80709aa7125402f866e9a97296400e8a749a0306640994915a136245264bcde517fb00746c74bdf84fa0eca5d8caff090e2cc25c0c63b1e8e456c04492f8902b007457543578c7211a48b240c3a6ee030a177c0c51761030e3df86a31c0a030c00c863922ca11bc17787530d2608ac4b986de85df1efc3518c711c0a030c00c863905de1f7c2d0881506ae2ff474342ef8d461efc3ad869304560bbc6958c9710252076837801d17cd0d5e35187bf0fbe1684608835701e633f46388ae7102a1fe473987e106f616b66ee8acc86af20543518cfd0f7e31c470287df0b42030c00c863922ca127c6088be716222cc457f835712222ba421acdb7150d0d5e243835198b24dc2061c6a30f7e38146388c11086a030c1a8863b24950d463df86a3102a38146088c710fbe10d406187e106ae0d441048b81058e22f2202c3d3079a064c2024435897a4c9c0478d0081871a8c3df87df0b4238146388cfd102a30448068d4b22ca1ee49bb843501e620745ef875f1aa636a42d68197010a356c0614d5392460d7c02f8d5297bf1a5411582e305de0ba4286959e903b1a8c3ad958f04561a5221ac7bf0d464ddc608881d0eb62f7c40786950be20bbc21a481d8f7e1a8c7028d4b22ca1ee430c900d0fc20dec3ef85a118e233f440a8c11103a0f5c1af80c51aee2b9c7398ddd95d2154405a4d7795ae2b3c5688ae115b64f043758ddc903b205435187bf0fbe16848068d7715ae2b3c5688ae115b638dc3758487103935de40a87bf0d4631c470287df0b4240346088e8719fa1f841bd8e3f026e459430c8e151dbe1a54115808f05c635dc64b928517cd3b7e3ae875f15ce154441893350bce4a1270ace7306521ecc42b88c31336385410886950e665462743c11120de2d6c5718b491bca0ca49c54e3f9ce638fc10886950d2e1ccc30c8e87022241bc5718b491bca4f42743ce871d8f2664a8c4e879922231c78a8e369ce74e8c5664e3f9c2a22ec64888c721be38de56b8f2715c138567c3947506ed356e0628d8f1ab5379676f8b669b1f2cc459d86eb1669362e5198b209b072c2c2438b469ab72f9c5d8cb3116222cd45d88afe9aa70d7ca2183f30a9a54ca6a5c3352755205635187bf0c5e205400c81fd0fbe16845f94d018eba4cf25f3c8311621205640a862f0d461efc70287e11a0211a46b7835117cd34ae69b8d769a0318bc81b92c098ef1efc960875d205d2056351862f0f7e205473d4c738bda166c2c64c578d5e315a49dc0ed127602348204c4f8436129c39d8680987f17847af4bf7a98a01c2076c5970f8238545fb40b78f8215bc07680b7002e2fdca90858e8ba72a541bf8321067e22c444a8ed915620ea40f48dad06920d3458f80c702c230fc5b08e9303d229d451a89ed0ba62d9c1f186f5161a405c32784851fad30fe5868ce3008634ac5a94b978b4a360a37bcb971a95028637b80a097c71efc5e34b97972e2c7c5a4833f1db22f8c57c8b530b561a8c5588bcf03d2418c6804b9782222c7c5a48ee11db229d451a89ed16c230fc5b38df90dea193432a87ad0c42187c0f58b970ac530fe76c8b1f169240645ad8c39994e2be25f8c71713a52f8e3398bc780922cf25cacb531727086c52f4b838946129c5bb4b6b8fee0fe44e947039d920c943818a4b8c56232a518c54f174113c65ee84f0944f2c7c837856293af1ee423a49138f9a30fc67848ef96762ccc59888b99d8a2cda44ec9c500e121ce00e8046906315445904809a62a23d40384777a62a4d7c0384705972a2cba377c017022519661c68327249d14be297853b0c2d02ae05581611725195e075839b0b4a05bc09a45fb8b9a00222fcc58d0212383a2f2c0f31679139e0248ad488e71edc11ac5eb0469102656f9241158d0a66317890e82f705ec87442558c52232a117c4231aa504a600e8af882232c7c7438b4880d34a7458d401d80d200742f285b5009217e49c892cb01e617ec61c40b595da29fc19488ee80d316d400e80f30bca012496580692a8a4e448b387bd101a17e49428531003218e434b822b1c0a11ca034c01d0b6a179402480b5259616e471b82550d3e4f74573806916aa4f1c5a18129160d01a6088806882531874af841118b6a007402492cb0bca38dc34f8ae7286a43c44c640b58b6a00740798acc80d316e457b401d8bca00740888299016a179400e86590eee16d4094806908122b1c2db87b70f6a571c899822f25250a6605a8af4825302d42f2801d1e862bd2034c0b5003a01a488440b5803a179405a8111811e1dac2738299101902d600e80b50bca) (ReplayFast.packedGroup 6 0x3c46d802f122e512c20d8c1708e1011e231818f252600e47a893410f9a25d4622897d179a19cc0088013001e00fc46d802f1d421dec2388801146e32e415c87390e9e175c4b6829d1d0a176c99a88f70b16011c2ce91452ac51dee7a89341007254bc0098011001e236c017821b0842108c5dd8e8485733d449a080130022003c46d802f08e2200451b8cb90e661ce43a785d712da0a7474285db266a23dc15c8e0e88c7063c94980392a5e3d449a087cd12ea2e24622897d179a004c008800f11b62354017838504362eec23187af06420ca4196832b1b4a430c48b874f276628ec3bd881f1d0a108c07d83768ef7118c0c79293007254bc10d87cd12fa2f343d7867f0ae7128c9fa4463831e4a4c01c952f1ea24d043e6897d179a25d4622821b17760e142318b8912ee004c008800f11b6235401788cb28ae3bcc1ba86270c4a108420d89170ae63a1440f80f70ef628ec9d990c29777341c3a685230d011dee99a80392a5e063c94987cd1ea24d04009800f0022515c20d8917082a25d45c4821b070a0dd44bb8cd7007e3a8407b80a714760d2c6b1859907ae1edcae283cf02d230fa2b9cef3217633fc7424463831e4a4c01c952f0f9a25d45c4897d179a1eb43bd857308c637ca3bdc7b1007254bc0c7929301620e1473345738ae61edc3da818f25263d449a080392a5e1f344be8bcd12ea31143bd896d0f622e2433980130022003c46d88d5005e31dc3fe8d0710021ccc3a784150f920e147798dcb1d0a245c40f8f17177609e40ef90c298ef063c94980392a5e3d449a087cd12fa2f34417c7b10f5a36943fd94568ae71eb40c79293007254bc7a893410f9a25d4622897d179a004c008800f11b62354417933519fe15642ab8c770bb615cca9a4c779ea2063c0078011002620bc99a85570ab24a4c9a080392a5e1f344ba8c4519fe25f45e687ad11b6235440093f509523c4c33f81831fd920be0088013001e1654781477b9ea24d0401c8ed32a5d197e4ba8b8904360e144be8bcd0cf61ebc1ba837103061894340910d1a4a328c73780ff0202454c5cd91350cbd1a6662c905111951826350862f0d2d130e5f88b6a87eb004c008800f21864abc6d4815500d60fd47a740398072498a238c18f1a8e4a4a106ce0f266900e60088013001e130c99a820d2b8a16544c1818f252600e43bd829d062a1f344bb8cd71e8611c2106c4c3242a4cd201cc77b053a0c5426193350022004c007803f00723a847c186a526f21f1c34c8ca104e20e44317820d1c1e0b1c30487aa8ef7130c99a877b24ca48543e38e0e8ef725ac2619335031e4a4c3e68975188a25f45e6897719ae324439c87f90ce61dfc11980130022003c46d88d51c8a175cae2859d0b2a28ec4c1838711a62dec48b85bd24ce556c762915f12b2430c19080d11b5a373c41745bd8026003c008918a898725ac2b8818f25260044009800f007e3e0c26188f70b7a25dc4ba8c450b72499c3bd86a10c5e1a5434b87330f6e38543ff8b7b2186105448b8a0313011dee0088013001e00fc7c189270ef626b4990896c8ef7063c94980130022003c3bd49ad8d4a422a3bdc01b1ca6249a2dec18f0f9a4a4a261cef127ea4994254818f25261fe40098011001e00e47c180470f9a25f44ba8bcd188a2e2469284c3053a0c5413a8391073a430c51d8f7501fe25243fd8bf8898733fc25488db11aa00bc39c8e4517f212ac2ed8bd288e3004c008800f00723e0c13a827106f60e441ce81db218628ec1908dac831f498c63b933508e200440078013007e130c66c87e321860e7c1d0952f14764fd470f9265205e063c3bd44c38f7e00440078013031e3d1a238cc77266a0044009800f007e16842d3898314764fd423887d70fba3d449a08dbf205e1a9c493952f0ef6121c2de833301fe0e0c48b89ad1f8911c67a88471002600440078dbf0f7e130a6dfc5a11e8d31de2cd80130f82003c0088f0292d73d449a04471a4c63d447c180130022003c01c8c752a5e25ac8618395018631dc35493f5124e11c499a87c119c2503cab192af0b7911c6932861b0436004c008800f095233c449f888111ee11c47d98a3b12a61ec46db4c779f06004c008800f007231d44b590c3072a1f9c06188f70b4211c263ac6af18e925ae63b896b00ce3bc24b5d52f12d61efc3e09265266a4fd41be84a91c3e28ec1d085a50fce36fc35494ca9c3f086c1be832101fe25ec70f8a5e92d754bc19080130022003ca078f9f266a28ec9fa85a10fbe338c354896b24c931de0088013001e063c63b87bf1ebd31de0088013001e260ca97837d06420cfc01f8f5f18ee1a8c80689270fc207a41d08a3b1eae36b491788ac9ebf11c47784f578022004c007803f1d423e0c351859b0d313d4600e8ef09e8f012477846998d321f1c34b4f4390e63bc26e8c013001e00441c093350ff21f2c3e48733007e3e0c34a87cf12ee25d46228b89045e374448b94cb0d3a006c39b896d1e4e3a9c7784f278f6a387638992ba9ba30c847bc8733001e004c008803f1f061a5433988db11aa00bc6e5841b1f8a149c2ba8f8702022dd403e88cb111e070c83b822129961a740e34981a66a25d462289810bb21ff24c0d33512ea2e241178c4512da0c844bb82550702003c008801311b62354017898106ea0dc4080842116ea206c31588cb0aea)) (q (ReplayFast.packedGroup 6 0x401a044c04704e61edc19b83350f7239ec1c88d930112316c21c85130e561ddc16380e914761caa044c391092a144421c872b0eee0b1c0748c1a808f0e4435286a101121444346804708721ddc07491ee808f011c501468d8d42144424d86a50e4e470c0308a030d1603a402589c48113144c5c340878112021c007426d8d421a9439383910d1a1a24136830923892e1e35086a5066e0ccc19a8391262a2e1c39384390e5646043bb830f01d2012c4e2868d0d16275c61f8c550b7213ca62ad451089930fe3db87b9003a13cc790880c970f1a9c19b83350dc2280c07580e916fe01c402589c50d1a00f44f58feb12ee32443f58b3a84e7280c1aa83350f6e03ac5bf80e901ca18dc1c88e7b183609cc5c34c1b8a222e1e0388a3b80963562139c7b70c6e1fd40378507238a11d4347804b04e5280e31b8a0318361edc3fa8a3b0a262e1a60dc39100be0d6a5c3c39125ca51c469f87310ea6471251dc39125ca3c22501c5d10d421a941c889cba5ca50b23d2c06d0012500a280c7530c6e1c2c3d285010dad26064c0831515f1260e385854d0f4126065b287530d4a1e8c370870912db36645b3496ba60610a4228492781aa07a41be83211b5a3154654491787423cca47bc5a719c51d7e3af875d001d0bfe86582ff16e9236e54b8f890436325246acc69089d218e31b8e1690830074590478f950a2a8457e8b0f211a2c8a3bdc01d166d16f615b831888db11b400c806f0a224b522b9c32915a514ee2f58812895f31145c48dcb0aea3f12238c1e300063db41a481611f49118e019803514bd0b7e3fe82df10010fde35186a705690fd61ce8cae857b1ef414ed1c724de0a6e00785ef24e109ae67e80e92a9e4b5a117c6670a1e34d2106c5cf108107f6a08880f0a7620420e6c35b1cc21e3a0a9c739166d011e0758b7e807f00fc02380b9803a16fc033403f87ee1fdc289803f066600540a9884100e2438c05c92f082a701ac0b9911e808f0fdc3fb8513007e0ccc8b982bd1e1201c49ba8173039a447a01fc33307ee1fdc60d87230e4a05a4a3c81fd1a2500e63df862f0f75006e5a98013803a2cca008c4070fed003e4b5818f252616f493387cd12ee332c3fc80392a5e0a6c00d896d02a65214a65820d008e499431780110026003c01f8ca10d3a50c2106c04724ca063c94987c71301054e00d896d0536063c94985bd24ce1f344bb8ccb008e499401c952f0022004c007803f1f061ccc39b8695053a1a74a428926805f1bc43f5401b831e4a4c3e68975188a08bc3fe85d702a608342de92670536063c94987cd12ee3244008800f0026011c932863702a649843a9801b045e11c42108975188a1ff40c380392a5e0e2c62c88db11aa00bc2ec88f716ea118c6e78f2f04d62e920a9c22f08e210540a992630026004400787b7140623da117c04724ca18dc01c952f031e4a4c14d838b0b7a499c3e689751a4a2e244bb8cd719220044009800f007e236c46a802f1f061ccc7a29107266a08bc1908f7907ea12bc747905f03d248641a68ba51b92210c8578b7510ba375c2928e491eea036a257c29b0e66011c93286370022004c007803f1e8a063c9498f83220e37421fac18f25261f344ba8b89007254bc1c583211ef24cd411789770026004400788db11aa00bc3fd85271baa2dd40808575119641dc6e8429b82a6063c94987cd12ea3114023926500720044009800f007e3e0c14d87ff0e661a5447b83f512da12bc8259260895f1ed475382871e4e1ae21fac18f252616f493387cd12ea311414d804724ca1ffc39980110026003c01f8f830d2a25dc6489137053a1a74482892685370044009800f21861054931815307d64abc5be83cd095e0fd40a485b5053512be9e98ef082a7004c008800f122e106c009800f0022245c0c792930b7a499c3e68975171231144bb8c91008e499401c952f11b6235401787ff1972200439985d71eb24cd42ed88f702a61aec1c283291ef23b948ed92fe88c716d44c142b9869a0d240b082b31395011e93180278026003c0088047004d07761c2821b24ad011e0088013001e063c94980392a5e3d449a087cd12ea2e24622897d179a236c46a802f008e11c44008cb90e9e0e1410d945706ee20bc3d7832d06564e540c291531045011e7a89341031e4a4c01c952f0f9a25d462282b90ffa1d3c0088013001e118c4c188db11aa0e1402382d906d62e1a023c18f25263d449a080392a5e1f344ba8c450572341c3fe874f0026004400788db005e108c5ba821b070a391402388e310c6118c4c18b8912fa2f34651897711aa1dec33f89c30ae61ec483a855306ea12bc0828043190209340ee90a88ae7063c94980392a5e1f344bb80110026003c4c1821b12fa2f3433f88d5005e232c2b991be8ef7260c46a802f0f5a1ebc313862506ea207c0538da285730044009800f031e4a4c01c952f1ea24d043e68975188a25f45e688db11aa00bc3fd81870572086c32f8bbb10450ae67a884212681011e0088013001e118c4c1818f252600e4a978f5126821f344ba8c4512fa2f3446d802f008e1dec15c8a3b0ffa061c2108e85182f086c5dd4a3b831e4a4c7a893410f9a25d462280110026003c2318983008e1dec15c88db005e1d343a784231d091dee0c7929312ee32448618f2f007254bc1c58975188a231c66b80130022) (ReplayFast.packedGroup 6 0x1de4a298b78878f00645c086a70f7e4d2c7998cd119321a5a086c04917021a9c3df801d010a4ac411286930ef2022c02487bf078e166c0868cd2878f012435387bf1702021495883c68b87007427085c29e8b37440244f438f72399e19a8e669e7b2d6c571881d06523ce65b08b4902224e32728c7bf23b92e0631c863b0109170e2e18e51170213c2799c4b91a4d170e29a877927ae022c8ad85c29e4f3e7467493910866003a790c5eb1d2d3bc63568ef09aef35dc29741b383663c4e0c692ea8da71b4c54a41b3a5d605bc0d94f098bfa1d8474b4f038ed61db40074bb3950e2ccc5888aff157a2ecc5514ef18c6a4d9276fcd6b1569326676f8779011a326276fd3572b7d399e19b934b1c6916fe191885880133b7c00485bf1b262c425d5cf8715a908be4a98aba801316fc00486af045e156c5d58e6704bd39eeaeb959098bf317c53c4e679dbe0024357804d19ba0e8463785a727e2066473d4bab80123b7c357822f072a10045d587f68c2318447334eef8f621eb457f8aa3150e254c5994ee7abd62c7a76fcaeb0b7f002435185bf009129ae30d8a6a9c832cf45988aff15462a1c56a8b11276a2cca3c7c78f157536265598ad115ae2a647208ace9a6b2aa454e93b71541296e30e8af08e43296c56840b5816a2b32004c0090e421c241178d80917b420455f45f59dfe2baa1fdc80f03362032160c42f08a1097e5888abd16622a1c57f8927154500262e6825f0f821efc3fb8175045e01c40048c6907f60b0494387a30e6617242dc8be716622ccc30d88cb12722b9474a8ae884bf1fdc0ba87df0b9a01c416088bc845f1aa438c85f5045e1ed43f087f702ea0b0422480710a1e142c777825f2a6508be38c86a9045d17d638c86a90f5634d438c86a90f561ed42fa4d359b1234d2171c2f105c61e8a46cc2811142236427b416f82de4baa397c513058e191c394872e9d6f0b0c4e94eb1803a2a8a750c30d085a114a628cc5125c61c7a746caa90dd62a92745c4950cdd05a6289805f02d1399e73389d29cf706c49924e6788064ab20e0c6271196070433f4e3f8e6e3c3a71ace3f0d21385e33486710c6624ba70ac3971d1513761c184dc9c1f00745984e0d81fe0e0c7468e0a9c0b007455e4dd18f7e4e0218dc62f0732080c11682770586080c18d4dbf89724daa6cac0190c6a36526d4c667092601c2686c6ad1c092eae200871f0e421e6c5d58d0c9ab3012459d4cfd866a0cdc04245fb8bf633f20f8c1b703e133f63fb87258e4a274a071c0e3010917be2f78cfc8bef356458f44b78c5e3fa474385f7096e501a6b2c21114351f961cd85a70fc9358e3da87b724a9356600e8b109a6718c43838fd09a271ab40258f3882d705ac687c44f08aa0b9418c4cfd8be2003a19dc33b010932be9a488589943006431d8fbc98ef18c4870891b1fd20cec24a808481bb046c08e80a701b9286e29c86971f7a501c50d4c558eae1d640074c3f8e7654b43c14c1b8f7e3ea25fbc37d17ed11fe40d847f17492fde1908e351a662efa5d8c33307a528ee1948e0c85271ffc6878292880f1b6429a86dc828f1d9c79e41318b4a0e6c074813080230e642d085a713a6173c2038147002110ee5838b0b16023b14581419387a60f340c9843a8bff17fc0074169879e51dc0b4807093d701245994989864248f23d2c62f1ade19a428891e28e630a5c9a6441d8e9e10743ff4027885e10b401342298c7608a47aa86928e5718e425c86cfa28617a482c8edf22851a3e3348667040a125c038468d952a1cdc54643af875e2622344c6a10d1909b68f98b6084c34d2c25d800f07d610a40a58cb684bb1efc608425980be00f20fad1c113a900f61c887a501be00f40428335261500f6130843922c200f4163942c807b00f4130843922c20e440fa86890d1e09bc187942c83eb0e44283803d0f4a18dc0fa869306b211bc25b80190c6e09841c883330dbe269c795872b04da0c249de41f5807a11bc00c822724620ccc795403d8f4a037c0238261087245849d48637072209643b381f50a0e1a6c112803d09d2275c1ac42598f4a037c062804704c210e48b093a90c6e0e4436781f50a0e1a4434d86a7044e089412e803d04b2003c89389eb0b3a2c445f38b391762355a283c7b706b107d616381f50e62021428384748d9f1e9406f804704c210e48b093a90c6e0e443678769001e28ec3db847506b207d40424a3b8c6e0e4451d835913ae518a51dc637248d272e21483cc8f4b0e44130843922c2272a395d2d105d61c5e214800e887301b403583ff01ce4df439842618722100451d8bf708721c545bf871703561e94073821506c239ac1998337010a1154227830904c609848cd872a97ef1004ad3871e84b3089c12c8eb7001d10e651d84010a262e1c0b9937d08712e1e038830f294128ee200839114762e1a128cbf71836113418482510d2614e43bc4c1b831a51447584bf788aa113c12891d70d252e1e1c88b8725ca274a5c3c047265d28ee19b8d6506b2038c16393309407066c773472b8c6e003c2e191688d1b18bc9774047808e144c04442738e6e2d72043c6a5062a09ba042c085010d02261c88f7d262a2fda023c3910f721edc19a8337008e39ec13980890d1a125428891590eee03a41aa8c1a8d1b144c044804704e6316c393915907221ddc03880e90096))) (q (q (ReplayFast.packedGroup 6 0x415c08c817d131206dc742823909493d5e6a490da9eab2f3c5664d65959a359427386a31a062b443df8c111c722acc3f38c2315320e8456b8a7d124e2b3a6b2c5a7159a166c56984e701861a8c6818d6515a1340e6818acc9d9316846714d039d92139c3df8d030d3e333a681cf5515662b847ab8a7d09ce1efc56b8d0315ba1a8c77f87e11ff22b3c54c928306f64a1c0219475135608444318adb0dd63674a424d0389ce340c1cf85a10055340e56b8f5515324a0c9438f5714fa3d54559838915c21bd44de8a45140a1fac681898d07c60f9476c88b10caa193c1a680c71bae37242428ace9eaf139c3df8f9f15993d5627387bf0b4233645664f51994e2b827a7ccfd0f75032607c80c91b13158c92f81188817169c2054d65956629f406a85510ae2156c94380ff15660dfc56784e70f7e22bc54c8d89008618bc6b28806996317646584f4d8d521f7a7a3c63301093d162d08e391f3e013409844e789ce16d456a4f258f7a3bf2778cae11d9316e456a46758f5e19d41ba4e9983c633447644dab9266319470c46f98df2079c8244d6b81a6368a689c7d112ee3244a588c6c9a0352f4ab54cd18f5a1ec47244c3f8bde204223fd0770c9e19340f1847e90db48d443690ce97bf011c8534bd38652207c40d8e8526fe2f7a4b7c10317a525863d790ba835b15c40d6491b8c3630fa055c02101551b7e00e896e86af00641ab4661864244aa29bc0191de113760a5853682a3179c79240ef803a03ba072c01d1f4502160728084828b0514042414b82960212070c0e10109037e06f808481e3054404240bb81760212052c0a50109005e00b80f082ab005c0aa410f802e043a00ac01502a90bae96291610e221c3c370847300160bac18c84dd16761ab43308bcf15d519865888b3d0cc21054575839f035e113c1eb93030fda2634458841b0e41198655e8a8724d22c8226ed2c508b70af4575431980161ab464742f58676246a14fd53b163905be55e82b515a9054e14f8a8e829b2a8c0a68b32801705bc00592c508e61c1c59e8abd1666054c3ff899b1c522a8c1908fc882df05bc22d82eb082a34040058473258a458438787070dc206bc18c84dd05ea2e5a18cc7130e221c1c31893031a8211447f4831923560b84a1586de82df116c17584151a02002c23992c50e264584388870f0e0e1b840b79303035e114418c82e1235d05be20a8ee9035e343c22887dd0632023c0b785d709ba344c5cb445b809a1054680916103560e84227817108b50bd6943955315a90bae2e5916083fb0a5417a41ada9f615f46d58960801745842e5829b1bbe0af43de92c522c21c44383863103fa002c0d685a7009a05bc2f585ef0be2202c0b982eb0dbe04b437784ee801711cc6ef8415057a1ef4005859b1d3111ce8b086610f7a35ac66882bd17ae377c23984150b963a663fc881d1bb9383653f838315350a6e3de8ddf086610c414d4ddf8f7a3e74407876d0bdd37765778ae914fe2a6c8dd8ae49a8b3a646a280849ad718c46ef86619a0218c4330833324aa1c448f391610e0e0e544bc90310b59344e69794d89a034b145754661a58a19845754cd18732344c2d382668cc31c4498a839519a21c4c8b0870718221ab4330816b06c113765b38ae116a22abc5499187065238cc26e4cd18e1e4b148b087070dc21edc02f817306b60e547398af9166e2bdc7b28739166532665b38ae1165a2abc7068a928b5b11542d6844e98272d9c7198d46972f2b8c58f8a9515622b2c1c480d524810be67d582f91e9927de7b48fb68dcf1544659433b86720cea32bd34726cd16b617293288b4b0e144be89750cbe2f345c48d2525da37cc08187ad0f5e42ec6ec8f791d090a7e2d686e7053d0cde026845a82631f041d081b118de34046ee411381d20e6c2d2804d0cae393c098818b172e338408989f7066e125c8ae8c1306b92e5e098839b0b4a393c0c58b97116a044a030d10b00c2468436b4b818642186c1be8ff496f3086c44988bb127226641238ef329da2eec8544b718ef62d822d6caf30b5a1efc1d08f9f0b862c649e38b43160e169c66c8bcf158a1a9c555804d06fa116c0628c628ef3318480b44b7896e3f6c50d45c38f7e489a083c107265916b6579859f08170e843df87e2878f2e04342810720b10a7e0248b36852716843f3425796e21952128c5b500cd02f61d1802a80cf012403383a30b4e00aa033c0490f7e02f477f8066821b1efc77f40678092019c35387bf18e1019e7a2801d00ce2ad47398ae71ad616b205ec0bd04a216e49ee8f45156a2bb45738a7f15ca121c57480d50aa2296c6d940bd821a01243df859b0bc2334c1e180bc84a322bc024410d803a019c024810d078e1de479e8b81019a08447a292870b7209445ac8a9316be461c56487372ab1094600e8067021a00640248b810ef20334113829f078e56f43df86a71a4e3cf42348f0b0b8616e439393dd1e8a095c12882930352102c8ba8452852739cc1498acc84a33d142dc872700921a9c086801d078e00645c08779019a019c79e8227053e095c025825104ee40f4205c30f1d4d094635387bf25ea094481e4257803a019c2dc839f04a6095c20582cb1d4d1de600e8049021a0f1c0338f45250e2e0435387bf0e661de41138d3700963cf413a827106f60e7c0ed94eb2a311de60248b81003a) (ReplayFast.packedGroup 6 0x746f282d3192e32f43e58b9d0dd625540bb8d651f4617643a48cf3174206a40a8914119ee113c08483a89acb1fa400e8de510e23df467b8c8908360ca41f08e9e99ef053c5be49559936130467b41438ebe35cc00741398fd2326c3528e8d022613043e7897d194625d46228b89149600746f282d30dc2050c64b8b9d19aa20046e584231912255437986eb0e92552c0ab88711efa0fac1998b7d079a053c7308f0b01e218ec09c85b700e125563f48a4b003a379464d86a51d1a044c26087cf12ea3114400842319aa25f46518b8905a619cc3bf8a2514ca3594007851512a9359652587e9003a379464d86a5022613043e78975188a372c6448cd50e66325c3e5808d029e2df4abe83d7079e48143dc87b706761a6c23795bd0cc50b4e8bf842106521ffc644874b05a5325e64d84c1192e10a467bc75f001e1fa464d86e11ae6363a169cb41186a45fc10b906105a61ec4190824d03b6192c7be804307d63d7c1c993b306c255a46664c97882a326c3528e8d0fd2044c26087cf12ea2e2462286730efe322464b8a2514ca33dc7c3821703224bfc6f24cf78fd205dc5fe843c992f1fa46448b9d192e0ca420a87f90f9e10f44ba8cbd02ee31145c48e9f197245fc1f0823c89831fa464d86a5022619cc5ce877f059a130420a8427085a37943e78975197a31145c48cb919120ca47798fa3009e0f8474f8c7289831fa40c88de519360c343f486a502261b843e78975188a2e242608d031efa4f2c2a693150605322656d86eb15ad31ce51292fe8983326c18682cd173a1b849e5854d09823e8c0ab887100e23df41fe83028983326c37093cb0a9a1fa435281130f9e25d462287f9061a30d47468cb918e6106c3fd84c12b5a2e82639cc9b0f9e25d4622897d1a920c346e58cd5218e1d247af8adb03623e425cec6ff0de22d024f3c5e90bda003a4c5c75f19ca1a524a9c7ab06263a9c6c7494d8f462ebc3be4585967e1bac5a541918fd22ff20c5cc9b03161a8c2c2418b8fd23e0c0c58f5f167e376c64d85a11c723a3410d81910e07460c67980ff186a254c25487b122ad06463f481911bca062c64d85a11c723a340898f5f167e2d047be8d090e0633cc70f8c348e07086c2d080b701da3b4c07a92028323326c2d08e391d1a062c7af8b3f1cea3df461a8e1f164617ac4258c89016d062e3e587e91e023e0c64d8f4515d900360c587e90dc2326c2c385851e0215348fb87a305ee0c4c038800d0b963332006cb410de61bc452e89d502ae211c4a691ad110e33cc64d8c350fd2044c3e989751a4a2e24622897d194637244bb804d0a9a06a40bb8a1d0efe15440068f5f03e23df4381898b15ae06446f2802d064245fc7d1498b99ae0f741918255173a0d2a0f8c393262a039c8cd844e801b3a343f4811316821bcc4c580431eb62b5c126800d03e1161e3af89e70b0d262e1c38cf30fd2326c0c88de50aa22d0437886f314ba275450e87d11ad625d46e48c451a4a1b9c0498fa3119a24f22c2c18b0f7e2f3c6678f5f199a326c0618f7d0fd216ac0068d650a6303cc6c7400d8fd2044c67983dd064600320c5cc9b0fd21b843e38531131612ec2c38c730b0a062c3ef8f008317326c370898b0976161c0d4853118e6161430b854d0fd204247af8fa51bca062c1c392d70fa20c4c4ba87a312d6311439994da98e71fa464d8fa51bca12e425d87c70ae21634639859d1e0233dc7af4fa5885e4ce267bc38702ee297450e87d112ea292c6228b8919ee2b5ca6d83291b96149c7bc882293171fa43708c9b0a62212c78087c70b26450c2ce8595031514c62f485ed0b0d062e7af8c9b0dc214c40c581990bd2161a0c5cc9b0dc2062c3ae89e683171f1c6668c9b0dc2161c0c58a031f4a262c18a8d2308a23df468483d719cd161e3af800f061a1e8a298c5870a613e9607a838719361fa40cb93391bca1f444ba8a4b171233dc7e28ad68a6341342988a4b8fd2363a1d7c32b1495041e3e390590b12042408383ae807712e425d87c700753e8e11e8b410e02555a11ec6f30dd6552a089c23d1d1a044c1c28f009ed31bac3808a651a022d2a049c5db012533ce59386eb1645044e6798f6927ba030c0898f8299e708f4746837d1ef9333658b86eb162530d658286eb160108f6557823d06fa2b2211ecaaf1ed24f741c28f010226030c58e8ce10479090e4398d8e847b2d445858b2d09522d1c6c1824319e608dc11e8ccd2a71090e49c893f1996308461a824309a13e0e0248d8e9efb549455f4f699ed22abc1c18a929ed33a341c18f5f951a1bac5444f59a62a113c22681af1eab0c4c038486f8bde204a0c8c75b085621ba00acf55032200527aad50b032205524f5c7bf13d53d462ca84bb0b110b060d482c08143372405081eb0ca91316683874d098920e624387ad091636ec0f481eb03c63ffc41c8dc909fa159c26a80d50089123e1f1848f0fd936f64e781a09a070e041908ef2921b1d3461b48718702139e1f28dc287eb1a948fb423983620fd20becacd02fa08e46818ad109ce2b3c34f8ad7090e359456e87ad1b3e3bc211ccd0315a2139c0be8acf0d3e2b5c2438d6515ba157c4848bc524f23b547a8417d89ce1efc5668c111a062b447aa8a7d191e2b4ca3a93c109ce19cc5228a0515664a1c06a837f1b7a240c4868b891a4a21c445b8a5f1fe2)) (q (ReplayFast.packedGroup 6 0x2cd20d1c01d03462ccc3de80b50fc60dec483843103460fec0be8e0f003a186c40a843f073e1acc00481ad1bbe14ec117845b15422cb40898eec88b7186c77785bf10a6259c4408bcd115a116c54e89fb1615116e2548db7252108be55b8a7b045e2a5a218c7bd250e0fee407880d086217ba0d1c1a302fa0fec1918e0487f70fec05a89070d4e3ac21fdc45b0f7a3c849a783fb001e2614574445b88b621041be843f1569116e00e8abd0ae24b2c70787bd0ff2116c004880d0bde26143bd85c9103a4274578445b834605f49658e0f016a00746718b3b166e4c4459a429b8352003a0d6c42d085e003c2f780b50a9651a496740b5835a130405a842d0bde10bc3ee40b58f7a166c2d085a70ff220742608415053606b4965845b270217ec70680b48bf706b422d80c325960a6c26085a10b361ef42e1869f0c5e17ec1ca87032822501c95047dd99d2003a22dc1ad08b616842d3801d12a6097a22dc1ad0b3616842d385c30c5e1f720d6c59b003a06b4590443399963d2c57341ad8536130420a87f90b36168440e85a70f7a00740d684331176244422d8beb1445116e3fc881d08b62a7453c8e83154d116e0be8329003a46d41c18a868867007459981ad053605f426084150ff2166c2d0881d0b4e1ef400e845b08662bfa22dc3291196188c47e8a8d123203fc461837308b60e0c5f58aa8886712a42cd87f90b4220742d3801d086613040d6859b0b421fe440e85a7057a10543de801d1232230c511ca8708b725246ee8d0d156906b62cd829b02fa1fe42d0881d0b4e06b45808b3f151212a41948db71222484415e8aec835b0074599859b0b421fe440e829b02fa186c19488cb003a166c2d085a70ff2207422d81ad0bae1ef449c8aff1c123a523c0c48709523a5426587810c99116e488829b02fa1fe42cd85a1103a0074194845b24210a6e0d187f90b36168440e85a7003a0a6c49f888116422ccc57f84a90867362c2bf429b898210cc218800f0f7a17bc406876108560a6c0d1859b283517fe9168b168983166c2d38ddf098217fc0d185851f3a175c4aac01d00262cdc6c58b35259a2bfa420c37d070629ea3eec01d0fba21045518953915e2baa420c7bd003a08cc25b823304bd1e5e7ee8a1a8bff1e5c2ff817d0982377c3fc859b0b4220742d3801d108223f492c893918962bfa47ecb051d062a32420c91124b22cd23cbc5fd00251c0e9c08d951c6917fe00e8b371bbe007459a8bed003a2ccc260859b0b42169c2ff46eb950e035458845ff8c461fe440e87bd003a17fc3758859110217d453c8e8315391bae194817c8bff188c339817d0ff2207410d832910b2214c4408bcd035a175c409873327911616ac785848bfb4c142c2c5ef1f3913062cd884083473c9c0d185ee85bb2b14511898d197a0b743e6859b158d0b764c68cbd05ba3e2c56342dd99220eb43fc929f0f8e4a1c20d87e306f6321210cc2d711b1064633f82dd0cf1062eab681138fd20864780800d1f061fa40c88de5193608647808585001a376c3bf818b0b421bac3808f451c7228947af8e8d0226086c260832103d22e045bc42438bfa17fa10cc7e917fa090c10c8c348a631bcc79d8a3720d2374a10cc00d0fd2044c3e7897d179a376c6f2858512ea311426294bb1a92328c74685311ebe326c3e58b9d0dc2010c35a870305ee0c4c1868f5b049a08643cb87a10e6633543ff89a1030e3e8c02788228f2f0ac429f854d0a964084038800f0c96055c0bb954a8e071f3c4be8bcd001a376c2c28c9b0dc237143d142438e06326c18a87e90a623d7c3e5800d0dc2090c1bd838d089a3df498a854d12a5090e3cb81a919361fa46f285310b0a00346ed8d3d12aa15342a58e79186a012c0078f7d0faa0b344bb897d12ea2f346228b892976131447e8b4104860f946818f68848700343f487cb1936090c18a86e105c6493413848fd8dd63cec3a18a3714ba268447e4585801a16124aacc9b062a1fa43e5800d0dc2254e12187aa8f2f326c18a870308a2114c1eb837b1b851c0e38187cf082a326c3f48de50f9600343708975188a1ffc399824323ed1c0e29883871ebd14c60d88c9b0f96003437087e90f9a25d46228a4b003a3794439853100de0c4c4a687a31f221ccc5bd8c888a633a9c52544c18e063df2006c7e9001a3c04260817d19363b2429844c199361fa40068f010322379420d84c111ee3d7a260c7e9001a3c0464d80c31efa0f747648ccd0d461efc5db8c7119e5050e77a85ef10190036006956c82731f1c7a8400d8fd2326c006875b1bca050c09c86e1035213043cb83150f5615343e8837b0702115498a8f7c8f2f1fa409c8143001a326c3ad8de50982044c3e744c199361ccc37087e912ea31145bd8c8912a60b4e0d487970a9a25aa006c14302ee022c09c87e90ce6326c3bf86e123ee1e843d18e8d022600342a683130dd601c45128a650f9e25f44ba8ca3188a2e240a88de505a64bfc20a841b19124c0c0a08f4082a317c47d241438dc2326c2c3813999361b842608a4b028605445a0870113ba299409c87e919361a947468113186a1f3c4be8ca312ea31145c48a4b003a37941698c971a921f2c3398b9d0efe05dc639841b191233dc7be957d07ca3e8c8348245257e16d4666415182721fa464d86a51d1a044c3e7897d194625d46228b891496) (ReplayFast.packedGroup 6 0x16c22f2cb2f01fe12a410d8db722ae24643d788c30bf9174e2778b490b4e16fe6118bc689df1dfc12884ef18722d9a277cb0d0dea13bc2df8b1f0ba63dc459745d38efe02d49058b968b7f1dfc32180bb165e2c342df87bf16a612a46c345bf95f21684277817d1562336450f44ef9fc21792219c1a912d50e9e36c86dd0a6a13ba128c251159610cc4c68e251dc22d6c5b083a7165e16fc58f8b0d0dee312c5a989eb0ba62fac57c45d38d3e18bc5978acb14362be47f38bcf08ee55d22dfcb0d0b420e9c5978251159610cc4c68e2516b62d846258b530f7e2be47cf87e3184622bc2e98b48874f16fc5ad8433131a02ac71280bb15f2166c3e08beb18460e9c55845bf84a210cc4c68b3d1596012458686f707f31a7c64742518866263476c873d04a20fe45b38af91d9e17c4088425181562d6c219898d1c4a1cf41288ab115f216fc60842518e7a09441338b5b086626347128b610b3637442fd473d886626347128b5b16c21efc3e085fb96a62cbc6258b0c886710cc7f08b1e84cf0e6413345bf8d3e0e9e1d38b5281fb03f407c8b7688671b343f4855b167a012407987bf15f24d4c60891830d3e3cf2055c43300262be42fd843300262d6c2df87bf01561ccc6678c1120fa0c8440e87bf1e7218bc7dd8beb0d263f9c3cb8703811e501a366cb3d003a1ace2dc8b6684a3094459e468d810a0d6a342ceb1156117f69d28b2e8bf702ac64745bf8bfa10cc2fd801d166617f421985fb003a16fa2fecb71086717f42c2843316bd16162c287f30bfa1fe4346907d16aa1a140a9837f064203543f4817d22f25024297841b11623a7a346c5fd078a1efc0558c1115e517f62fe80ab179e40f22fec0ab078a1efc2fe8c1120791a16079840a8bfb16143f987370ff21a342198b59078a1efc83e80d5166a03cc0be903d0bfa4f74128924107122aa22fecbeb2a1916161e287bf0156333a2a7c6390c760212219c5b9081710cc59b40ab815616e459a840b015616e47f244338e6e2cd2205c01301560fe62dc8b3c8157161434f85fd07f2161434f85fd003a153c20593dd0e6e2c1c0558e59090e16d458c40ab926630842fe840b0e6e02ac59485850d4e2aac583815300861a7c00e854f0b6a178442587f3093e41ea055c40b0e6e17f40558add0b6a03ca055c40b0e6e054c58385850d4e2aac02185fd003a1a7c2a7957927ba16d42b8873714d228a430e87f3278e121c6d98e59212624cc5e2832f18ca30844c780831bea1fb46cb80aa8817161434f85fd003a153c9ee86a70f7e2d545ac8b5b0b6a1fcc2198a8d08162bc2219cb05090e2aa40218f71164e166c2f0884b093e13444748ccb08663364ada45fd966a004c7f28b3c8be3168466c4585878a16142fd801d0be117ee40b8b528be32ccc2dfc735166916161e28b7087f316d400e8251156216e4079811102fa3cf490583f88a7738cc5a8452f87ba4402295c4871cb113ce34f8fb086171f0431b87bb19fa399c27684b90616275a148c7530db1088e04782230521130639b91f489370f8c88d9094888b1f0c4c28c3e88630d741b087b91aa633f21fdc6351e8d0f1e3dc8e8b19f9051e108814685db17bc70d800e846b03cc0be40bb816a02ec2e38234817702ec2cd8d1681771f047fc82ed016a0f1c2348943127601b434280ba815b2d7c0568b5887f32d9c5a48acb1da22d821e3c7c10b363fe417680b5016e28bc34284b90177491405d87ba85db02d42cd87c11ff21f8c1cc85c70d6608d415ec68509723d3a11ac59b0f82212c2c785ed208239dc24d856e816b166c3e08cef016902e67628b32816b33742cd87c1016a323c11a8efd078e172415e80b9156a0fdc0be40b98b362dac05c93a9098652dc25c91431f2a0bb215eccdd05790bb623a85e909e508d666e801315f202d46478cdd046a1a9cadb4235816a004c11a817d284e2be415a82dc857b004c57c42358b3602d464786b3078e166ca5b84b92286178457540b58b361f0405a87de824716d402440b58f82166c66e80b519a62baa05ac7c10b361f8c09180b50bae4bac30b852b109502d666e8ab5002633743e0859b1d6a1a7c07a87e306f60c8457c9537133638a41ba955515dd004e00987bd016a1f8c1d08814836717ac74d8bbd25d5004e05a88150366004c15e8c230bd61ef47a685d7003a255459041b3857a1ef405a80130fc6308c7a6880d1f3a49ac222852e83471cf494b4013816a1ef40d182ed19b22f5c00980c30ee21dbc2f781b31021004e17687bd016a1f8c1cc890717ae336411a81a31c1e1acc3b187610f2617bc0078617031a16141fd801285db068c05a82ed0eb61dc43b785fd0bde003c0468f1285db068c05a890705da3e7417983f90ec21e4c366800e87f31ef405a87e3120e068c79286b3073e06cc0468d7685db068c2f787631e4a08d42f887bd016a1f8c48386b304ca0e7c3b68ddb05da0b9c40585d706f61ccc70783f927ba1c9c9f287db25ae0b2c1eb87f1131a3b644588e250c9a4f3423b83211fe60d2a1fcc1a30eda0bb43b18235003a1fa42e485cf13a610c4260817d07f22f6c1e6815506751306a0e8ddb075a4a1c59b8853178a3d2a22dc3d707ba0f340be443f85e6529a11ac7bd0469068e0d187bd016a336440a4431803a2f9c2e48b3a87f705f4194867314d506b645f8bcd27f6)))) (q (q (q (ReplayFast.packedGroup 6 0x8cc1a9921711322254610895d1a62121c5288a1f13f629c21a9c9d714da29343518a6900a2014c039807500ee013c4aa954b0132025404d83530422093444c889518422574698848714a227ec511cf8514e127ee2e88a4886a7275c5368a4d0d4629a431b809501360d4c44c889518422574269849f21061ccc7db435393ae29b44b6805100a601cc03a8077009e2554aa5906706a62ed43518a6913f623ac4ae8a1f041a29c250fc09901363e124fdc333148a293431b8095013634c4269864b093e420c89e84ef0e663c3a1a9ca4d0d4629a45da835313f634c423b848714a216842b749fb87ae23a46488a4908023c7453849eb86ba0e5452449d78f9e25f465189550f9625b41198099012a093410887d312fa352435c8637012a026c3a990d90d3525b64aa86370f6e1efc34387c714da29544b68a4c934b1004524496d870a0144029807300ea01dc027954b0466025404d87d312fa25fc6518d491986485c83384d503b6121c528896d06be017ca3c86d70db2141415d807092db025c06280e91d1228e24aac69f149a1a744aa8a6914da18dc04c809501361f4c4be8e9d1946352483384d503b611dc44d866e92ab1a7c4a9c38514d923ce61984d28fb71ffc3fe81870fb6286452c8b748fb7176459046df993e0bf22d8c63111e5005e2da80168abb33f40444017802e2d242778b650dbe2b8c58f87cd12ee332c62c8c910fd61fbc2d886ff07ae0f8408884ef16ca34e42b385530fb615724a1c1a90c2624ee62a87a68f2f0e4c8d246df8dbe1b843f484ef12da2d9236fc6df067218fcabb91eb0f2e10a427593408dab13ac36a9087001d1b7e36f8ea6920f0a3c1e946df87da1b7a47ec11902f2047236ac63d0c7e03c43dc86d509ca4c0c1e944ef89de44ec27788fd0d4e1f847f08be291fb3f845e348518cce19a424b82011097172c038471d8e3a4b5a420d1a500be2eba40ac5eb226620523b2c7c30eca202a40bc76b001d20563e29273238e003a287c7630bde46343b0800f0cd2143c3374811945a27945bb480d8f421e8c34986910a9634dc531480b901e203421685ee8a1f06a4287801d0f2a1e4c16086170ad23ba23eec6ab23ed1cf60ed85a10d523d343da85cb17e91ace19f8841216919162798d79216512de3178c8f096d190631b82908bf71bd43bd45d592fa11766a48d3086db007450c425188ba4172094c30d03624694229805f26850436037806b0ba9005e00e8017025204343594129803a21cc40a84ee821b005c091801d10162d943e789771d4e324400e810d0c621fbc1eb81c510162d6c0948b650f72316400e85b5163e0944102867106be11dc9294251803a0db457c412996ca37045b0410d821a007400b81290bf60124128873d25ed17ee00e880b16ca1f3c7538977040232440e290b2825300745b0880b09de2d943e78ea712ee324473e81c516b642cc7ea81db040a0b1436f85fa821b00740868d511595043600e8017021a04a45b2410d803a13bc0868048825304a419f836d9016007475385b706261c743d187ab175e184c3e88977192216c41698f91001d005e00e801715f1043697b85c106d9005e00b862f1016007475385b90b7608145b390b30dc24b1439482511c8e2d9200bc62f003a2b2c19080171ada1a740868b650b6a190458f86451561043608684ee802f007400b8a9515960c845b0880b003a3a9c2dc85b516ce1f745b288af09dd1f7600e8b1f01aa36e46738da312ee0f5c1ee881d19222b8c3e38e7d0fd649445ad86e10dbd191600e8b67101627b451a8d4b1d4e0a84189871d0f461eac2c3875305a62d6c57183dd0fa225dc62c8c9119ae423c3f88c0920561914378900283f738bc0074017803a2044277862f002e2d84a1c89771922007475385b916ce16c473e83ed16b64b140fd90b2802f007440884ef0c5e1f7475385b50b7606c4ac483130e3a2fd4a4a87ab0b0e065c307804d125e005c0964811803a1a84317947f16ce20445b2881716c2366c7538b5b0e7b080439e48178d4218bc32048118d422f3a405c01d10162b2c408940b06fe2d9454a8af90d5a2f3a40ac6ad10e520462778ab107162d92405c37b003a202c408820309de2ac41c28b6490234da41b0805f2165202e1bd801d10162d9427786ad1ac61f82405d0f502e60dec00e880b06b21ee485992c50e461ca4a1d480b8f96007402f90b30c5e21cc338850f262a2be23efc38515611f7634e88728c8b31642af88cb09fe3ff22fecfad12ee324462c838b20aa07a482f87eb19a217f432247db83b629d451a80c506c20e441c98ab11ede2a523cbc42729ba139442841fb83f61b7a3bdc7cd0ee330ec3c6473da58a42ca197c621065e259a37bc88903dd17f63d8832522e2157a0afc15f02c204722fdcab109de2b8c565942f071633ea070c0e10add16c62d88ae28bcb006431f83a68a631bc42984171858a05c403840b9809202e22e9c6ff1b3a122205ccb3b166e01245988049017116fe19d87ba8b6339c456544ef9fc213bc5b085b119c62f1a2d8cbc715622c342d38a950086166c40e8b2f163e13bc5b087bf0d46030c56589a501aa0e243178a1b1fce11dc07f8d8889df3f842778b490b62166c2df45b195f2207458685d3152a1dfc12884ef169218c455885e516a61efc34f8c1114361e5c7f382e92856) (ReplayFast.packedGroup 6 0xd4a06ec099013610043fb86e118a2083c53440a7814e29b451c803919fa075c3db8cdf1986025404b811b01ea03fc52a84b90b1e180c2c940a792a628e452480170efe02ac01c8cfd08ae0cfc0eb805100ee014c03a804f00e6555c4f88099012a025c4d4809b072a170caa58a4d0dc60a443c381e112ba3b644359019023a046c06e80a710bd075e22e803906fa2904524838514da1edcaa4403980a201dc0298075009e01cc00b95570132026c11e81db0072552c30e824914d21b8c3278ccb03ad09261248a71149235b452c424980a2014c039807500ee013c01c954b049229b411e81db002e3804aab4249802e0144029807300ea01dc02780392a9608f40ed82490523014403b805300ea013c03995570132026c8338893112a332c4ae921b14e2002453480ab0dc61e1a124c05100ee014c03a804f00e6005caab80392a9608f40ed8099013609243518a6901561b8c3c3895d1db20a42124c05100a601cc03a8077009e00e4aa5823d03b6005caab82491126332c148d21b0f1109261bd8039047a076c1198099012a092410882910c7618e410589f501be1172148c7bf00a2014c039807500ee013c01c954b047a076c00b9557012a026c34b8693093e1ccc14890d688bb0e0c51c42918132026c47488eb1996257490d878b14e200245344039852200e45364291847a076c148439b92ca3eda148c7cd12fa328c1c29066847b014403b805300ea013c03980172aae0e6c520823d14da0a44538838b08ba29724b6c0950136134a1c5c38b03d25214675906688bb014403b805300ea013c03980172aae08f4536839b14820e2c1488a7112aa29a434e8d6f047a29b41cd8a410716307423b845c92ab026404d86e5041d0a461cd8a41047a29b41c5805100ee014c03a804f00e6005caab82330132025404d889914d221a43178a4d0f9e25f474e8ca31a92093410884d31a62127c23b866f0dc21e1c399873705224d6a44cc38b00a201dc0298075009e01cc873954b03d22542434c07700ea01cc029804f00a2552c8a58ceb1d2508f611e8789913229c211ec39b1482014403b805300ea013c03980172aae08f41be8a490f7e026404d853914d202ac3c4895d1db23b847498a5d0d3e35bc5e78ccf191e11dc51c8a51181a295229cc6a3012a025c5e78ec91472294406a811d10d2426452280f314b108f603b807500e6014c02786e1047a18bc889439b8a7229b41cd89ea8f4b1004ae0439b8a7229b400b839b0f4a254e0618a688f4b1dfc0558fb687370e6c51c80c5012a025c4ae886b070604721cdc0170a7229b4028807700a601d402780732aae026404d839b01d2030c5268a5114d202ac3c5895d1db2406452e869f0f4914e6028805300e601d403b804f0a72552c00b896d14e2254caab895507ae0d6406289a5149114e64b68a7112a60314028807700a601d40278073002e555c04a80970c5e272c3d2837b0fa214e44bf8a6919862fd408e80e71471272e04c809b0d3a29a4372877a934b025404b837b07261f446638a3892db25b44a980c5012a025c3e6897f1986047451c89a506b20e4c524496d86f626941ac495392a629c48de8a4892a725b451c838f002e1f444bb8c9100a201dc0298075009e01ccaab835f07ae116479686e112a6062a4b6ca4907260d724aacf7f0f99254e80f8a6886a7062c7234017813202541a980171492097453683850f9e25f474e8ca31a92226c12682110d2a127c04a809b21ad226e04c809b0e661d4c3c58a688bf7026404d85fa8ee311dc698466581fe046a320d01f03b6254229cc099013625443e781db12fa19a474e889a85231f0c53a418f8ff2352a00bc89914e2026403b807500e6014c027809b00a2063c53480172a961bd43c68a41002e257444a837d2295083e3b887ce802f005c1a986370cd24b1452c418f802e063c80e8a5c831f063c52082330c86083c3df8a6d07163eb46189216841f0d4c31b823310c625cc0e9418f8ea6290444c8a7106a618dc03b807500e6014c027805109e6552c0f48291031e0f5c29c820f0422218c3df913f14d914e64499099148a2eb41f78a4885230144029807300ea01dc027835309e6552c44c8a710f6e40344318be108de084419d820f148a4264449418f80a2014c039807500ee013c279954b0ea6290444c8a710c6e063c108820f1126426452283d30db2191c0a48a58841f07a404c80950491063e1a98753113229c431b823310c61efc36c8a6d1f1239b200bca410c6e08cc03b807500e6014c027805103b6268c00b954b0416083ca3081cf03960b1c0c7829114d1063e44c8a7106a618dc04c809b0dea254c53687bf0d2614e439987690f0e063c4ad90991492272c5224017802e2922279c7070c81005e11989a314820d4c00b84f31c4e29a2279ca410466268c00b81db113229c41a986370132026c4a98a6d0f7e3fa42798fe7039e1b8434985390e661da40c7878912b6324484c87ed148a0f5c4e5401783b6199444c8a710c82254c53687bf0c6e08cc52c801d002e2e642df82b51489254e1c589518f9e30c4833435386a622662dc8a5886a729c41a9895300a2014c039807500ee013c4aa954b06a60dec4b6809901361a8c53486f50f1a257447587e3149a16844a8435393ae29b452686a314d20144029807300ea01dc02789552a96)) (q (ReplayFast.packedGroup 6 0x25c53a80e1195647dc17190290eb610bc11881cb0a1d038604a871d14a1025e04a8a51002e28f435583150b9229c40538211047a025c3708729035e1f4422c897507ae2e2463e8451148210549ce40dd92ee25d46488c451d861fb204bc017147a0c540538211047a47dc5d787ab0e6640a41698a45065238b204ac23d0fa2005c51e86ab014e084411e8095012e25d44bf8b891986292418a8cc91a96495c522895926062904a5095231471029e11e8017147a026403b807500e6014c027809b00a2073c52a80a71492037451c859d0362047407086a50d4229a40d9954b13ee29d43e7873712fa299474e85d1144503860e7811d14aa037451c859d1492029c00b8a3d0e560a444bb80e114ba18bc2e48bdf14e2290484c94b714890386148897d1a92029c0e78a5501ba28e42ce8107093e1cac08e8a4d031e025404d84cf08ee038434983570b9229c2070c63b01c10d5e4be8e9d12ee332c00b8a3d1492037451c839d014e01dc03a807300a6013c0288733113627dcaab8a692436076c043411d814e29340c7823d002e28f404a809b073503760538a4d031e08f400b8a3d012a025c04d811d14a203743e8411d839e29540c7823d012a025c2ca829112fe330c08d80f506ad037606e897d12fe29746a48cc30c12047424f80d5099a4d8c520439b94a203743e88a5d12fa3d5c304435788ba16320ebc54b001d050e84c8c84814f01cc03a805100ee013c0298ff7014e29a40eb8143082a0e6c5244143831e029c534835714ea050c5228329039e29542f58a4d0136025411e87d512fa3524269849f12ea2e24765837286af029c534823d0faa25f46a4897f198625d462281cf14aa005c51e807700ea01cc029804f00a229241cd8415146e299422e87ff0e6647dc38383572a9511762f08a58873708f43ea897d1a92293404d809509a6127c4bf8cc3039e29540c78017147a025c11c83151472012c08e827104ea076c1c88a41227e03541eb8a5108a21654303858883af1f2c0eb40a7847a1f544be8e9d039e29547db80a70e6a29d453288151491073e5268571031e08f400b8a3d0132025403b807500e6014c027809b00a20e6caa581cf0fa225f44bf8d49198634c44a584d30a7211dc24f8a390b4611743528a6913ee1dec39986e30d3618dc532445d99421a5c31c80e0873729340c7823d012a026c3e8897d1a92134c00b8a3d093e12a43048a6086af2954526818f047a025404b809b01ba134c528849f0b1216641ab859285db1b8c881414382863bd43b082ec831f0e6c522845d149a01cc03a805100ee013c0298ff7031e29543e28a75083608f43e7897d12ea35246228b8916f63e1c33b896c88bb0e6c5228a4d08ba25d4148445d8f8629d43e38a550baa266c20d823d1002025404d8b891f8a15e4479829087370e6c5268415149210ac53a84270852003c3e58017147a11743e485d512ba266c52c85fb0a7a29a22fdc09901361e3489b86e112d2299229ec6a50ebe0c5a22eca490f6e08f400b8a3d012a01dc03a807300a6013c04d80510f8e3fdc05387d514d225f44ba83151a9231142698a37093e299462a85e90a961e9c29e845d0c8e1b449819130831f1f2c2b8818f0f91175665e8290814f08f4053439b873625fc1484145828a01c229cc23d012a025c332445d80da01dc03a807300a6013c02891610e2a1c2caa58a710bf629a21cdca49184208f403b807500e6014c0278051071629c43e889771922335c1cd83d707d61fb452086e106420d240ed845d2a96192c698445d8f6a1dc4337439b8f6e0f3411e8a49071629c43e889771922005c51e81690fd60e6c534831508a2250c309818b0d561eaa1cdc23d0fa225dc6488e7d14ca0a3c7538a5887171edc0b48b6a86af03d490f42918fa208f61bd8017147a0e041c38a41147229240d8823d062a08e43cb841507ae4c54200854d14e2092453a82598a2639fc1b142498a9a3a84217800f0a2650da11eca69047a29d404c809b049229746c28a710ef61f34372897d14ca35243b288151295092604c809b0bf61dec53886e3194e299211ec017147a29a403b807500e6014c027805113ee1cdc39c8a6514c2329c12c863714e208b42fd954a82270c544bb8975192231143ff84151a463d6422681a907ae31543f6811304171aac66441d790e629620e7ca51149a03763e684870ba900e691d81ff25ad005e00b8a6d070a00e2053c73921f63eda01cc01714da307c01c4017802e048c52c403980e601d40288077009e014c00b94d51fed005e52480a7148200e4028807700a601d40278073002e555c11980dd14da08f453481d72a960e2c5388899039e082a0ebc23d14d21a740538a4101ba29b40eb80390f6e08cc124871914e23d244a88a4503b60cec1ab8d6e849308f453480dd14da075c320423d814e290406e8a6d03ae00e43dc805100ee014c03a804f00e6005caab8099013621a43e7895112fa076c74e8d490f1a413c69840dd814e29040eb80390f72014403b805300ea013c03980172aae026404d80dd14d202ac434869f0736419c0ed8d6f0cd211dc3708d3112c61e1a06ec0a71482075c004853914e1029e01c87b7014e037453695491491037652480a703ae08cc11e80dd14e108f600b81d700a201dc0298075009e01ccaab895512a229a40ed8e6d203e) (ReplayFast.packedGroup 6 0x1a3a130c6a91db6169c02681310f822bac077c5b501dd069e0d385a702661f9c3c981990c2d00360068e46847b486c5a38b1d22d6360c3284235802e00c425495930b4a1f4a107c32915bd075ea6b8b52839f0694084813282470694084812e802b00542c740b181be341409740af802e00c4463832916f6372c20d8fc522fe3bcc2938f9b00fa02c405788a111963c541dd82a5212d047617085bc806f005c656803681c3006496a40bd8ae63bca053c3b30776056c0bf4037a2c64bf201ac4550586343a018c0e1006100ce2f481388063029c5048a1112fa35244ba8a0d006228745c48032806300c401b907a806700cc1b68a35006a4a8c50280bd13fa04744ac81ce814f029c11a411d817a27f41b68a35014e28b401a803325460e045028959140102f60538a2d070a029c51687cf006200d44be8ca3049625fc661897517120db451a80332546297c1ba8a01063e076c5028a0907d600c4019835f1a3a0982053ca0d01c202f450a8031006e284408e80a7143904760eb89f90246288434f811c83af048c510820f06f6170c0eb8a1c841f02f450a8a110aa200c401b8a09047a287424384d1041e239a11eca11017a28540918a210f7e1a7c11e8c11140108f62a880310066035408c8867041f349489c41d7817a28545088031006e029e24384d111ce349405340bd817a28220c7c59b19c502f60918a21115e27f42cd812314421efc66c80bd1401059606a8ca8817b059405e89f9071243dc1078890817b048c5108165143a00d401880330b3e33845008321017a27f41be81e91355059609183f91441048e0918a1502ca1f043398035006e063c30c86230c36289450e831903ae1a04399823d146a1ce451486a918e108f64078e9727aa090a0c7c23d2976075c50e8941118624fc610818f141a048c50a8165006200dc148423da976075c50e893f1842048c50a8165006200dc500823d07322834148cc8b20f6284211eca01297625044fe8123142a059467089f9118620d401a803100660e0c14841d79282230c41a8123142a05943e08035006200cc0eb8a011a1a27f411e82918496076c1ba832902fa25e4504423d824628540b28ce113f21f04686838313f9075e4a088c3024628540b287c108c60dec1be8f1f13f9063e1bd846282cb28b40eb818f02ca28a20c7c673006a00dc11e8381070a280450489fd024a063a11ec291047a27f2148c037006a325450e8673006630ac52f8291140108f601a8031006e1f4c4be8ca31a922f34126823d180e33c434082f71452289450e87330e0e1e9c506853f09a50a46504812584060e4418a86ab106609dc137827526fa44bc02581251a3509d61c886ab04060c5413b883307fe2fd4319936901be012a130c0c5023227e211ec035006e554211ac7cd1459083e5c4846283af0db451a4123824628620e7c463140106ce31882eb1f4e1e842a591950dad048e0918a2d141a00d401980370f9a25f44ba8bcd1a4a19fc3d68e80831f244c50e4165806a00dc39c8b850d01048e3398122823b2f3c50440e18b6a2862053c57113b5026e195931e81331d0ca1e84610101025e14b828f029605042718070812b1dfc6b68077966e002459c407584ea09dc11292f480e7014c4cc9099046a2baa029caeb01e65462028c66d08d22fca027c0ff06ea0ddc3d881871c15007e00b801f0062209a00bca59009e29b40918017147a013c53686a70f7e1f8400b8a3d009e29b41cf8a48809f029c00b8a3d042208f4028805300e601d403b804f0f9e25f45e680992aae352c2b58a61044a089c04b8a6914920c544ba8b890136311404a841506e20ddc400832101ea175c52083eb01c2295407f8797147103863e382610b25025600b8a3d012e29a411e87cf14920c544ba8b890136025453883f1111a114204ac0a7002e28f4108823d00a2014c039807500ee013c04a954b0f9e25f45e680992aae352c2b58a61044a089c524897712ea2e2404b8a690136311446e8c9101c21ccc3ae875f0ffa2f9426e85d709ae198c52c40e180a2014c039807500ee013c04a954b1bc60f5c00b8a3d0d4a029c113831508a21ea40d481d68137029c108823d0135026611e87cf12ea2e2405382110132026e52292571a950266524805100a601cc03a8077009e0254aa5823d014e084404c8ff727061ccca4c809714d21f3c4ba8b89002e28f404d8415225e0dc428f832107de29045d881651cd5026e028805300e601d403b804f012a552c11e80a7042202647fb93830e663e04118808b1492526404b8a6901364c0c38586db0daa296204dc05100a601cc03a8077009e0254aa5823d014e084404c8ff727061ccca4c809714d234548d786468133025c534823d0f9e25d45c48a49014e084411e8099148a495c7c38a75082a2fb204cc017147a1a9418a85010ea618dc0538227050e01c40d787a912d6075a04bc23d00a2014c039807500ee013c04a954b0f9e25f474e809901361e3437186f514ca29c46538a48812b029c11e809514d2025c070811d14ca18c43e7897d1d3a3edc39994990db1047604a8a6900e601d40288077009e014c0708ff7014e084404c809b0e6a271c5cf40e1847a005c51e862f012e1f3c4be8d490d4247fc69840978dc20254534823d0132026c1074095949202545288017147a1aac05383150b92))) (q (q (ReplayFast.packedGroup 6 0x1f0602e88de8f7f0cd45ec47bd872e4d7a15ec7c705791e969e18fae8f3303a41cb820308611ace24b86b2857f01ac99f82bf17e91cf607583fb294601c20ccc4cf203502fe0cc80be8a3b188c39c8bc90ffa266c4cc8e2511ba19e428e8edc8e5f51143f5898d1c4a32f42b583650f9d09ce05582728c6b18cc31a80de8d671c6c33846af83ca0f8c89f45d59cf62cfa27dcb5707022b0a22dc18b0fd509ce1398b56886b0e0463d440d841e259a1e5c6f30de20d5a175c8f907c20172170cf8926122ab2149cd050b190a463d7897517120e1432f85d51ef21342135d3950afd08be146807082a7149c26841319ec22c52077c7bf05d604c46c28ca71bb600243e080ef02a62f9c3db89d308061fdc37082c705861e94206832110b2214c6328bcd0bfe072c5988a87079603542b241cb874206c4a50803482631f040778839039608cc026813102a608cc5f3826b1641072e0778153162220e40e582eb0f8203bc0a98be70f7a13bc3df8b2116762a8c55e839f15fe12a411785370d5a2f3c0258a871d5236dc0ed891119ae2622117cb310b5622e20e5c1530396013409880ef0f822f9c3df8b33045e09ae551881115fd04c609882ea83971ed43db92550f7a0bac07784ef0f7e072c71c88ee83971ed43db92550f7a0bac07784ef0f7e1f5c2d3804b11de0e5418a8c7504ee072c89782311cf20bc428641318b4e04c2130c50f06ad092e2438c010c9a0ac43b8422f8f8203bc59041b3899e0d5a0a9c7bf0b42054c1358291036608bc3cc8260845f06cc148815304d61aa42d087b51db61c7442841b390720a440a985a101de1f043df8f451c7208bc551821b03662aec53d8ab71dde12a441041b38f821ef4077826b052220e40a98f450b4238e4004824b045e2a8c354829306f613bc3df8321177e22ec45f9099179a05f40d982e115fd092e22d8aae845f1efc3e087bd09de03bc148883902a63d142d08e39083605f40d9824b045e250455e82e115fa2c1477786230f650b861708aa11da62c9a125c321157908be2d081531c721ef4277841b02fa06cc7a2883905221f041258ac30c4608ba125c8c3106a16840a98e391e8a20e413586a905260dec3e0824b15fa2a0454e80ff1725092e2d081531c721ef4277841b02fa06cc7a2883904d61aa4149837b01de1f043df82e1150a2a84021821b0e7a092a170ceef09520b8470f84fb0c462a32170c4a914f22aa407f8623195d06ce148815304d61aa407787bf0366002c69989a305c10a4613581530f6a172c148426b81de1efc599826b01de2bfa135c1530d661abc3db8435072a20ac1ac8e6103b61f6410d826b0b9600243e087b510522c8c5968a850c36010c1c1824b112622446658c05243619ec3978ebd164d20ae2e39314905303bc3df8eef10232a1c048c4a9043603fc1c18db722ae24643d780908fb3054c35986af01de2a8a357c6af07320a4a21ac0ef15462bb43df86b304d603bc3ec843515fd1f663e08ae8886b186c77784a91be624fc44084348d67054c2d080ef0f821efc5988b3315d62af47a28e390d66362c551821b1021054e0a982eb81de2baa0a9c0ef0f7e1724414837b0fb20e541cf83a110862ccc3df87c10f7a13bc0778aa305d61ce483f8b2902a6387c583445b965a2c2c5498e1f15910bae3df87c10f7a13bc0778aa304361edc59d882b15fa2a14a4e8abb00860c845d3841505d6076c4d1824b08b64fa444942eb8f7e1edc3da866d0cd2125c17594770e5921160f48c9119ae3a3c1a6839b018e149a421c5c90f7a03bc3df88ef09dd20e63df80ef166520a6414823301de16843df804d02622ccc11980ef0f7a13bc3e087bf04362c84415ceef1f862cdc5438db70e723aaa414c0ef154616843f387bd01de172427787bf0d5a23ba408cb812439026e07f838306ed00c6018809a802f005c4084827802e253a2fec031002e17f2412c031002e20e207ec031002e03f2298c0170a61028600b80a0805300c400b8028834700c400b81a2904700c400b8bd288ff005c018847e903f00c45bc481b802e00c468045a58062005c2d24471802e11c217fc01700620bfa032c01700620192407c031002e2e0a32fc031002e197a3c4c017006225ba3c3c031002e45c215cc017057104f600b803102791dc600b933a8ec300c400b91b087b300c400b83d88e2b00c400b92208db700c46f746d5802e3d721f3c01707cd1b4601890a88d2f00c48bb468f802e00c441144f9802e00c427c4677802e00c46f84665802e00c497f43b7802e00c41db4663802e00c49bf46518062375a325c031002e2332320c031002e404a309c01725f9182600b92fa8c0f005c8ed46038062005c5c845fb806240d22eac03112c1174600b90388b7b005c8a9459f802e41a22ccc03120e916560188ffe8ae700c483b447d8062005c23e453d80622092003c031000d14e6018881a8a4f00c440f450f80622e6a26ec031002e2dd2268c031002e3a12267c01700623b92231c031002e20aa230c031002e211203ec031002e01f222ec0171051109600b884680bb005c02e439b802e210a1b6c01717490d5e00b8dc8863300c400b842485c7005c5e540ef8f821efc07742e18f6a199c24b849505c219a496b87bd0f7e1edc16282bf080a0f34213894c85c31f043df87b501de0e9a148c6a90e52) (ReplayFast.packedGroup 6 0x227c26e41ad8a1e220a0b2c0cf01ae0982076c7470b7902ee32f87d280ef0e4c7e94061846252643ac86d8807f2c4457f8487007e0d444bb403f9fd60046009800b95d602ec59b806100162cc40768b1100222af48c1839501862f9c5998aff0c3629da008c0bb01da2c4459b80111546002c598803f16661a8c0e58bcf11662bfc5438bc50712059201fc03f02fa1f2c05d807716760f740088aa300162cc412f84ee81db1f2c03b8b3b166e00fc0be84ef00222a8c0058b3101de3b242f88b33157a0f7412f40bb8efe03bc07680bb0be22baa0b7c20d166903b601f84ef002205ba05dc77f007e13bc00880ef02de02ec543954915d502ee07680bb164103b601f801109de1dfc0b7918315d502ee0058b3116222bfc030803f02fa13bc0088aa31ee22cec10687d9166901860058b3101de2bac0308b3b017617c48c18b1116422bfc0768f71166d069e3a082f881db002c57580ef017617c46d0803f0022030c72040bb80c22cec575803f02fa0044551800b16622af40f49099064622ec05d8b3701da22cc5e281a7150e0e240d68b1102ca2bfa0d6c03f02fa13bc0088aa31d923f3a0d3c00b166203bc7cf8bcf16221a8c57f9079166503b60308b3b007e05f419180111546002c59881e915d60f5c604834f06f60e240628337150d02ee01f817d09de00443bf82b480c32bac1eb803f02fa0044551800b166203bc3e580770802329c55e8b3503d23a4c49a88b71bc20dec1c487e30b4e2a1a01fcaeb00c20f5c0088aa300162cc40e68abd03d200fc59d80bb166e1bd41be89148177018498183d7039a2af40d6803f167613bc0088aa300162cc43bf80ed017611240d389830d462ccc12fc1e906420df41a48eeb19ae1c0440f41a78022013457f8aa300162cc40778c550f2a069c66787e7150e2c442cd8831211902ee385854d00222a8c0058b31157a07a43d380bb18aa06a422983a10b8e2eca076d3030e1610a4213844118aa0972030c1cd157a0044551800b1662018457580ed0dc20b0c20a8bf716661a8c7648bcf04bd0b0e5758061035a03b432381af275e1c3400880ef240a114417b879b058605364318b3281db07345758061035a0044005814d05de03b421382951a290bbe5758061035a31543a9842903522ccc22882f7058503b60058011035a07340308aeb029a03bc12e82f705862ccc35186371d9203b440642c3839a2af40088aa306fa0c840058b3103d2186c10d824711263924133d2d7162109763d3854b0a9a10cc007414d80de0c4c14785e5280102ee35187530f45018657584ef029a1054210825d150e00fc59d81cd157a0044551800b166207a42778b370dea0df448a83e307ca0c840d68ec5166618dc07789d115fe097c02185a1017616fc6c584571356429410980c5018e21142b785391332018439987da84bb06c4936414d807e2cec0e68abd00222a8c0058b3109de2cdc37a837d064203bc0a6859b105a32120a6c03f1676073455e80111546002c59881e9166e1bd41be891507c60f9457589d11642053454381b10742113c026842918dd05360f489491176332c327861f02990736005801115d60ccc077839507d625e4aa485f1039906b601f800b01de363c0d68abd06662bac1ca83eb0be2460c1ad8be705dd06b659a8aeb00162cc401f8b3b00222a8c0d68b37290a24d445b892b180a13bc0e58ed31665072e0088aa300162cc40f48ec90d462bfc5888bcf150e0e24a958dac835b002c598803f167600445518e93178a263c73e403f80222a8c0058b310f9601dc004803f0b922dac2618abd16222cd40f48e93126a22dc57583f113a60b0c0e58989150d05361c487af0c422112093c73f09b903b6008800b0d46245c12f401181de004458885a1024e1f8a008c011150e03bc760401181de03b455e8399029a2cec00887e2829b2bfc077814d0bea2cda0a6c14d00162cc42cd8f71164105360768abd00162cc40778c571ca22cdcaec8b3281db2bac0058b3101aa2bfc75d814d01da2cea0a6c00b1662035457f8ebb12122f140778eff166e40646538b34824f0e7c57540ed81de3b844c685f500162cc45338b36816f11bc25a409181de1ab429b83990406099c048804b024e1f9491c936906c233f4876866d0592124c239872c8123080c356839906363aa2005caeb002603bc0488b370d521f841d08a8718222af412e8b3317d62a8c3e58aff0016387c7fc8b20812303bc3e5800b0be22af407787cb17d6002c7cf825d09de2a8c1be814d157a03bc5f58aa3150e0e2412e8b3304361f2c57f800b1c3e168459080b701da125407a82f5035a297a005c00b10522cca005caff167203bc5f588070016460c048414d82fa0ca420d814c81232a1c5518be701222c82403c0ef0b1f0e845fd400b957a2bfc59c80ef17d62a8c543800b1c3e2c82005cb3901de2fac00584ef191e1aa40b7400b96722bfc54380ef17d62a8c0218abd07121bac33984ef0b362ecc10d832103b6201c07a858d0b1e175c04f930d166a03bc318800b1a660bd425ac4b52abd20a659c825d81de2fac34f85c304ba0dec1d08abd06422a1c34f862f154603bc6678c8f15fe1bac6c58a1b008608444034821866646ca135c7b1180a34941354497a0e6125c044481187062efa3ecc3832a6238ac80547d7811a022c25f80190461)) (q (ReplayFast.packedGroup 6 0x6c19482c10d0a0e14a2b87cf0832283c32f873b05210b0600e801116721fe41c890730406125c1ae847716222074ab4411d885625641f58821052a047443782c1102d125600e87f915aa10ac6608b21088a006c14e8491966a00740088b39091b46a457f44739b0a2cea235c45d104e234472383e888af040c1b9818705b111263e889751966344c0d9433986421f444ba8b89188a45fc4bb8cd71922232c24d8f2f06e638845428d131a3e167c16c41d986720762219c75f24f50fe63178bdf0f324c4a0c6c315089a31f48fb818d0ebd0fde67e8d4484871f147848ef5001e090c70d43c3a2a233121d2c8dd19ae27445888011167203541d28b31071a1eb43d885530aaa38dc068834d07c60fdc59b83c309060fe403286ab15450f0e62c83c287f3076c4e88477090619c41cd805d0dc21c1c29388f9166a06e436386cb0a420cf21fbccd7162203540088b39071a1ec41a681db1c6e0f8c06885550aa61eb46488c5913a20e9459887cd22be25f44bf83c300ca0db41cd8bcd198611dc55185270fd606dc37086710d422ccc33f867b098e23f40d143c38cd62c421d2c38d074726fc3e943958a96153473c931518fa06340d78ce511390d26543838d0dd62c4457f83371b720c844bb8aff1622316466b8ebb1b5a2cc40ed86ab1c2d0cde37087090e322cd4598861d241a1f4a19ac38f204d0c5e4bb909915790c2e5438ad5070e54c420d832905f335fc01442dd8406429c336851123de51c212fc63526d1094e3db880a832b0c4c4b5416b86423fc20b1c07d115503ce073863517e9033686989d281730c54a5040af92ea2e24622897724ae084c05740ab8d560c5444591f681233cc4553407395860354546405397ba4dca024c63b0c72037c96e402b80921864039801309de156c04882f90c6e161400880f302fa00ac0298b431af62d042a881951461014e015859b00920be400886370122004c27780730b0a02ac05c402b80920be4008855b01e60244039802b01de3364576805301732b9405c8af280a718e431b80ef00a6334c2f08eb8812301242ad862f04bd0126015855b01220e5402485c304bd0126077802b0122460caa480730ab6004c27780cd16862c8c5448011009203cc05a88af02fa2d043ec8aa4819b004404880730056004c277855b016a161405540b5809222bc07980ef19b255241ca91e5016a16b430581631d7d02ae2ad80f302fa00ac02488af01de55241ca8073002613bc0c580ab1db209a40ed80b507ae36343f640b586c20d640b58cfc8157156c079817d0026094c277409180e600ac2ad801309de03bc04880ab0b3602d4008804901e6334c2f08e5102fa450c18584b90b0a33f457680cd04a7266c5bd40cd831603d4015801309de156c76c8e2904d2076c8628836815702ac0488aed15ca02e67b88ae8815701cc579409180560be434f855b0fd201cc0488d951d0e01441028ea7002101ce015855b0669019e007854b0bd23aba029c5e9078500ae077802b0b1e00ac2ad8053115e097a029c06700a6156c00984ef00e60ad41a44073802613bc2ad87e900e6154455e8abb01e60b740be4073956e2b1455f87e90ab6004c277801101e605f416e8f710f1d019e00880530ab6004c277802b0b5603bc02480f319c61a8c60d817d250e166c1bd80671b6a02ac4c689871b1a38a462287330e921d2c6e58ef300e6405430c902c8157062c9439235117a29ec55d841b0aa24822039c0ef0d46338c348869300e60064115860f1a5501ce2cd83170979019e31b875310c640341b39071251e2f82015c55b00ce00ac00880490c6e1a8c3a984908057156c174805300ce2ad403985a70fd2156c00984ef07f20e8c01580b880e7004c2ad84ef1dbe004402480f30c6e05f49438e73213222ec4cc837116f60ad439982110199019e55a855b002613bc033858500e5019e033855b11ee097a033c0530ab6004c27780ef00220124079806702fa2ad41d283f70fc1014e008855b0092014c34f80ef096d014e0778beb0ab603cc0be8049002613bc0558c1b04a61ccc02942538c5e1a7c07793591f76094c02840ab8ab603cc0778beb29ea05f419b801309de02ac76387e9192242648a4405380a6266484c8ab487f305f415a84ee874307a44c4439f8f8212321cccab701aa2a0219bc0490c5e0cda1bec9a307a10d4643a84dc86930ba40be433781e64b1432243358186097a17cc55b04bd05ae8f6806b02d50bbe62f8a9c801708c400985b900150ba607980108297052c1e7423185de169c009800b04622c7454982f9155e0e0c177859b291a0ba46c18b0b00862cb407f8d8901a6004c5b380c9168e27a4079817d230e32641948fc52412176c4608573198621f40d0811a85f30b0c4578af685df004c11882ef066a0b0c17c801316ce2bdc1d0817d07ee1f9a19acac901de3c3218dc741042e2e9a17cca9315ee0be41cf82310056356217ccb0b05d22d1c1188b1d01de2abc4938cd915910bd62a2805d12010ba61748af685df03cc005425f8026097a174c013001616d41748b2d161603bc58e804901e61a7c3178beb18222f3c55787e11592286c549837b250e084407f949a85d30fe4161c0130462097e024800a8463004c2da800a83a70ba40e9420d8c6611ac33341cd866a350a0b1ccfd289e31e40b1844e8397) (q (ReplayFast.packedGroup 6 0x21bc221844106b248ac93d800c822702ec59b803f167a054408987650eb60b1c3d4869d028d044e2a5854d001e4c545e0842d061a541a013c03f167a166c05d8b37007e2cf418a82c70492004459c8673024a1f3c4bb8c91028e1d54089811d0a96009c047414780222ce41248352827325dc648845a8227004459c82c7049202ec59b803f167a1f3c4bb8c910ce60494598861b07220c543aa82530f4e047451f8358807f0b1c1248011167230bc0088b39058e092401f8e46811f0c54ace403f807e1ccc5bd8ad507d6004459c82c701762cdc3ff841504921f3c4be8bcd02262a8c09c808f03522a1c1c9844e82270e44089408f80222ce416382490f9e25f46a48ca312ea02ec01f87330ffe10843fe808f028e2bfa09ccc550ebe04e20a3c04322521a3c0a382ad0da100fe05d8b37058e09240088b390f9e25dc4be897512fe32446a48cc3007e04743cb8a870616079c29f8aff00960e54551804309a6127c72386e104ba4ebc0cf86150c1a046c07a858b1b15079e0088b39058e092405d8b3702bb39b43d3413996663b4c59a411d87ae4c5442787ec807f004459c82c704921f3c4ba897d194602ec59b89d105ee0c4c18a830d15462bfc09c811d1642051c5438393092a00fc598815d16663f0c2d2415d8d3a36543d0822b0e3649ec3db8214828f004459c81151eb603fc18581db198a0ccc1f59512827302ec59b8315009a0c34189801116720b1c12487cf12ea152c2a6800f262a01c40d481f1061605042148cb6823b02ec59b830d13ce15c457f831515460bdc0088b39058e09243e7897f198625f4651808f13a23abc5438f5b00860cd41088217043600a4599836f0f8e046c662927b02ba2cc40d081e710fa391c37f836c811f004459c82c701762cdc2118801030a1ffc3998f11164205dc12487cf12ea2e247e2837715aa084408e808f001e109c14a90b0823b004459c82490f9e25dc64887ff0e662cd451b8b330f8e49ec22d408f858e02ec59b84231002175c7888b210a963abc543808f030a09247e28ad507d60ddc3ff87330bca2ccc10d8aa3062a31f412e81af0c8d02ee163824900222ce408e8b3d01762ccc3e78975188a2e242e18ad50b1e099c31b8415084e10a4400800f02723c440c2814682730b1c08e8b3d0b86099c20a81391622004459c82490f9e25d4622922312ee324462c89d100521544a4f84490dfa391a2f2c6371e2203ec0a3cb2106ee1f1c0a3413980222ce408e8b3d058e092405d8b330f9e25d462285c304ce105440085d715aa109c214800f27662a1c2f28f1102722c822f2c011167209243e78975188a32e49118d251712274401484d1178603fc01884a115fd170e0088b39058e047459e82490f9e25d45c48c4512ee32444e8841b065232e4779858484cf004459c82c7049202ec5998ad50b1e208414785c30f8e391c0088b39058e047459e82490f9e25d46228b211962488c78884cf12ee324462c89d10dfa1bec1ab949f04cd170e56a82c701762ccc2c7863707d635041998d448b5b291c34740bb80222ce408e8b3d058e0924626873919aa061c3e78975188a25f45e68ec516622744911900515aa256455180bb0b57086c2d3cbbb0d1d166e1488b3282f705ec0d042918f8626148e3829110150476163811d0b1f2cd40088b3904923702200c7c304a626148e382918ede003a08ec40116621dfc148811d15a9100616380111672092472f42c780222ce459d8ca708022cd46c28b31058e163c2e48b1115fe40642438933178a31944be85670fa60314a8a458f96764ddc59b42c7967636146538c0b058e36022a2cc2906172b545c48c4500222ce4185832922fd131e07492d707fa1ef224ac1b10b46171c727931518fa0132124c4b706f6004459c8387070a2bac5438aa30362125459b8239062a31f498a854d0492151224ac01116721f344bb84951d662cc224ac77f00222ce45758387150e12dc1c28aa306f61fa4101825f092a2ccc62d822d0872144498a8b86892b131c0088b39070e2a1c25b8aeb0f9a25dc6488ad512ea31141c28aa306f6401459e8291092a2cd22c2cfab099e181a2a2cb3d15460c5425b837b00222ce43e689771922044c0e287a682271ccc08945218126133a263c4b70a42131c598895915d5131e0088b39098e12dc290801116722bac0d883eb18fa1f3472e8b368a6f0db441d452180222ce41c28aa2898f0e1c54344c38c36131440d44b780222ce41c08abc896b193c1a287ec892b39f43f78b3707ae123e18a91a48487090c59e4207867e081c5758315275e25ac5d7800e88fb1f1424a435d82c20f9a160c0112181077e599897719ae3244190848f00222ce459e8975188a2e24190917f1a0625dc6488f2f18b22744160821d03be415423e41df95d627440088b39167a077c5518975188a2e24190917f12ee3244797897d179a3a743a684c5048a32e43d684151c422a1c11c8b3722be1b543c542c193a2004459c8b3d12ea31145c4832122fe340c4bb8c911e5e25f45e68c5914be2eec142c4cf08c20d5c4328d130fd6415427f866b0209077e4ba8c4517120c848bf8d0312ee3244797897d179a426462c86af04363b4c5dd84dd113e0a1482a81df08f90a764ba8d2512fa3a746ec8a471e0a440a148c01d00222ce44e887f9102a0a743b28b210f6e) (ReplayFast.packedGroup 6 0x27442e489d316220a8424387d312ee332c62c8e991bd619da066c01116722cc401387330492033459e87cf19aa25f44ba8bcd188a05045998753028d05063ff81870c363a5452784c50d1d0336013875b0eaa2ccc0668b34815702ac239411d862a082a055c0ab166a009c39980111672003455e89d104920334599875b0d3a161c59e8177035233543e785d712ee25d44bf8c91213231145c48cc3222a2b5416986170f560c541898e470fde2a8c96b86f107ca2c441b6887d03424344543859d0fb6044e190917e819b09240088b390f9e188c12480270e66004459c800d157a25dc4be897521322f346228ad518ce4f2433c8b21094e090c66a87ff0177061c16d868e8157190c3bf802700222ce40068abd13a21aec8a6863118aa2cec0d482490f9e25dc648909915aa10a43f783d707ca0f8c23584511a8213d43ca8313040e19a2013c00d157a009c05d8b37019a2cec089814d0156050459a87070c6204744bb909915aa350468a86d71346025c1e7833b16da19ba0a0c0cd167604740a281411666009c05d8b37022605340558aa3019a2cec0068abd12ee25f484c8bcd15aa3b4c59e881310de264430693ae8283009c05d8b37022605340558aa3019a2cec0068abd00222ce434e85870f421e8c2a6831300e23d2456a814106fa407a0a6c0cd1676051c0068abd019a2cec01380bb166e2cc408e897721322b544be8ca3022609240a28d1502b20a54147854b0a9a0974007807105ee0c543cf814115460f3c0f4824703a61edc10d814c82b334546a08b3100221e843d382f7062a2a8c35a81e9048e18dc10886d7012e0f3c3db833b08de1a6a0a2c0cd16762dcc08e411387ae033459d82490022370c59c40cd804e02ec59b93fd019a044c38f879d1ec5044e783879f060502ee01380111672003455e877f028a2cec0ac8b3501760eb41f8838b1b0a202c5988b3d0c3a1b8c20581511bfa46e43e78cd503c607ac4bb897511ba044c8fa821917dd02ee05d8151801a12da05dc159166a051459d80111672003455e80bb15461f3c4bb8d8519963a4c59840bb82b22cd40138011167202ec59e8cc1088a2c842468b32817705440a28b3b004e173405d4159828a329c59d415180222ce41bd839d0a8905162c78027001a04744bb831719222b547c0882d0dc21bd459886310dae1b6414a87ef07ae025c1e7833b041a13a45b6800f0cde06a41e0826504c6112a04bc295051e025c00784df258e051208ec2490581043618789d2817731a446a93190899009e0088b39001a2af41c08026807f173c4e985cd08062e1a013c00d157a004459c8151167600fc05d8b370a96079c01340bb807e14fc0088b3901762cf40a88b3b082a003455e877f189a2ccc160897712fa25d418b8d49188a2e2456a87ff226e200465c81e708161d0429485490c6e0c847798dd515fe282c1b884d1005215e43218575236e132c0e182510c5900fe05d8151167a00fc59b82c100222ce459d8415001a2af44ba8c4517121ffc4008cb90e82175c1908ef31baa00a451981b1023a185c2d1810c807f004459c8151167600fc0ae415182b205440668b3682a302ec59e841527fa00440a88b3882b302ec59e841500222ce40068abd03be0c840f38ad502de0f5c634854d166e42dc3e7897712ea231c6228b891e2a3bcc7d58cb91baa05641a8817e82df05bc59b8d931622003455e832100222ce457f83371e0e1f4c4bb8975199631645c481f116662efc55180b9069107c634e86a51662455455141e7884e1c5a0b7c011167214fc0b7873705da361459841df80222ce42a58549166e31a40a840bb885610bc2168ad5001e02ec6c28ca716620a4459a8b3303be2cdc371873505222ccc7908b211b0a2cc42e48b11251a2bfa0efc54b019902ee0068abd167642644bb82c0807f004459c800d157a110401f842b15aa077c7cc8b3a807f2cf405d8d85167a004459c803f03ce2cdc29f82f7082a003455e89d116760c843e7897712fa25d46488e9d188a2e246e788710f1a488c65c8ef30df606ca0f3c2e5001a2af400881e7167102ee01f853f05ca004459c800d157a02ec0f3c3150a961e7c3ce8aa3001e3c1c2148b3b1e922b5205dcb3105ee004459c8b370f9e25f474e878d0f161b8437a873908162cec59986370db20adc4e9403f8882004459c80bb166e00fc59881df1cbe2cea0efceb70fed05463e789750227311489b816e807f11cc0068abd00222ce401f8011167202ec59b82e5082a003455e8b3d189a2ccc3178113061e0544214819f95aa0c5c3e8415180222ce40078515185e047619080111672274491192d70fa22c444bb897518b232445c48dcf1e5e375477982848227004459c87cf12ea31143ff8a2b081502ee05d82e50bde2cf42eb8315154610540068abd00222ce46238fac81770c545518313088e110c0088b39001a2af44e886170c224b5c59d8b1101763eb44bb8c910fd63cbc37085fd0f422cc434e81de8177004459c803f8856009e7cc8ad4801b02ec59b82c70492004459c803f167a009c551800d1666086c3e7897712fa25d46488bcd1712349408981510bae17ac2f78b210ec60c3408e8797150e362c7bb4151902653cc39993c91669044e20a842b1755003601380bb166e00fc59e82c70492004459c87650eb61f0c2008113061a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1edc7a145979df6195a111c7c70445163e035903a801b533c006457b8b8a00322bcc5af001905260a4800c829f053c00644e189c200322a4c5e7001915162f1800c8a6b178400645338b760032294c5b7001913ae275800c8a1717cc00644ed89da0032272c4e5001913ee31c87c7003212e471a414b8f5e052a12cc50b04b104f6191813c847b190c11e447198260b9a000c00108e105f60be82e682270e04089418d8722063218dc421063502de31e80b688ff470423f40e399fa038a064c555019113d646d82d089df3c8c16944e9a3c20b9a26fc53305cd12de3e38dbe82cb1aac92440fd8042059202ac05501f901960118064895b0e444044495804a1e1a248c0230ee112360378e5688fb0e4c24a42238c724d12045c08b044511b6281846c88e70e443bb42978c6e1fd204bc297012d11ae38985b088bf1f1c79944459aaa0cda1d2c253074908b6317822c88874c0417144419a760cda217d4c7055910b649082d2881b3fbc121440ba81608aa204c897066d100e7c48348880316cc006407f96be01fc17341998c6e0662104c3871515038e03880e3285234fc1044009801242aa1e8c00909f50f0600493f885c3002417043ab801210321d4c0091949083e004820e802f002400b43a7801243921d2c00913010e7e004840880d30024034438b80123c021c4c0092afd0df600493ea86ef0024a17436f801236421a8c00907550d260048aac866f00244f2431780122bd2185c00916ad0bb600483a885d300245ae42e780122d8a172c00916110b8e0048b2a85a7002458d42d180122b1a167c00915210b1e00487c88587002435b42c180122d3a15bc0090d610ab60048b44850b002435c426380121ad2118c271073a012a0c7c33b079d014e029869082fb2d449458b468297187c31083d8828700249898af481df34142c940c380122d8c5ac8b4716be2c746c191b8816b0cec0a5402b8db2025c36b401d83060c62009c46312ad002e0048af9208a351c57a400981de0a1400485f1050a00240a1826302fa03bc009800b23065524277802b161e2a0c00e8a9f1dce0ca422f838306e623047148881133625ec58a800d01862c6489b8b170c6e02d200ec00b00561fa407782850012304400986a717d63bfc376400984c6002c128802b0026002414282c3115e519a004c00d050a03bc77f8251001208c4015828505861a8c5e78a83003a13bc131817d1572426445d8a9f0712063ca988b0e831f063c161414382862bec015800a8287094c27782ad15fa165c142826302fa03bc00591831f3e4a1c55b8a8108360dfc0a142ad850a098c0be80ef0026002c7cf85f10b4213bc3f18a81250e2adc20d837b2132481a148c5b9001902fe8a180bf20b101263dc8048850b002c015825115cd0a061288ab884cf072c14042658b820032131c25105d1094e00e800c802b0a3c1e683d10f720ceca618b9908de0052078c0f1001909462da800c83b318fc0ec42499e6e01c206dc0db069d090e0be8ade845713bc5b24219a3be064a106c33d0d91082e31f8a72829b16f4193814c840f0fec32e956e83e31eb43248d5683bf18cc74541a1a36e19d42bf419f864e149a0ccc7c70d2105be85080a682bb1ebc33a815981ee19020aac3eb06660d7c1ad83910411054637982af08b1051e37983df08b105163258b7a8283353489b400d801a2baa072d3610b1102ae0cc877a807f462480f40278952004626789e309f100360068abd00222ce41c0803f166e004459c8141166602ac59e80270e66003455e89d10f9e25dc4be8bcd028a2cc4072938319ea051c59a88151e062c840bb84ab095a0c84171814d8ab2232a0a3c7cf12ee332c9c2897d179a3a7446e8e930dc646e4362878512360b3c7c6833c828b009c0558b3d001a2af40088b39007e2cdc0a08b330f9e25dc6c28b3b213211f459081450ed61db4007817713a21ccc4be8bcd11a60c8425589751a4a2e2474e8c911b9e21c457f89a117f212a43d6857b0f120f6437d8a46828b02ac59e8141166600fc2488b36828302ac1488b3c819b01bc96b40ab801a2af4013803f166e050459d824901561b9459a86f5166218c40a281470df61bf4066814d150e05440ac92d70b96171c14794c307a20e9c29a919502aa5394811808b03524ca44b54159950e09240088b3913a22c443758db91b4625dc2a983a518b232442b38f2f073d05460088b39001a2af41eb92370fdd05360088b39001a009c01f8b3702822cec12480ab0dca2cd437a8b31028a051c06681b11cb618c4228844f05ce0e748d59329298614d48ca9022828f004459c841503ce31343b38b32828b0924008819f16710506066813b93a6100c3fb40cd80222ce43e686e101562cec01f8b37004e1ccc0068abd12ee25f44ba80cd19963a7462281af16fe1c8c59a8b311d26384c89b87750f0a291c0c382d102c61b7a066c6e101562cec4ba8c45007e2cdc2e789d316fe04ec59a8415226d02ae12480aa807f00fc0a080cd167505062e7871e819b092401f86e1015700447238b38807f2bfc0068abd00222ce40558b31019a2cec0a08b330c36054401f8aa303d217245888c3d180100fe05580cd16762cc40068abd00222ce42e4803f16222a1c2438d5c8283003455e801116720e040138753166a02ac0668b3b1662003455e80111672) (ReplayFast.packedGroup 6 0x133c26884dd114a30b4065834503c607ac3f682210602263478c825710ae155c2ac801684af1eb42b9810106f21fec2be40cb85d232c426788a509ba0b9c17283370dc2032c12b865507c60f94665830106da256c2a1878c81970b9c17286e1090a11ec25e84cf066e0d5c1f287ed131a3b64458864f069e188419b84cf002e032c1ab44bd854250b225ac90b0a7105ce0b9872686ff332c64884b4825f04bc0cbc2e1078205ce2f089d28283329c83e412f8f9a0e045b98ac8816702cc06dc53322c102ce06d82e101660e041298acb23a6171c1e0837b20fa4ae439481410b5e06ac35581730866262c3e384bd0dde04ba0b9c197025f05cc097414186f60f0417085c70166474c1c0825301b641f438e842d07a205042d783c082831c6418a81e7250e2acc8d2841515921b841eb87ed131a261c2ce88c515760ecc2a885b881b702cc1c089b905c2094c56586e10466036c38391610e1e4b7c0ab85cd1591036e06d80b30702094c565837b0782474c20a841b1566050439481ab07de113a0a0c0b304a60f448e983c125be06c42e489d32731036e17080b30702094c1e88acb23a60f041bd80db02824b7a06dc25315961b8418a871915921ffc4cc8c910fda0f5c8d240b38b8e190c17083c106f60b44190837f059e094c20585eb062a1c64394871b0e0e0b9c0d585c507a2055c16783370dc208cc11c81e7048642641ee923526aa21b44cc8509131a060413d827f04fa1ffc65c88b1099e1374361885b1106215c0f785990166036a2f5c72505ce094c174840b05a20dfc16785c70dc20b841e0837b036217ac00783090bde266402f844b082a44dc2999161061517be64890990fda090c1eb8427089517ae02f83c105c2171c168837f059e094c20582e90e4a0b9c2f581b106f623d42999161273117ae0bb83210dc210540f3824321320f7491a935510da26644c6913719723eac458830b08c213748b08879113e055c6019025069d171e12985c68bc30c3c16494a08b8f0f042e383811b0a517456445cd8f9a25dc4be897519223a7462287ed22be1e1491182ab0da91726205873705c20f041bd830f059224b422545c78816171c17083c106f60b441bf82cf036214cc391916105ce09cc9cc86e100de0c3c2e28f648b8f0b841e0837b062a1aac2e382d106fe210416745c785c20f0418a837b1082474a2e2c4150836112c98182428b731b0c42b405380a6269c12e45658d42167422f87c726b20894149454587da4b5a296c59d0e5514160b1830089e31f1c8b7446f89d61b5a226cb4d0dca2d42208d1d305a20dfc16743bb83ce0f3a1dac52711fd0c0e31c84b908e90976294853300e105162a48545001d02a6370825101520c5c2e38d8505ce16dc0a283eb04ba0bb629485331eaa0c0a12ec69d04b909360218383049909761f5833304a614a42998071062608143cb94292a06248c8f6825d27ae1df42968400828b0c5c05485c71b0a0b9c2db82530456051418586e105a20c840ba85290a664c0c038831306061a7435582c10692086c1768bd086072ebc3d581e706050e2ea158fe282eb0b44170837f0d560c541678baf03ce08e20adc629089905162db818b06160cdc370873300121a742c387a30f4205dc189854d0c9601c40ab83ca826f105411c40a984a608ac2e282e7071613c418b820f0486094418586e1026e05d434e8587028a18a431586bd0d8218bc34e841b16f60b4c19b86e11336266477088c707760ecc0ad8667079611dc28780a90ac905160bb83370f66215c451899b076a106c1dd83b302b605141e543b590ae266c35f8b7a82eb04dc121822b08360c2c1078f970581059e98a854d1d5d04de12882d30aa20b8c121822b0b8a0b9c1c584f1062e083c18586e1026e059c3da87c70582106c294853300e20594189834902ea2efc408837b234a0b3a0bac8bb117e42645e682d10b924b820b3c55105c614d40b384010a5214cc038846f0626164c2c48d670b3a183c73b93d713fd059e2a882e30a6a083c299824308360c2c282927d05a2164c2c684b7024a1674160800906920b3c1c185e0826f0b4c2a882e30a6a090c20d82e706160f5c0ba813702ce49f41da88c91c52389420885930a0a1634168859d096e09d416782c110220d22208c7b50a5201c40b282c50b7105d629a824308360b9c18584010a5205d498a846f08220b441629099117624e429787b502ca16e65fa85c9069114be2c985890b3a03d4167837f06e511be23790ee8a0b090c09b927d1a321634464859d116214bc16744f1862e16e42db8d8505cd113631580fc85db1054228844d03620bb21adc35b06be080c1a842318802141427841898676003c0c489730b99021e18a8231010d179e0a784008bcb087495145e380123f7a2f0c41b1ded099e16b82668b9f18bc35088ec840f1aac1018c83040e19c22e6c0f107a9172634e8ed30581171e1c585c58dc204ec18b45c391a61a5a2e0c63b296d16ee5948b270dca2cb22dcc30b05d21b8c15645b786161b9417445b58c461d1461b45b39a8202d22d8c66328ad16be8e9823905c110ce6728432809318bc02444fd8f0a13f43c5414b8f5a052a180c6df060108f635d823c80030c94000418d8d4a0632135c7af04d502de25c80b68b4b12a42d243f98d420fe2015c20b00551686372872e8b37)) (q (ReplayFast.packedGroup 6 0x3621a1c7d12aca25f2135c7c724f5008e66580230eea316430e8e990b2a232c19384950ac60d0c9d040ed92ee232c4be8bcd12ea09ac4e183af01d900963048368804737ac28f4021804a008401191fb1371102620489b88aaf32b44e6452f9bd61dd4815859506ad147e3ba83568a1345fc33244ff962a2b046738a8a89e32c645628ce7151d0bd68d382f489c7107c34744bf8a6a16221decadd13c20ef41948ef30c12232a25ec1c30441125e27f8e1882a712040a940e58f8e0392223cccb18b2232c84f8c00887f186c3c040bd817a0b662ed810305b1004e0098750885b0ca47798028882315cc8db43d984aa0f62205c1870d1d0c96721892321c5031e06380f7022d067e192819e87a31f1c8a1858d097217046824095812a053c62a41c98e6607221e3c54322050ec6198853886df52045b042e18f8e1efa031c18700c50b167569486857702a418582e5055a0b4c0348dab0a5509be0d78447171905d6294825d262a0c4c386894308a905c667e930b010904ee3dc863f0c7a1a32091c203078e125a015c02b16f902ce1f5810d1c5e079c007814f196d02560a4837f0a3e03c2019c09501660b8c25e82d1064200cc20882e107820dec24783d727fa0b9c12e853304a20b1415d842d0aa2048c70c83b11dc218644c687f101521b745d6942b06de285c156412388ee285c034409584a60b841e084bd062a02cc1688321006610441bd813b012a0b9c0ba848f0472105409187a70a9a152c9818243213222ec1bf8535097e14bc12e85332179048e2ce8239091e0c5462a8757087e17b421481230b163abc9c381710fae1e4c137437f89da18f436b434f8c763a9209dc37b07820b842088033097a04ec0bac6a5062a08e48fb88410ebe10fc2f684f08277102c05982d1001205d41218e4b01660f0409d82e682eb02cc25e83c105c20c541bd81751ac20b9a0bac40b0166002416084bd078202a41e882d100660d3c0ba82ac869f188c1bf893913320d3a1e9c7b90c7a03c41e944bd814204ec1e0447b851e530c0f385792831087e4e1821e8143094c050442f91a6087c3128526843f234c33d8679043e203a0b9c8d3101e1a02050c0b305d20b4401982e10782102c050873304e61ce41608173085e0b9c31b82e90dea1b6413c814108f512162ce82c888f7090c20d886c82e718dc35086d708f605cca15447b8c6e199a17ed2230ffa17ec3ff40a1881602cc17382e505d20b4419b82e1046611ec2a08543090a10bc37a87eb1eca26344c7842108463b6474e807d099e1e1445582fd00ae0a8405092d700d11216059840b05d202cc16882e71c96090c20883c103620b841bd844307a202a473e8f65131e3a74a8e82f70a52171223dc0b305a20b9c205841107820ba4170837b08f508960fb822504dd07660fb822503b10a4e2ce89e70a5a1f1c149447b9c96090c76680a90dea110c156446f861e0fb41479124888706c422181e704ba0fb447a444389d6163c12e43f1914e247417e807900f617721b2d4a50d01069671781410ece079c00781a5021208060a7819c828338bc31b820b0dae13ac27684e503ce003c98180b4824f1d04093410d8c6e1d9c23740b386f60f04170841102820f5c24780b304a210b2059c41107820e041b28ab305c20434564820102820f5c01992df0f9a25dc64883f1088616743f586f5258610bc71780b30d42079c007872b0b650fc63e689771922457c62c89b922c60f9c1bcc2a104b90d961bc92df04a210b40a08381021a2b241f083df05c2094c565841b040226e420887cd1a9e25dc4ba8e530bae3244622842f22be1ffc911836d0e66072c2b28442821b05041eb82e1082204341e0413b806604ea086c10d294108061c0825306f20804148929e84030e041f88ac904020d94038815704a62b2c1bc92df20fe2b040a089b90f9a25dc4be897519223a74622915f200a184c71d83e687e308041b2857b00e10d961c0825315960de483f8ac106ca0fc41e843658c620e041298acb06f24b7c83f8ac102820f5c4dc87cd12fa25d45e68c4511a64014a5a87ff156610541b284231a8219ec3408bbb09a2189424f8527014a124c271847484030b841c0825315960de483f814107ae00cc1e0830f04020b2c23d83d1051e545a23dc38104a62b2c1bc907f15820fc63e6897d12ea2f34622834f869e4f221bcc2e102820f5c1bd8411091e0f021a7c3650ffd0d1636b828709ca01c2164c9e70bf105ce2e792d682831f344ba8c450702464c5648253159605cc20883c106f606c40a087ff16f6105455983f1089d072e62286e71e2213720b9c2e108220f041bd8315234a0e041e093fd23262b2202fc64d0caa1884157849080670f04170841100660dec18a805f234904be3e3810700761632059c5e90976450a019c0b305c20f040198bf102e500ce019812f05ce09443d680b3025e0ba421780cb80d2367a019c0cb04a6102c059812f05a210bc17083c106f60ba40d881730d762fc4173837d068a0b4c019942d0dc20a84037830f0592112c2e281e7048642641ee94cd26aa21b44cc8509131a488c65c818120d6072c141434585ca0ba476a82e684af040c0808016832f150439f8e551961032e097825308160b8411980b3085e0b44171819706420ba419b86e105ce3b147348c45171234947888cb12446) (ReplayFast.packedGroup 6 0x4b60198001074e02a416982e30aa208ac16882ad004601a4096834906420c5c0d88315073a02e429485c5260606ac121412d85220b941d380a905a6154415682e703d2318c2fc834112290006129829104c22c7458f8ab900662c4c4e480230fa225dc4be89751922335c84c8ca3188a2e2482f8ad10dd22a7cad28e8f243241841ab8001161e16740268d031a1644fc57384cf018a0f5c0d88515025a4ebc9ae400185222ae458e80330fa225dc84c8ad10dd225d46928c4512fa328c08a8afb05222c7455c8c9120be335c4e48a9f2b4a3a3c90c906100020d5c36d802d0a410986133803304c2008c134859d05261f4c4bb829721320bbc1338033004609a413082930fa625dc14b909912ea2e244be8d4918b2332c1d18b0d22aa2ac21d1c59d0f8e14d425f833907a2127c07a8acf257e540429f8eae852f0a4462c8ccb168e0e8c58542938f8e1d4c3528297069e0a4a1d1c291274e4192134c267006609a41d18b491646344c43b82d90fa225dc4ba8c591922335c6228b890dce527c24d81132a950e8e1348267006609843a9802308121f444bb897518b232445c48d2520be3cbc1d18b2f103a3e3c1908877074b115c0a543a38fa225dc6488f2f20be25d419583a301720fd41eb89b287471f444bb8c911e5e417c4ba8b89188a316466583db1d323e3c08983a115422bf40f48c6313de03f21d0c7d112ea3494622809308910cae5748d25171231142a88d130dce024c1b6811309b909a61488033165a360c636426795962afc01187cd12ea2e2413387c70b3a14d419c83d101ea00cc62942678af2398c55b426184c200cc01182670b3a0cac0c5826923320bbe1778ad684d3008c130803304ce0cac2ce87c7073e09a2195c29106562d621cfc6a5020e00ee01d83398a6a1632195c291168e27a42ce852f15c20bbe29a83d084cf0d4c133426983161f4c4bb8ccb04d219f4ada426785220984596916b10ed09863e6897719960bba011c2530522099c3e3802305ce0ab416882d3059e035413086370ea60b940198927062e0d2435283f508be1b842df839e84c30a4401182cf05a60ab416882e705ca0354185890519f23aea011c29100660cac01189c916262a0c58e832115f61f444bb8ccb1922335c84c905f01a22b44573825b153e56947478659190227bc130402385220cac01186370ea60ce45a38a891a12339c1ee832d15ad0ce613380230ea618dc19580330f8e0ce41d087d112ee426453e8a7f028216fc9d4830389da0c0a1d0c6370f8e035401987d112ee31646488cd71e5e1eec18f8dad03e22dbc2aa86030acd0ce61488a931b06035469087d080470a44019802306a62d1a011c32b00660ce40c584090fa211644bb83e51996316401185c886730a4454980d507462c2a195c2910066099c3e3877f15922afc5658ab90fa225dc4be8975199631646a48b8905de18dc3a98ab71bf20cac352845f10c608442df925715650cae55b848714f615c43398a970b5e547c6f4851711f6238425985531a710bbe55b8291157e2b240c588bd1b75099e148803305de0b9c15682d105a60b3c11582e3062e099c3a9832b06920c5435283f50f52191c034854b035e0ce4498824286730fbc2fa432b924e0b92133c32105a60b8c2a882cf055a02a418583a704ce232c90487fb23090bbe14880330ce60cac31b87530c120bbc58e87d112ee42641968ad085df0a44304803305de27545a3833916910bbe3048673065600cc1778a95074a2ac41d087d485df1824339832b0066182c20487d112ee25d46488cd717123494797905f0c1a0354177832113122ba40f88dfa8c1b2a1468982d9029621da177c0330fa225dc648875305de07141fa460b852252341488a9301aa182a1d0cbd50741182e14892a516151826339832b00662b2c53d8abb0fa225d45c49531156615ce31b8753065b0a1c12e432b865600cc196803306a50ce65448b230aa203fc19c432d852245aca46857286570a440198ac913722afc45e8ac3157229ec55d8579031603fc6898d6b08b21f446fd8d1f12ee0ca4196832b199623741f38dbb054a3e4c36545fd829e100e896825c85df0a445dc887108061f344bf8cc3136225d46928c4512fa328c4bb8c9118b20f6c177905f1f1e1e3c0f48357012632cc83084ce8a5f18743e989771996335c74c852f1f41113e0f3800f0352113a1edc3db03d233422eacddb0ba917e615682d300d252ca133c2e3059e03fc19082d301aa154446587b32412159448888b700c6106c82b8f6d06960a9413345f583ce11420d5c6a510a628ec5e282110ca6076c0434135872606ac073813481830304200413d8c5604f22f9c4830acd17c61c68ffa84c3084c13045ef8c6211ec275858e8bd71eec142859a8a3f1f1c142851e8a9f153c48745e1967e1ce4ac84209a00a08220b7d00524ae3f14194841b02dd173e27684008b932d045828073136d171e56b8ad11b762b3a252c4d114a612922e0c4ed016e11d22dcd04d0801100e50384028b670b6c19a44bd830e00920e3c1c7097a495a2d7ca7b152e35a455b457b830e148c01245799572154455d44118fa225d46228fab17123bcc20d8fb516f63f140148127020215d4208457386422dba2b2d45f0d8d147e31b859b0f7503b631180ec84d71d4c1354369988a2e2428440d99902))) (q (q (ReplayFast.packedGroup 6 0xa548cf444d8c9624f426742918522113227ac2910b7501fe148807e89df0a442c1417d852205f2274c2911c7908f6148823c815b0a4405644df852214ea26dc2910da511c61488470853f0a4414f443b852210ea21cc291087113361488d8289670a44a46449585221c12245c2911c2105b6148816c89130a44277447f852213a2233c29109bd111e14892e6885f0a44376431d85220c72207c291081d104e148940486fb0a441be43f1852250ca1edc291171d0f2614893dc87470a448c3439f8522509a1a3c29122b10d0614889e8864f0a445ac42e785220b9a177c29115910a5e1488a9284d30a4458e426785222d42130c291165907ee1488b4683e302541e7929b03ce279c275840083d7279c20041e98aee32520f1c7010fda0abc32741ab9a4a2e2463f8f74804331543d087a30a9600820d2c7b10662024c2de846309ba23e429c84db08cd06461488b0a821b04340fd41398fa204de4bb90991599028614884e9026e0dc2000c2510001008e20d8ef30a110086186800e800300cc1298021055a0b4c00082e9004622ec4ad8999052208ac17386f505a20cdc1908ef3244604c40508139131a3b64770819106da11fc2aa8f8e83230f8c0f5909a8273417c8af836c8143137409382451f81008e1488021055a0b9c0008eb305d100860108b131572000458c83810522397c58e40218042008c576405d84a60116148841280470084022805d0782008a02ec29100422bda022cab50043094c14880010272008405089d5168e2c045a18b49167e1f340f98e4510e225dc4be897512fe32446a48bcd188a330c6e7915f0ffe0e6c02e845d06da061c41e892510fe36f40c885d10bf6552c21784d3189e01141c080c683231ffc0c3807b05b61a0425485dc81430a4401081390002028401182910f9e25dc6658d1112ea31144be8bcd0a762d9c5a893830ffe47f43fe861b0af50086148800101420a44000802116922d1c09c8b0110e22d0c3e68975188a25dc6488dcf13aa457c1b6887d1b7a426456b897f19862e244be8e9d032215c49118d032a96049c2a087fd0f16440c29a83f10dc2062c86881a5151106461488b47000221c45a187cd12ee32446e789d512ea311459180c38aa2488c1d0402185220004050800102721f3c4bb8ccb19ae00840c8802305221f1c0618b5f16ce18dc19084110a6a1eec570833b09da179c9df41918522008c6c1948d1a7104e6148800115922afc7298ac4820b1f3c4ba8c45244625dc64887ed12fa3a7416c86e70742133c15588fb2449008e3e8897718b2335c648905f0046332c010813880471ebc3d686210c3e3e3c07e81f10699000601182ad00020b4c16882e500d20c8401982910582186c173833711e204140d581e303d207ac0c841e987ca45ea082c291066e0b9c47885510aa615548fc80d501ae1c0437f836d01fa218474c821d1176297c1b88183020906462aa8595092a0d5c2b38c61091104c61f280d721fd01661f280d718b901566e9856b146e0b6c2de402380462ae4000813112422c4c58a85f705222c744e487cd12ee25f44ba8c91179a31145c4905f098a139c0f4402384a60a44000802300b22d1c5a48b3f0f9a25dc4be897521322f346228b8915ae01542b88191151214d401994b51a062bb401481b11d5e098420a854d0baa14cc12e93030c8e0a3c1899495059506461488b4716021f344bb897d179a335c4388b3f0efe03e40c88da6812b0524323809483230a4406a838d168e27543d88e371b5a0f8c1ab8595036e15ac4138e4681f3120c6ae405596022cfc5918aed052227545a385511a5a1f344bb897d179a12a40e080551512426456b80f9017204b6294930281f327543e685a5154901563e6897718b2154404189751a4a3124254897d179a335c6488871071a539c07c84790a1e01541ab849b03210166000802304ce01643e6861b12ee332c688812d00663a6202cc9d91606121c3e6805912ee1eb4310861f1996316464892a51bf2417c07e4267852227a45858d8316a2186c02cc7cd1c0e25dc4be81e303d6332c62c84471a92209402c867683d3340c40d41398fa625dc74c812d8f9a25dc648905f199621c424483570b2a46dc1938495068e122a011c29100022b2455f8acb0cb62b040118ab7090e1f3409689f30dc204e42ce8535006607a455a82619cb602e20f4c033022a25f45e68571152e13d4aa680af093e1ccc559858b04160dfc682413985222b0455b865b15921f344be8bcd121a25d45c48c4512ee316455f848713e6381c15889b914f600cc73187b11afe206c0698eba825b0a44564807582721f32011c291159226e455d85790f9a34b44bb897d12ea31646488bcd188a3494a4f809310361c041e48dfe8003094c00082d305a2008c03a806900660c8409641aba0023002096c59d0f8e04b41cf8348825b0a44172859d05a20ab4173812d0f5a388c29a83dd07a2090a096c26103d2318caef86210c3e099a03ac00105c608ac1688023025a0b940348033064206ac1a4831705221a9416883210ea60b9c0d88315073a08e405c8983108217143d481e700ea14fc1218041213222ec4748371099a084424f89ac83570a4403482e505a6154415682e718c606ac310861f04c2099e07e86ff0ef23e3a130c1e90e020f8c77141ab85ca0ab416985511329) (ReplayFast.packedGroup 6 0x1f1c2ce803a805b037403c825104d212cc0168da7052d00b603c800101ba098401f8ef104a209a40c884b3064e00b486a87d112ee316466b8fa12012380c70c848302b500b60c88ef10646000401f832704c20d0434e8643046602e41d183d70cc2059445d891101423f1401682110206021c0ed8de1115a23148d186290c56208a0b2c32319ae231c12a83af1bc20ecc29e82a30ded01ee4ba8b892a6101e6635825101ba000401f8c59192242642bb85571e5e2b6c9e08ad3005e44543e88357074225d403c807b188a113206ec0dd1de20e8c607800104a209a43e88323032214d43e3877f12fa25d46a48c4517123f1492b80f504220ce42c9927b04e2167424f87330ebe435414b880502ee010c10b851909f104763e88975188a2e2468181130051037606e8c6a807700ec36740dd80021a7412881dd01ba18bc49b87c70ae2324466b9099005e44547978c27159e11741ab836d0fa221fc4be897512fe35246228b89198636f4681844d0226192c01482450ffa10542e8811d153243442658a7d08ee12145f48fe8823b047418a8165047206bc6d7872083bb15dc63540dd800200fc1938f9915b500fe34e84f30e0e323401f407380e60c5c128807305a60b0411582d101ba00040ee830b00120a9c311834903d60b8c2a88e4d05c907ae0ee80a906160b4c0f582cf2b1a035462c8cd711ba160413c853304ba1584394937b0f6238c20bcc82d2b1901ce06e8251000201cc5658af9163e2d4c0ee8b5b054e188c5588179165e20743e9897d12ea2f3469292c918322c34aca8715030a3a020bcc1dd16b627b458f877f03d62c3454a87d101aa010c4bb897d12fe335c6a48bcd19863cfc96485b521a204640bc84f909ba13442518599033e416a039c07301ba2ad4560800103ba2b0c1538343152d01ce0398aef00e61644150807304a22b9c3e88975188a549c4bb8c911e5e2e244be8bcd13822bc4a0a8321022600bc88a905b0b3e14fc1ab42a18002037403982d504a2164457387d112ee32447978c590aae25d412e82a106550b5638380950c6214d4200853304ba13b41a2828f06761ccc10c83d507ae10541b1859080e70374128800103ba0a9c03989d904ce2d2c5538b1505aa2c942a88d130fa225dc4ba8c91188a34943738f2f222a024c226835685ab099c58a81dd169627640f58b0315161f3c4bb897512fe21c46488c45198600bc88a82d480e7000406e81dd054e0944039821f0f9e25dc4be8c59179a155c69a8ed3160a1694593421f953e0d0c58b41dd8e0e070629485ef04b901ce06e8251000207740e081eb054e01cc14b8db912fa2f341f840738fa225dc4be897512fe324466b8bcd188a2e246618f2f136201cc190834b07c60bb4ac58a9d1552188c681821e85db3b4c5828a8d01f20b56868836d10fa36f2153c11d0d564c0c299872905d907ae29a81b11d5e15342a5825d2606079c64941dd84b62a7c3e7897d179a3b4c58b81c18c621c1c0f540dd81ba1b34115817f95963e6457140dd84a20374173833705a20b04169824306464264488893913320c5c172817f05c61544254802d00b2070418580a90012188c603856512ce0b5413d890305fe020c1b641c180021c1c31882d105ce42644cc841b0ffe1ccc3ee86d90dae268ca15866e82ff15c4168824305ce04de84c899911760c8c20d8e4b1de63de401440dd84a2037409b800102fe0bbc1338269032209842598ef109d21f4c4bb897d12ea316466b8d49179a3114692914f20560fbcaca802d0bb63bc41a0841d0af6137486a900906d905fe3bf87d112ee25f44ba8c591922231c6a48bcd188a34940ee89b915722b045598abb0af22adca4f841d1a2612a469680931d02118426e84630742070443c890107be05fc2a3845909960a9c23c83b1077107763e8897721324f0456c89bd15a6150456840dd81ba2ad406e81390b2103762b881dd01ba2b045598ab725722b0c3118c410f9a129c4ba8c4505e1037600081dd04a2037413382691de2104c193862306461f4c4bb897d19ae2f3433d821107e209c6355831504e20e748e7825c84e3012c14b8e3104e10bc666a87ff083a138a06ec1dd04a203743e7897712fa42645e68ad923e22a6206ec001062a0bc43708729035e03743e842f1862a000435591f7129a0bcc178823900961f44138897703b6335c2bb9099250e36b453e41dd84a200041ec8ac115661f3c4ba8b890a76077454b43d98002094422882671de21f344ba8c4517120f642bdc7070d5647dc399850b87461ffa228c0010e0e1aec321877f0a161aac3e7897718b2324466b857721323cbc6138ad9159e2a6412e87ef0fd60a8418983d7104e250c2288083082a1ec4a2b450b8e0e18c493a8e2687df099c0c882610826319c19341378f9e2ad409b859087b3077486a40dda3324eb406e41fd875e0f620f5c09503fa0fbc981834509ca1d640f541fd83fa0eec18689e680e725f45e680d50ee601ca0fec09507761cc428589e700c2079c3ac81fc8aef09a484c8ad08a831f444ba8d25188a024c4bb8c911e5e335ca5a88770936112229fc595043a301a23ac49308e90eee04a840109da13ac19d83ba8a771c1c31886ab1dae389a297c3e308b114862d28b0c8a2f26f456c8ad3153216945674249850e0922284cf11099d089e1138769084e)) (q (ReplayFast.packedGroup 6 0x33541288ab922be061c4ba8c4512fa2f3474e89b9000208cc0c48a7b296a1a3c12284c529f21eb46b580a080cb43f4123810100c9006e04b80fd164a00740008015005a094c00d82c70642139c0cf87cf154e25d4357831b188a32c47888ff71a2606b458a810f0789067e00a800101fa139c00d8097164a0074016819f19aa176c2ec81ab035a3fdc37e852e835b1bec1e38b02835730bc911419f8642006c59283c50e821cfc0c48a8b1b7225dc4ba8c9119ae31145c481ab1b9e03447888bc3093e3fdc20a8d13033e2c5419d84ed1f71067e39983c50c623c5c09ec28f04b903f600a87cf12ea2e2404b801d075a094c09e80fd15622cbc4f68b950642197c081831928ad03f609e80150f9e25f45e6897719ae324404b80010c861ce41908c2504a203f432f815a81fb373c54f89b515423cbc8af84ab084a0e6c444819f1bf6189c07e81ef0699060e37d8e4681f310ac66040c78f9e25dc6488dcf12ea31144be8e9d19ae03e204bc571003a000400a802d04a6031c4ec8b530642060c3e78aa712ee25f44ba86af0636324474e8c45171221c46818029082a06b4318915f010e3fdc09382fd0a2a440c370955f09ca13b419d9303079a025c1e741ad84a62d4c5a58ba3052216b20c1c0c70642094c5a989d90ae20054119818304a22a2c27f83e507c636e408e897712fa25d4211842119223a74622819da2be021c09380a0830708cc063832104a62d4c4ec801d00020054016818904a20f145a58b15052204c42e640c78a6a007412983ad002a1f3c4bb897d12ea25fc6488bcd1712330c6e7813d033a27b45588b9504360c84a2b887101ea060c18c8da5221a1a04312849f22be021c2c5835710fa1674287817b018e2a520cec57102b7313439c8cd5030e1f3c4bb8c911b9e25d4622897d179a3a7466b915f1e5e0c842108c250d1e305c0ca413d802a1f3c4bb8c911b9e25d45c4897d179a335c00e82530002190c119813d13da0c84438819d0312094454a8b1f1312457c043842502b61bda0cec253005a4bca09ec2330f9e25dc6488dcf12ea31144be8e9d19ae457c79780f9864230940ca40dda83e3b745ad40879b9e457c797836c803b007412980871595007600a813d01ba1f3c4bb897519ae42645c48c2715b22a6456992870436515c32f801d14bd0376119801501ba4a1c12987cf01f2139c4bb897d12ea324466b90991d3a31145c48dcf184e2b8c67f8ef3032a1ce4911850509f904f600a813d0f9e25dc84c8ad9153225d4622897d179a15c41298ae30e72313466a8187250e086c18d85a6832b1ce491180a0827b08cc2b8801504a603e45a9813715b103e6129802d0f9e139c4bb897d12ea324466b90991d3a31145c48dcf184e2b8c91194d91a061ce409e40dd9f322b6200ac02d002a2a3c5a68ac501f20e043e78975171231144be8bcd12ee335c55589e104a22c6406a8f3f04a62d84190821b1afe52d452f8bbb09ba03dc2cc8640802b00b45a68ac50702278400a8b2904a22c649e382530a822d8200ac115005a2d3456280f907021f3c4ba8b89188a25f45e68aab000203742b8859d0642086ca2b8a5f082a03d40c180151632094c29a8b610b1652d45dd849f08c219fc43287ad220a368a00ac59d193a4b5c2a2836f00d60a3c3899191002903e60198233005a2b145a687d112ee426456e819504a2096c0168ac513c21f444bb825316c232447978a8f12ea2e24622897d179a00043218321296a340c09c819d01f207740d9419d8fa225dc66b898912ea31145c48d03296a0c846488f2f01aa25fc661897d179a0674683874d0a4638843d685550aa61a0c10e81ad03dd077626287ad1c41067623084d110fe20f40bd8a42832b00b45b8802d169a000456287d112ee426456e89e103122d544ba8c45296a3244797897d179a14c44164189873a110a0bfc5db083e20020b2c2530d99056e10e88d306ea03ec0d1413d81421bec2d6413987c61fb41588434821f0b0c63b40dd95ba3d2455540a186da1b5417e878a810f00cc0168ac1158a4444559402d8066094c0164073969627745938b05155216943e9403f95360d0c578402d800201cc016803f00760c5a01fc02d04560b44173800100e61a74121832307ba021c0bb82e504a214cc169872901420b8c8368551019e035c18b82e704860f741918337007e02a418587f1131a261c770903310ae2314041813c81430974173909911761f1c050860f0f560c4c18b40a1a21e0ce2043c02d000201cc34e85330e52161c18b402d800201cc34e862f005a09440438549029e1004299838a810f1a743af8087001e14cc12e8729060e1e8a043c69d0c5e152c15f825c807700ec050808703521524214814f0bfa0674087833a814306c40438529032a0972043c69d0ebe14cc39487a10f4615347aa403b8d3a18bc3e38535126e00ec27d8087029e08c429987530e0e0d12043c69d0c5e10cc0c4403b8d3a094431789370a6a1f1c8e5800f029e1004299825d28561ca4a57402d805a05fc366402d80e600b401d8ab51566000401f8087158501ee03d87d4810f2aec17789b904a22ae42bc87d1028e25dc4ba8c5919223114692949f0126112420d900e8077000434e862f0ae200ec53d87d112ea31145c4807995664a1c20d917f05f100b6039802d0b2201cc01681388077) (ReplayFast.packedGroup 6 0x311465880430306018c1b68975188a25f4651812709ba1ffc64f85b280c71f444bf8cc30bb6025a02cc079005a01644dc8ac515962aec3e7897712ea31646488c45244609442bc8ab9293e0de41d040598362007c03c802d00622d844f68b2f15621f3c7a4897712fa25d45718c591922328c5c48d25064221c45868251103a2c7c02c8083010e115c26e891d1fe23cd410b85df00c9016603c8b2f103a00b45b087cf12ea349400a851520ae0a740f380f50dc2507c0868549040100c600f8079005a0ad401887cf12ee25d46488cd7188a2e246e78d5f1a06488c438825100b200b4a12946727820e8202cc05919621374273819c80b300b43e78975188a488c5c48d0312fa3a744bb8c91002a00043178087024e0bf426e87830a2a1b8427a825d00de11ea018c07904a20c840168b2913c24f1c3e78b1900b225dc4ba887705b2324466b8c451712126c8bf8448803f01e4050801f159600b45628abb14f61f544ba8c45196234945c489b9002a08cc33992231e2203fc03e84d1111e2adc250803106ea08840e18dfb0501007e0508079005a03545b08a95165e1f544bb897512fe31646488cd7171234946618dcf14262c3419080ff01a205ac1288b2f103a2c7c041806320ae007c2f840dba83e391a06ac0a100f2053400a80010d4218bc01689e116522a3c3e8897712ea324466b8c451712349419080ff1a06252408980d10272297c1088f530ffa176426e836d1a263f62050c02d01aa2b1403c800115962adc55d87cd12ea311491192011e22118443c84d1185a2e244be8e9d12ee231c6488c59137208cc128816f0af22ae45598083293e062483e80a081ab01e4000802d01aa2d8419087cd09ce25dc4ba8c9121322e246928dcf15c631645868b2f13da09440c4881d04b62d6c041845703f9035603c814d005a00043e88975188a2e247cc8add022625dc6488c59165227840c48b55222a094458c93c7015f527c1d04079806602bc08e84090fa225dc4be897512fe32446518c45198603545658ab714f6488c8af8079152e010c05a816501a60db40af8dc281a71bf417d87ed055e3d6a05ac9cf14ad01e60168015000202bc12887d112ea2e24622857101aa2b2c53d8079023a25dc6488ab922be488c4be8e9d18b21024317823301b633543ff80a1030e10540ab80d30d1e52246e185670a2a0764113916107ae11dc00785c10169036e00a802d0e6641f406d81408143488c84480a081ab005400080af04a21f444bf8cc312ea2e244bb8cd71922102429a811d0c861f1c84c8dcf033e2a545868b1f15c603548808989064221c4043915f07ae21f41cd817b003a221c08b81ef01ea06d40db859306e212e420a80f1031d067e3e889771922373c84c897f198625d45c48c4512fa3a7466b840900020534681922310e2067c043801b10fa049c26e8dbd19aa0bf4523878b0dc21b940d081ab003a070454641ab95020e646f38988834329f400e8ace833f2a0c54f8afb008605940cec18306d905963e88975188a25f46a4812709ba05668948cd4829b102411987d112ee25d45c48c4512fa3a746488d03244621c400d40af8b3a045400a80010f8e15c425f8339097212ec68282c9029a1f3c0ac8acb152e02bc9288ab282b300543e7897702b2426407c8ae282b300b400a80010f8e167425f84b90672341425d82c9029a1f3c4bb8cd71abe25d45c48c4512fa352474e8c91059a03d408e82b501f2340c52f8acf1532021c09384dd0ffa0bf4894823b0f1505361ce86a10612089208ec02d16c200b4562832113c2005400087c70ae214d409b8b0715ba03e45478251163213c43e8811d01aa04c41f1897712fa25d44bf84210846316466b8d49188a330c4c485f308ba0db443f84dd003a36f41228aab022e1a8407a8593093e076c64884cb08ee0714338410f8d421f1c2cb834f1df6117c05a933681f314d42ce83d0812f42e46a7401d81aa0f0c868401b9b9e067200ac253002a006c86a802d04ce0bbc04b8297071a1f3c4ba8c4512fa2f341a084df0d9a33543ff8187171231141c68321043620bc5dd815914bd006e1298015012e0a5c00d8261005a099c177838d0f9e25d46928b89188a25f45e689770682137c366847119aa061c07f811311a63c6c33a814c80370074119802d002a099c1778097052e0e343e78975171231144be8bcd1d3a25dc66b857101f2137c366811311a609443ff82ef052e0e3466a81870002190c016914704d20a7c88082af0d1e07bc12288871152006a07ec7cf12ea311426f850b0d99025e129802d002a0bbc04b83810f9e25d45c4897d179a4354133834109be1b3466a85d701fa197c13040fd8b3a086c1b28a5e812f094c000801d005a00548a3826705de0d0426f86cd012e098401987cf189a3354190897d030e10842ec8bcd09a2062425588d30a4e0c9c2ac9306812f0054366802d09be000400e914704ce15c401987cf189a33544be818708422f340c4868f0a46122a00ec01502ca0054016914704ce00cc1d18c4c803753e4180878a802b00cc00d8ac1002a094c5658c4d005a41fc66a81870f9e25d46928b89188a25f45e689b9003a025c2ec84ab296a234c26e84d10a7200c42ac81010341025e6268cd5030e1f3c4ba8c4512fa2f3404b8a97296a16aa04bc7cf12ee324462685a11586)))) (q (q (q (ReplayFast.packedGroup 6 0x10600d804115a61f3c4ba8c4504a24f046928ad1012625dc6488c59293e25f474e89bd15b2021c56e80210117488c22440878002049428b40418002006c3e78975188a25f45e68d491d3a15c456c808715ba1ce462687fd030e2b3ca5a868f048a2eec62791290f16084454c804105ee37b2043c0010f9e25fc6618975188a25f45e68ca315b21dfc0928a99159e3b4c56d803314fa010ca5a8059843602d488b8bbb02c5008639c90888037006c2c8801b15f2006c02c8aec8037008400d82671de21b340fd82610c3601ee19487cf12ee25d425788ca80ab0cbc30d8bcd2a820cc4049812b083a01540a981a480370004010801b167e2d2456b8b230652106ca2b8c4d154a2d0c18a807b1512528402dc5292629006e00b802100b22d4c4f68b2f15c6186c19487cf1bf625dc4ba8a0f163e332c64888cb17122ac40f181e9043a1b6c44192b717fe32d4370818b16c2371c00d405984a2008402c89d915b22c9458a82d90652106c3e88dfb082225d430e836880b30944010861b0f9e25dc4be8975199631646488bcd188a34440f18a4f098a016456993c1015e2b4202cc02d02fe448c40d402180b6008457c805b00422b342b8805880b715c477880590d9900862b8802116922b5c02cc7cf12ea00b620d8329188a2e240168dca804309440108b53163e27b430d8e470f9e062c37a86ff12ee25f45b089c31a9200cc5868111152a381c03b8059156100862b880210fa225d456c841b065231145c481d7005b45fc65c802c804309442b8861b1d8a1f3c4bb897d12ea52f46a48bcd188a2e2452784c500b60184010841b077900863e78e4703161b844ba8c4512fa2f34527857100ee098c0108177083600a203bc00103160e440ba40619dce10b202dcccb0c3632440f18d1104a213bc56889c31c8e000400b818b0dc2186c56784871c0e00cc53e804b00b22a647318315072a39fc2e1405983c2277c1da8de8806700041c9817480631b8449d818a805b3bcc347401f898e000200ec265019a11ca00dc001072204ec00d87b70a0e02242728d70803700041c8813b062a1eec6be8cfd00c213b46b8807726a1005e19f8001802e000418b4017803e00c400083c1005a1f3c4bb8c9115e627041288ae7010e21f484c8acd12fe330c4ba8b89188a25f474e84e7002e094c57c92231a06072c00d812709ba2ba417e85150f8e440c57286e10dca00745788a7f1c5e121200bc25300020c5c0008af900020f04016801f0062094400b8aef1382411457380330f9e0c8432f8d130262031a019c0010782056c57740318002164200fc0011569005e000802d15e500060198253000100561f6883e8003005400082e3005a08ac0188273003e0eb418582e70b6e0ba4168832104a20b4c2a8813105ca257c7b385db002e10847b240178aa20c8419b82e709ba21d4043813f131a264c81988570c56095c25a4001802e000400a802d045600c4139801f06160b9c2db82e905a215c402c834906420c6c7b38d2f226e108c34782451d99016629a87c70c5e1a8402c808d25622f749df80f10801016635087c70c5e336c25c8231029e03c400781f70115007e00a801f045500c60008079002a00c417180170ce600b411582e905a20b9c1bb824304660c8c84c88bb133205fc7d58cb100fa118444788791aea3f140e3816f0aea4fca018c001002a08ac16882e70ae201e409b8242802f0054168802d05d208ac12882d30062005c12182c106fa0b9c02d82e305ca0ba416985511d22176c4af84a90e720cdc173805906920c8410d831b0d02137449c8c91010d016e2db830b0582188c171855105ce0c848b6401785c60b0419b82e7064642641ee899902fe3eac6588585131a22c41c4834b0c4a189c067801680630054115802d05820df4018805b069200b400a82e700f216dc0bc830a80f318c412e806f0b1e1c4c275847a80b700c42b88015045600b417482c10e720df417380590b6e0c2c28e882d13321ff43ff922308461a3a02cc25d0e2611ba018c015005a08ac17482c10e72007e16882e71c96090a00ac2530066007c366802d228e0bbc01890d5056a1f3c4ba8c45171200541308cb11a06488c26e825104d206443e7897718b20c8402c88cf12fa352403c805b092e469c24183e90ef61354120913e80f31f3c4bb8c5900b225f46518cd706820db417d81e518da0ae412784c90ef501668b180d7216d005600f825104d200b48a3803121aa1f3c4ba8c450d9a488c1778b891a0625fc661897719ae0ad41cf801501f2064414b829f008644040f2816502be233c1f44031802a000400f86cd005a451c17783410ce608cc190803104c2094413487d11bf60b644bb897519ae31145c486e72446137403e888f038e3bc402c832703120a7c23f81bd0441016619082550c5614e41108fca8063007c00a800103220944134802d228e1b343e78975188a488c1778b891a0625f46a48e9d12ee335c2b883210d4200a420a83a301f20a5c14f8ce703b60f5c087873319aa1a3c1228a470a464974265401f806600b400f805900622b2c5b08a9513da2ac43ea897712fe32446618251163e021c438887d003a2c32018c059003e01e4016803113722b1455d8a7b152e018c55b40658dfa0412031c7d512fe330c4be8ca312ee3244069804300c6057c3f7406392ea) (ReplayFast.packedGroup 6 0x231c6228b8919722dec8bf8ef324ae3f1423084dd042621e42cc80a70d86259a011c0031de2003c0fd87d112ea2e24622877f0d9a19cc01680230c3a01ea001c2530f9e25dc6488002806b041c1018050800707140014013800206bc1ff839300690036000916107fe18bc350803d05b9000e3e7897719221fac07e800f0f9e25d45c48c4512ee324412886730006507ca10950916f60ca40168f1100f617647bc84410d7a1614009400381fa003400787cf12ea2e24622897718b2094435d80850df61bf46e1803707c204140358001002e094407e800d001e08b43e78975188a2e2404289771922190c3398607073621740308ab1161a2c7c40e83291a72368c465869908f218b40ed800303860362030c2510f9e25d45c48c451f560184085802c820b00043e38535053212dc0828cfd0b2613b42dc410b8aa20e82082c0010f8e12dc2ce84be80c33eac77380611006142201bc0010f9e25dc62c8251001a003c4de8ad1006e03d414c8477060633f207ec00d01ee003a01bc01715a200dc56940f9882a2004a7040f78d3a023412e40f5802e1f3c4bb8c591b860d742b340e380021a74317822d05ba080c13a8e150e51038634e808d0ea613cc80e8e2720e2462413587030d2902861198b7b002e062c81f87f3182a37e405040dd8316332c5788ae515da14ac573400d9976003422d40bf988607d2042c00f0ce62d840118adc801b00343e7897719220214a2a40bda4fe1faa050c48700bd02160428253001a1f3c4ba8d25171225dc6488c5919961aec007867304a201ac05f80bd01422d845a48b1f02222cbc890915f0dea448c3268329074902865c48c45005a05fc0508022817b1f3c4bb8c5900d625d46928b89188a32446658ae315ba2b3c568927f15a62b5c2e38a99017a457ca4f86f9029502fe0008253001a021412887cf12ea25dc6488c590a5214cc3f5848908e649fc06280dd0c0200b2042c001001a003c31b87c7010a02fc07040d7924611ca05fc001008e147a042c001001e1f1c00686370bd6000400787c7001a18dc04280bf1e9d031e00086370f8e3d3a05fc2530b8211b424e408580021f1c1298637003e03343dd855d097217042b480be801b035c00080c7001e021400687530c6e1b5c36c837f109a398467e81d30d3651e412e840f051a141c1af80df06a1031e000800f04a21d4c31b87c7018e03869d483031e9d031e00080c7001d0036042800f04a610dc00680d101af14cc32340d18ea61a9431b86d70db221344d6836720e1003635287530c6e1f1c0cc845f23960d3c99b89e702160034ae5858c810b39b400080d1001e021406b87d312ee31643a9877f04a618dc35d86d70db20dfc2728e6119fa4c541af80c501ba1f4c4ba8b89188a25dc62c800f0ce6008c73240dd8222289a06bc001001e0e4435283150a024c5406b870d0172012c9bc929920e22f8427680e281af1d4c1fa40858ea6035404282650c8d02160008637019a1b641bf8e6119fa50a4075822f010903560008753008e0fd2068c0c1001d031e31b80d480470ca401140c180021f1c3a986371afa0fdc111845f09da1a940e98be0814332c42c2408d800218bc970400f84a6003a020c00126fa080c1c881df02e1006e96a86670a06028200cd36d0001003e00780190b21003e00780191ce6002a007c01915f20064577800f04a202342208040801f003c16380190036072405dc0d70001003e2b88041003239cc00d86310e0e30bc2b895191df232e4399874f0db21b5c34784eb02ee003c144825c811b1f3c4ba8c4512fa2f344bb88dd19223164128801900822bc4a938cff0e86188c2b58a370bb62b9c25582db08c600bca4f88f90a621364362404180321f3c4be8975179a3114a938af10c4615ac51b84c50175006600c80fd000200643668ef104ce006c0928b8b21a9006600c8ae313da2d4c0208b610f9e25dc4be897519222f345c48d2522420ca41288b1f2246457c303836d011a2cbc22b80af83461d82046c04100322b8c5a98b610f9e25dc648801b04a2448c4f6912122be0db4194897d179a2374586808d1562313c2d8408d96a614a40008b61262a51c49198cfd00da135c27680dc80db14d42008533124649f45d440418002006457189ed16a6006c0928ab100822cbc29087d280832ac410d83290efe27b4586804d0fa225f44ba8ca31a922f345c48bbf24b6105c20c80f500da2a540208c8080db00040d883930b3a04ca020c33501ee010c15486d102e6149428d84d2803314a400c853300d900660208019125101b6000801b00e2081498a801904a218c48b0846b20461f3c4ba8c4529b2175c161942b2466557c04680c080d7155c4e440198002006c09280c700821f3c4bb8975192231145c482c7005a0944068844122461544070863100321c1c036806b0142472496a87bb09da33f200cc0010e5202bc00c892f239102be0008631015e1eec038831f040a1a62070c55102fe01cc5bd81470e96112206bc6310e0e03561bf8f4e81a32c5477395cc819f0004383931500e2081418990472a0a4f9ca15849908d2279c8f694290f6e3cac2c98d6718a9031e3e789750ae200b402040af80de18c48b084e525a90286a1580e10931025e00085cb25ae01bc102872903be33f4a14856d0e79021e0008391040610c407591610245)) (q (ReplayFast.packedGroup 6 0x39415e85e913ce4ffc182844b059645841624035870a2aaa013c00f000a0134001805b0fbe0454014803106f602dc1618035070a009a01ac001036211ac41986310b3a04d405891611b5100a600780031ee6001400780310006045420687df00b600d41c2802880ab05fc2c2403580020014007828500060dec01a81b10b3a166c29680b100021f1c2ce84bf04ba12ec0fc8229090900de3b384eb134d00d6018800f000a000c277842f006a1f7c02d843b070a027a01ac42f0f9a11142a8897712fa25d46658c59192235245e68d25006a1b345a98ab116922d84891843f196a186c4cb86f5047e306417a877a806b1f344ba8d25188a25f45e689770aa200d40fd805504cd00d66489123006d00c600780031ee6000c1bd800f009a00040d8809c801f00140018031006a0104317800e806b015c0188233000a04540d8808d006a01b40fd8269032212cc7314035800a00c402b81b1011a00d413484cd0f9a25dc665806707b50236000862f00461a841168c5b040601443db800d087214442cb91d7095901b600b80050f9a25dc6658c59192202f40148b2f1692207458f8b0d02222d84a4f86f50106029a014c0170f9a25dc62c806b12ea31144be8d49118e3244665806d22423eac244915f22460db420d8dcb039600a457e8b230302121c37a805f1e2901b65838b431632121c6fc8d97224614da01ac00100ae00c42ce806d0c5e1a8401a406d800a01b45a48e5316c101b602b80050f9a25dc6658c91017a25d46228c590062448c03380a127d9019e294806680af0004018800500060fe400f8041811e50fc7299084806300140018031008237343e68975188a015c104908480af015c0014031800a00c2020c115000a0104119806d0f9a25dc4be897518b232445e68b891a4a01ac0138b5315c62cbc40e8b1f161a2d84a4f8c490106181c890836d020602ba013c0050f9a25dc62c806b12ea3494622897d179a32440468027169a2c943038fab1e2232c42674027800a1f344be8bcd12ea3114692808d1a9210748028b0704da4f1c594874d0126009a046c00515b22b745698acf0e7239bc3ff406d800a000c046837b00da4acc05bc005078a1f344ba8c4528fa09b4a6485a12b5501b6000820304be06c403687111ef501b60008203262a48cc70a850719fa458403884ad016e5414501843c805b000410185350a524c54a3892330a0e0744016806c811b0104119800509de10bc0298031011a027a018c0310d99027e3e68977199634446489123018e027c42a40c7802e1f344bb8c9119962d3459f915f090e1bd4053c05f232d027e00b87cd12ea31145bd8dcb083625dc64891231712332c20e81f30052186ca5e81850bca092a029c43b16190106002800306f6007c029804b00024b5c037830f07fa2714044804103aa44bc0b640558c360152046c0170aa21f344be8bcd12ee324462c8ccb12ea527c01b8b5316922d8465a861b1f1e078c1978490806f332c6888c4519221b9c0bf8585169a00dc5a14085800213ac299852901ae100203ecb5316922c3421f8b60803b00740004067893a0c0c0634053870e136a018c267074611c2002c00100060dec00280672b26050c3528031011a080c04240318002000c03380051ce62be4018959302861644352807d06f61f344bb8c9101ba034431b86e10c8e1fb407383d70ea654f4029407d800200e42d180e90f6e33f496b856f0f7a11a41eb87911a4d00c600080032b26050c352859106f616742968293006233f434480dd13323be42eb812e80cf000400180671ee606c43ef805b06f601f2033c001000a000c1bd86a5062a027c02583950f521eac2898066813f000418a86a5091e212498a405b870a4352002c00100060dec02d9593028639cc57c8005014e027c99540a78002164457c81432b2600e43cc80e90b4633f496b856f0f7a11dc1eb8d5b06c62bc440c95d6800b000400181432b260dec04f80032b26050c2c88031046627040028aee806300042ce80390f3203a445a87b719fa4b5c234858906221ef42eb85ed0c0a00c42d4409f8d56080c12f92e1010b03cc2238360800b2b9400b87cd12ea31144be8bcd12ee231c6488c5919962b345768ae70c3630046fc8d972246130c125841b000a06e46a78181076d015602a91b680b7000c02d8085011f0e1c14b40858002016c778800306f60e1486a812508fa01ec259817c80b7000402d800306f63dcc3ef81b100fb01dc04291a480ef0c4c12e406780024c5473c8c7d28a20bcc14d405b8002049402d80770006373418a806706f6012c3e6839512ee25f46658c91179a1fb41eb8c7d011e06a4a28843d19ca0bcc9a8826f03b6376c32793b880b70004001837b00b6123a033c00100060dec03e8f730fbe16740d8804d02660424033830d08aa021622983d7262a105412c407b800208e4247807b033610f498a854d025101f6000812500ee366203dc00102ce123a030c00101d210c410292d680af0e1c53e40379b2e130a016c4ed013e03ba011c00107221a22007c0010d420b72001c2530006003c8a386cd1de21f3c4bb8975118e31145c48fab07460ca480592571f8a3bcc65c846100fa21e44508329014e06fc14182a500ae4332007c003001e008c07083270d9a3bc41d1859106520d04071825121aa09a43e7897712ea) (ReplayFast.packedGroup 6 0x39b2013c02700164f6c4bb8c9108b600442b98002804f01d401387cd12ea34946228003000a00e2013c02700e900063e3805301c60004095863901e20382013c0030022002c31b875301aa3dcc73682870056082c0f3812301060922008c253002100560058027163e087c58a4011802a00440058f7306a5005602e80450f9a25dc648800300a604b43f586e104ba005414781e700be101a02ec003006b025412e8051051e03a2014c0cd012a027c074828f1095006600280028023094c008818b003200d2008c011003301d4001802900160064029814504ba02140f380148073000c005812d012a0eec03e85d701f100a62138295022100660148019006b002c0a18e46802300440224029802e000a00cc0190dea000c00b8aec8033062c001801115e6005e02980cd011100460088002801700a400580172b26391c005825315f2002c02e8251002e564c9cf813f15ce1bf44bb8c5900d625d46228c910116527c06140178032000c0298039023a08cc1288253001601cc09f803515f2022c222808b0aa2002c3e689751a4a311404989771922457c8cb8c5922c61b9c6658003075a2bb406c801724460aac24380aa811701740058ae8806b094401a40738032000c0298039023a002ca20813e803301cc00c813c80e704dc001805302420066039800b017e4e7cac98253027e1bf454d8af900ba25dc62c806b12ea3114648800b003254dc06f8ae9293e176c2a8808a81bf25dc62c806b161e2c5485f865e80e702fc089805d0032002cac982c301be1b9403980fd25ad037e02e801900162aac4f08b4d165208d458340bf82261b8402e80190006014c01c81170092043409280bf0cde031423b849328561f3406f897712fa47ac62c8bcd0bfe4ba42b1411384a600640058fbf2ac10176089800b0276044c001805d00a6048653781268227000c005805d0dc2167402982530a6a14a412e809f021a01343d280b103260484089828b0b1619bc23480de80bb1674001853507a2002c00c805c826b094c02986e1079209741478051026904fe00c800b15e504f6005813bab26391a09cc0cd04ca02c4026807081c3038496b41378032002c12983be826b086402fc63f07a500062a78000802f005c02f4133864a0002098c207000102ce0598000825f05d4000402b80560002095c2e1000104a61ad8000824f4b6c000412584be0002091c1550001047e0c68000823b1a2400041178f32000208ad0470001044e31a800082232084000410f839a0002086d229000104260928000820f1e5c00041038aba000207ec46b000103d61fd800081e7166c00040df81be0002077ccfd000103ae6ca800081d32ec40004047808e0002073c22d00010226044800081cb11cc00040e39ed60002070c48d00010376803800081b3005c1f340d7938a0002068d3230001031ea3c8000817f48e400040bda766000205bd471000102c6a218000815f4c5400040a7842a0002050cf290001027e8f38000813b47a4000408d92b20002041c0eb000101f65be800080db0d54000405b802e07b202bc35f0001014e199800080a30fcc000404d840a0002024c203000100f61c8800080730e5c00040318726000200cc253003100861638038803300c40008021003218bc34e92e104b900e675180008033000400183330042006400595930f9e25d462280390ffe1ccca0a8631065900e6ac98003082a2bbc01f800106660254201401980020e5c101825f003100d60058ae6804300a401080010016564c3e789771922000c6e1845b07ae025409e8bb08063002c57c4021804200a600585908043000c03a8011800225c412e400b80020e4c001800b0a5248a2007c97d179a2c3454e8b031da62c12005c00100064ecc129800b04d207ec1c983eb0f9a06442668977199631646d890648017005c00080110006002c9d983ad00421f344bb897d199631646488bcd0062003c5a48b4322be464c3f5845b0dc2184c059816124861782007c0010016004400193b300421f344bb8ccb0062003c0144031817e2782007ce53001d00a60468e5f160d0086589806d1cbe2c62007c035001d0046129800100064ecc12d8011099a002c3e6897712fa332c5e683db0d9a06440fd8029056e099c26f80311d2a0c72008c2530f9a25dc648845b0002002c00193b30f9a25d46928c4512fa2f346a48e9d12ee324462c8ccb04b608cc08a8029056e014c6888031092a154403e8cb3293e024c04180c7095252d40088021032900c6000839307d6167429a825d03fe0c3c3de850704ee047c2c6402980020fac01e80b2801f370c72382b300060eb437f848701e9002e000800307d601dc3cb400580020fac19981f08007094c001800f2b26003c00181430002003c001837b1ce62be42c8800b0052001410186890c5e1a8411680510f6e1b842cb87331ec900163e6800f0b2200144bb8c9128a900a6000800f0b220014579879901d200e42d192d719fa15bc3de8aed1ab611dc52d8d9e8017003c73980050015009e54f838f1505003e001800f1ee600a4018800f000a000c1bd840d0fbe016c013803500da1f344bb897518b2324462291212246457c7d5804900d60db41c281cb1541012600081b1009201342ce8135039e14a402b408d870a2a72036c385153d015e00087c7262a01c410283590b36))) (q (q (ReplayFast.packedGroup 6 0x188c17182d30aa2086c17284a9190e50f41b59156802b005401080068013000c00a8007045600840044019800e0054002802a802b000c18b8003000a0b8c00c82d30aa20b0400a830b0456090c1078fcc8033000c11580150012001c084834904860b04107841b04362e9c001837b07060184167401580060054399800702120d24121800505c608ac16082e5095206ea00ac007000a0b1c05d400580060c5c0078003000e04241a4822b05820054002830b015205e200ac003000e04241a4822b0582090c00a85e3061500560018243000e04241a4822b0582083c10d841b002a2e9c1c18033059d005600387070c62094439986d709ca00cc29980ce800f000c18b8003001e004416082ad0c3608ac12882d3002a00d418580a9001200641a48ed312722f3466588dd1386267490d8df70d8a1b1c0f0848104f2001c08888f9082a13dc4024019800600d4185812d0172000c00782c100320ab200ac00304a208ac12180150692000c16082ad05a6008c18580a91da624e4665852b05c9008e00182ad00660b3c17280691f8d0056001822b0486106c107825105a60b04156861b0466005418580a90012008c17183890aa2251c4cd83ab0aca4a54362892b04f609fc13e85d905fe221446b805b067a194a011c003001e08ac00a830b007a094416082ad00f60066034804b1bee24ac602856b0422035c12e4015807a04ba008c003066d003e00182e68017031402b400384a6003c2c88003025a0054007914700160a5c1288269011e1f4c4ba8c450022006431786cd00a60a6413080ff135e127c01b8327226e105403e89230292043c068807101e2138423a40158022003c00c80150b210066005800f052e1b341a080110006099c04787d312fa25d45e68c451712006426f807f08e21644211808d21aa086c4178b69177605743404019801e1644005800f011e1f4c4be8bcd0d9a0044001808d00420fc200ac03b0005003e0078011002a002c0a140158006002c0468f72801f006457c8019001e00440018053053200543e7897f198625d44bb8c9118b2094400589b1188a000c0298ae715e229fc57486e7293e0b6422683cb10f61fb46de83d7004a3a2200cc00f0022000c0298299002a002c3e7897f198626c44be8ca312ee324462c83ad0046006454a8b5b165e2ac41288b1f293e03dc5b08f2d22be03640698b0c8033003c001801100a60a64011801500161f3c4bf8cc3136225d4622897d1d3a25dc6488c59075a094400c80270052457c017949f00723cb439b908901b100e63e7897719223164a4f855122be002c4bf8cc3136225d46228a8d1552488c0318065021500be27a8b271c2644dc91181870b5900a673e8b16804f002c3e7897f198626c44ba8c4512ee324462c8b5516522c6478886e7293e11341e58e468033003c07b8010802b004400780150016000c00c8351004e097200cc0530092039c0639160802b003c0018e6d0165003e00c8015001e036a00cc015001e1f3c4ba8c4528fa105400c8aef15e2168457940198006002c03e82511246034412e40158022000c318805300f20974028828f080a3872007c015001e017457c80190f9d00960628128803325d4622897d179a25dc57789c115e25054311856b098a108c0124015802a003c00c8ae6804f01bc026809c8033003c008800300322be401f8aee8033012435581310d661ca404180b0802b003c001802915cd003e3e7897f198625d46928b890022002c001808d002a156c00c8027136200bc0078b5315622d6c597881d0436013c076400f8f9e0044001808d002a0064005897f1986009c4d8802f12ea31144bb8c9118b200e45538b4b164a527c37382d901fe113443d8dbd0236010c007403992ea31144be8bcd12ee00e479d86230ad628dc26284bc807325d46928b8915522c9c10d899f0cbe1fec04d402f80061dfc00a87cf0022023400c8027025a25f45e68ca30016014c2b8800f005e2d4c5588b5b0752086c96485b503b6054412680570da2031407d8cc4805f1f3c4bf8cc312ea31144be8d4912ee324401c8aa71696010c01780b500821d240ac404192ea31144be8d49089a23ec2a384b111ca238c231891f0bba0b7a01cc7cf12fe330c4ba8c4512fa2f3465194b50072010c02c403992ea31144be8bcd1552024451b85b508150086002802080570b1c07180f5027100560088003011a006404b80148033004400c80210005009e4be8bcd00162a5454587731519004612980110b22004436681fb00060eb401c8327004e451c23387cd12ee25d466588dd188a0f6c05684c11c2644dc16b82a303722362013c03900561dfc008832700160a5c128826903f60d04013808f21aa1f4c4bb897d199631646a48deb0322133411e8043137607842af859511f500e60158003006f18dc02980b302d2097401b81e680570044133803900560c9c366841304a207ec005808f0fa625dc4be8ccb179a028c1f88211007a0c549a881db047900e600881fb04ce186c366825104d20d048a3807f09be11c43e68c41030e25dc4be8523179a0094676402b800604b40298095120e0972008c2530021009e001812d0016014c352811f007a0c541a381332666113c072875d0a19004600880270f9a25dc64887eb026a000a008c7cd12ee324422d80030016004401380b30082) (ReplayFast.packedGroup 5 0x600a8003001a004c00e8243025a014c15680bd059e0004171801701fe0d241c182e50086001c004898c803b003400780110006001411582730037106c7b24013801a000c1854011801a003c00280030b6d00360018317002a00dc1298003062e00540058003000a08ac121801d001a0d2408282e305ca0944169855112be00447708e2921920b3c00d801322c1006e001801500360b4c00e801f01de13b41bf911d197d007e00a801d0c6e1eec34386d709ca50ac08a80a68037005400e80eb01fa18dc00d401d84a60054001801f00060944115801d05c6003c00580030486003415686f50692069c172819705a6083c20d80110bf23b64714861f0c42412412b92a3046e0dca00ec005002a003414280f322f900361298005002a000c00e80e7001a0c5a00ec01d002a000c00fc037062d0076001822b0486083c00e801f001e106c0108f64803f0054001801f00ce0b8a00fc00b0006006439f874105a60ab401082330aa217e4008861f0c423b647148d2904ae15f495185db094900760018317002a00f400f8047003a012c06680830112040c038806d06fe0c3c06b868b04ed0046005800f002226344cd80548043002c007801500061b8437a80e705590066339801580060c5c1298003001e002c160822b002a0c2c00c83491da6484c49c4019800a000c005800f00220b041728015061608ac2db851d0c461ce41be808d048638fc802841b0a86266404c808119221364796912105d50056002800306fa005416180fd04b90056002800f0016004400182c105ca08ac39c837d011a021c12182d3041e40144cd89991a52389464888d322be181c89191210b2a0e6c46586250a4e0054171810117f1005600780110016000c002837d011a08ac04382d3041e0b04121900513321ce44cd8e2511a6324430385950a5202dc890915f22460e6c46586250a4e00f401685350142248c2e780a48017001400182e8800b001407b8003062e000c129822b055a094400582e300320b3c1728069009600541a48021006a0aea010c0030022003c12882d30706010c06485510efe090c107841b2a62482445d88bf0ca2332c62c8d4911f637e46f44015802a001200cc077020e14a4057400b8006003c172800b059e00641a48043055a0e0c128806904a608ac169877f00420c2c05483a70a56174c4958933188a330c61080b5204237a4122844d11f50086060800480330014005804b002b1a9401e80dd04b9002e29a80311d5e153412e80af06264692004c00f1db221ac90d811903b6002a003c45b001d00161298003062e000c0028019000e08ac16081090692002400a830b0006)) (q (ReplayFast.packedGroup 2 0x44009801900060054000800700a60a64171825105a61544096822b04e600244c6898f130e34a44a28c45244632c478887ff08c6105447283cd04f21b1c314862b08ca095c2bf4009801e002c73e8012800f00140068003001e004411582730036090a000c003062e0034001800f00160e9c00080cb0559) (q (ReplayFast.packedGroup 1 0x8ac139800700a604b414c82e304a20b4c0078197001226344c789871dc23a744a28c450f061ffc17e841511ae0f3470c82790419003e002800d0016) (ReplayFast.packedGroup 0 0x1298003062e001400680150006002c00980110002))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h110 h112 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z3947,Z884,Z884⟩,Z1520,Z2434⟩,⟨⟨(R u71 Z302 71),Z3477,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),(R Z4020 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1701,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u27 Z490 27),Z3696,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1189 u32 32),(R Z4106 u100 100),(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1935 70),Z2771⟩,⟨⟨(R u7 Z701 7),Z3864,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u27 Z1379 27),(R (R Z2195 u44 44) u59 59),Z2862⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3323,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z921,Z3967,Z921,Z921⟩,(R u27 Z1552 27),(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3524,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4038,Z1057,Z1057⟩,Z1748,Z2677⟩,⟨⟨Z556,Z3754,Z556,Z556⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4123 u45 45),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1974 7),Z2794⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3895,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1420,(R u112 Z2261 112),(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,⟨Z963,Z3983,Z963,Z963⟩,Z1615,Z2537⟩,⟨⟨(R u65 Z411 65),Z3578,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1097 70),Z4057,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1796 u100 100),Z2707⟩,⟨⟨Z609,Z3792,Z609,Z609⟩,⟨Z1275,Z4148,Z1275,Z1275⟩,Z2017,Z2815⟩,⟨⟨(R u1 Z806 1),(R Z3913 u32 32),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1459,(R u110 Z2362 110),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3424,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z989,Z4003,Z989,Z989⟩,(R u1 Z1653 1),Z2580⟩,⟨⟨Z451,Z3642,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,Z2753⟩,⟨⟨(R u6 Z650 6),Z3830,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1321 u122 122),Z4164,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R (R Z2140 u44 44) u46 46) u58 58),Z2840⟩,⟨⟨Z849,Z3931,Z849,Z849⟩,Z1491,(R u112 Z2409 112),(R (R Z3100 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3255,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R Z3953 u32 32),Z894,Z894⟩,Z1526,(R u112 Z2466 112)⟩,⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4025,Z1034,Z1034⟩,Z1710,Z2626⟩,⟨⟨Z507,Z3712,Z507,Z507⟩,⟨Z1194,(R Z4110 u100 100),Z1194,Z1194⟩,(R u70 Z1944 70),Z2781⟩,⟨⟨(R u71 Z714 71),Z3874,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1389,(R Z2217 u105 105),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z937,Z3971,Z937,Z937⟩,Z1563,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z373 1),Z3547,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z4043,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1754,Z2684⟩,⟨⟨Z569,Z3769,Z569,Z569⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4128,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1988 71),Z2801⟩,⟨⟨(R u112 Z775 112),Z3899,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1425 u91 91),(R Z2273 u100 100),(R Z2910 u128 128)⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨(R Z974 u52 52),(R Z3989 u32 32),(R Z974 u52 52),(R Z974 u52 52)⟩,Z1624,Z2551⟩,⟨⟨Z425,Z3593,Z425,Z425⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1812,(R Z2724 u61 61)⟩,⟨⟨Z616,Z3806,Z616,Z616⟩,⟨(R Z1291 u58 58),Z4152,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u112 Z2039 112),Z2820⟩,⟨⟨Z814,Z3917,Z814,Z814⟩,Z1468,(R u112 (R u110 Z2367 110) 112),(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3433,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z996,Z4007,Z996,Z996⟩,(R u65 Z1670 65),(R Z2589 u122 122)⟩,⟨⟨Z463,Z3653,Z463,Z463⟩,⟨(R u71 Z1148 71),(R Z4092 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,Z2757⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3835,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u27 Z1333 27),(R u110 Z2154 110),Z2845⟩,⟨⟨Z860,Z3935,Z860,Z860⟩,(R Z1505 u32 32),(R u112 Z2413 112),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3260 u125 125) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3957,Z898,Z898⟩,Z1532,(R u112 (R u110 Z2474 110) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3508,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4029,Z1041,Z1041⟩,Z1724,Z2641⟩,⟨⟨(R Z525 u91 91),Z3718,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1202,(R Z4114 u45 45),Z1202,Z1202⟩,(R u70 Z1950 70),Z2785⟩,⟨⟨(R u71 Z723 71),Z3878,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1412,Z2221,Z2889⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z950 u91 91),Z3975,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1575,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z383 1),Z3566,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1769,(R Z2694 u100 100)⟩,⟨⟨Z577,Z3780,Z577,Z577⟩,⟨(R u57 Z1235 57),(R Z4133 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),Z2805⟩,⟨⟨(R u112 Z784 112),Z3903,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1433,Z2317,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z3993,Z978,Z978⟩,(R Z1637 u128 128),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,⟨(R u7 Z1118 7),Z4079,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1823 u44 44) u52 52),Z2736⟩,⟨⟨Z625,Z3818,Z625,Z625⟩,⟨Z1297,Z4156,Z1297,Z1297⟩,(R u57 Z2067 57),Z2829⟩,⟨⟨(R u65 Z828 65),(R Z3921 u45 45),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1478 u125 125),(R u110 Z2372 110),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3439,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4011,Z1000,Z1000⟩,(R u65 Z1682 65),(R Z2593 u122 122)⟩,⟨⟨Z472,Z3661,Z472,Z472⟩,⟨(R u71 Z1155 71),(R Z4097 u32 32),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2761⟩,⟨⟨(R u70 Z676 70),Z3841,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u27 Z1344 27) u59 59),Z2170,Z2850⟩,⟨⟨Z870,Z3939,Z870,Z870⟩,Z1511,(R u112 Z2418 112),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R Z3961 u45 45),Z905,Z905⟩,(R u27 Z1546 27),Z2488⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3514,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4034,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u100 100),Z2645⟩,⟨⟨(R Z551 u44 44),Z3724,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1212,Z4119,Z1212,Z1212⟩,(R u7 Z1967 7),Z2790⟩,⟨⟨(R u71 Z730 71),Z3882,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1416,Z2253,Z2897⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z3979,Z954,Z954⟩,(R Z1583 u91 91),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1089 70),Z4052,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1786,(R Z2699 u100 100)⟩,⟨⟨Z586,Z3786,Z586,Z586⟩,⟨(R u121 Z1260 121),(R Z4137 u45 45),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2003 71),Z2811⟩,⟨⟨(R u1 Z798 1),Z3907,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1453 u61 61),(R u112 (R u110 Z2358 110) 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3410,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z984,(R Z3997 u45 45),Z984,Z984⟩,(R u1 Z1644 1),Z2570⟩,⟨⟨Z442,Z3623,Z442,Z442⟩,⟨(R u7 Z1126 7),Z4084,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1874 u5 5) u45 45),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3826,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1317 u122 122),Z4160,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2080 57),Z2836⟩,⟨⟨Z840,Z3927,Z840,Z840⟩,Z1486,Z2399,Z3087⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3446,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4015,Z1004,Z1004⟩,Z1695,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z478,Z3670,Z478,Z478⟩,⟨Z1170,(R Z4101 u32 32),Z1170,Z1170⟩,(R u6 Z1915 6),Z2766⟩,⟨⟨(R u7 Z691 7),Z3860,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u27 Z1348 27) u59 59),Z2188,Z2856⟩,⟨⟨Z876,Z3943,Z876,Z876⟩,Z1516,Z2422,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3236 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3948,Z886,Z886⟩,Z1522,(R u112 (R u110 Z2462 110) 112)⟩,⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4021,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1704,(R Z2620 u59 59)⟩,⟨⟨(R u27 Z493 27),Z3707,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1190,(R Z4107 u100 100),Z1190,Z1190⟩,(R u70 Z1938 70),Z2776⟩,⟨⟨(R u7 Z703 7),Z3866,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u27 Z1383 27),(R Z2196 u59 59),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3324,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3968,Z925,Z925⟩,(R u27 Z1553 27),(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3534,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4039 u45 45),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1749,Z2678⟩,⟨⟨Z559,Z3756,Z559,Z559⟩,⟨(R u57 Z1223 57),Z4125,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1976 7),Z2796⟩,⟨⟨(R u112 Z769 112),Z3896,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1421,(R u112 Z2262 112),(R Z2907 u128 128)⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z965,Z3984,Z965,Z965⟩,Z1618,Z2541⟩,⟨⟨(R Z417 u105 105),Z3579,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1099 70),Z4058,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1797 u100 100),Z2713⟩,⟨⟨Z610,Z3801,Z610,Z610⟩,⟨Z1277,Z4149,Z1277,Z1277⟩,Z2023,Z2817⟩,⟨⟨(R u1 Z808 1),(R Z3914 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1460,(R u110 Z2363 110),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3425,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z990,Z4004,Z990,Z990⟩,(R u1 Z1655 1),Z2583⟩,⟨⟨Z453,Z3645,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4089,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,Z2754⟩,⟨⟨(R u70 Z661 70),Z3831,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1325 27),Z4165,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R (R Z2141 u44 44) u58 58),Z2841⟩,⟨⟨Z854,Z3932,Z854,Z854⟩,Z1499,(R u112 Z2410 112),(R (R Z3101 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3257,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R Z3954 u32 32),Z895,Z895⟩,Z1529,(R u112 Z2468 112)⟩,⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4026,Z1035,Z1035⟩,Z1715,Z2627⟩,⟨⟨Z513,Z3713,Z513,Z513⟩,⟨Z1196,(R Z4111 u100 100),Z1196,Z1196⟩,(R u110 (R u70 Z1946 70) 110),Z2782⟩,⟨⟨(R u71 Z717 71),Z3875,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1390,(R Z2218 u105 105),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z945 u91 91),Z3972,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1564,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z376 1),Z3550,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4044,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2686⟩,⟨⟨Z574,Z3775,Z574,Z574⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4129,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1991 71),Z2802⟩,⟨⟨Z777,Z3900,Z777,Z777⟩,(R Z1426 u91 91),(R u110 Z2304 110),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3382,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z975 u52 52),(R Z3990 u32 32),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1634,Z2560⟩,⟨⟨Z427,Z3596,Z427,Z427⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,(R (R Z1820 u44 44) u52 52),(R Z2725 u61 61)⟩,⟨⟨Z618,Z3813,Z618,Z618⟩,⟨(R Z1292 u58 58),Z4153,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u112 Z2045 112),Z2821⟩,⟨⟨(R u65 Z821 65),Z3918,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1471,(R u112 (R u110 Z2368 110) 112),Z3052⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3434,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z997,Z4008,Z997,Z997⟩,(R u65 Z1673 65),Z2590⟩,⟨⟨Z466,Z3654,Z466,Z466⟩,⟨(R u71 Z1150 71),(R (R Z4093 u32 32) u45 45),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,Z2758⟩,⟨⟨(R u70 Z670 70),Z3837,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1334 27),(R u110 Z2156 110),Z2846⟩,⟨⟨Z863,Z3936,Z863,Z863⟩,Z1508,(R u112 Z2414 112),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3261 u125 125) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z3958,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1533,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨Z315,Z3509,Z315,Z315⟩,⟨Z1043,Z4030,Z1043,Z1043⟩,Z1725,Z2642⟩,⟨⟨(R Z526 u91 91),Z3719,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1204,Z4116,Z1204,Z1204⟩,(R u110 (R u70 Z1951 70) 110),Z2786⟩,⟨⟨(R u71 Z726 71),Z3879,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1413,(R Z2222 u105 105),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3976,Z951,Z951⟩,Z1576,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z386 1),Z3568,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4049,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1772,(R Z2696 u100 100)⟩,⟨⟨Z578,Z3782,Z578,Z578⟩,⟨(R u121 Z1249 121),(R Z4134 u45 45),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1999 71),Z2806⟩,⟨⟨Z786,Z3904,Z786,Z786⟩,(R Z1450 u61 61),(R (R Z2328 u105 105) u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z3994,Z979,Z979⟩,(R Z1638 u128 128),(R Z2566 u58 58)⟩,⟨⟨Z434,Z3610,Z434,Z434⟩,⟨(R u7 Z1120 7),Z4080,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1824 u44 44) u52 52),Z2742⟩,⟨⟨(R Z627 u69 69),Z3823,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1301,Z4157,Z1301,Z1301⟩,(R u57 Z2072 57),Z2833⟩,⟨⟨(R u65 Z830 65),(R Z3922 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1479 u125 125),(R u110 Z2374 110),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3441,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4012,Z1001,Z1001⟩,(R u65 Z1685 65),Z2594⟩,⟨⟨Z473,Z3663,Z473,Z473⟩,⟨(R u71 Z1156 71),(R Z4098 u32 32),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1902 u69 69),Z2762⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3854,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R u27 Z1345 27) u59 59),Z2181,Z2853⟩,⟨⟨Z872,Z3940,Z872,Z872⟩,Z1512,Z2419,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3319,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z907 27),(R Z3962 u45 45),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u27 Z1547 27),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3515,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),(R Z4035 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1742 u100 100),Z2646⟩,⟨⟨(R Z552 u44 44),Z3750,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1213,Z4120,Z1213,Z1213⟩,(R u7 Z1968 7),Z2791⟩,⟨⟨(R u71 Z732 71),Z3883,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1417,(R u112 Z2255 112),Z2898⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z3980,Z957,Z957⟩,(R Z1585 u91 91),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z402 65),Z3574,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1091 70),Z4053,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1789,Z2700⟩,⟨⟨Z592,Z3787,Z592,Z592⟩,⟨(R u121 Z1261 121),(R Z4138 u45 45),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2004 71),Z2812⟩,⟨⟨(R u1 Z800 1),Z3908,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1454 u61 61),(R u112 (R u110 Z2359 110) 112),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3412,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z986,(R Z3998 u45 45),Z986,Z986⟩,(R u1 Z1647 1),Z2571⟩,⟨⟨Z443,Z3627,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1876 u5 5) u45 45),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3827,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1318 u122 122),Z4161,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2117,Z2837⟩,⟨⟨Z845,Z3928,Z845,Z845⟩,Z1487,Z2401,Z3088⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z4016,Z1013,Z1013⟩,Z1696,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u27 Z480 27),Z3689,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1176,(R Z4102 u100 100),Z1176,Z1176⟩,(R u6 Z1918 6),Z2767⟩,⟨⟨(R u7 Z694 7),Z3861,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1375,(R (R Z2191 u44 44) u59 59),Z2857⟩,⟨⟨Z878,Z3944,Z878,Z878⟩,Z1517,Z2424,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3237 u59 59) u61 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3951,Z889,Z889⟩,Z1523,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4022,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1705,Z2623⟩,⟨⟨Z496,Z3708,Z496,Z496⟩,⟨Z1191,(R Z4108 u100 100),Z1191,Z1191⟩,(R u110 (R u70 Z1940 70) 110),Z2777⟩,⟨⟨(R u7 Z704 7),Z3868,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1384 27),Z2205,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3325,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3969,Z928,Z928⟩,(R Z1558 u32 32),(R u57 Z2502 57)⟩,⟨⟨Z368,Z3545,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4041,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1751,Z2680⟩,⟨⟨Z564,Z3757,Z564,Z564⟩,⟨(R u57 Z1225 57),Z4126,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1977 7),Z2797⟩,⟨⟨Z771,Z3897,Z771,Z771⟩,(R Z1422 u91 91),Z2265,Z2908⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨Z972,Z3987,Z972,Z972⟩,Z1619,Z2547⟩,⟨⟨Z421,Z3589,Z421,Z421⟩,⟨(R u70 Z1100 70),Z4059,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1800,(R Z2721 u61 61)⟩,⟨⟨Z612,Z3803,Z612,Z612⟩,⟨Z1280,Z4150,Z1280,Z1280⟩,(R Z2033 u48 48),Z2818⟩,⟨⟨(R u1 Z809 1),(R Z3915 u100 100),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1465,(R u110 Z2365 110),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3427,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z4005,Z992,Z992⟩,(R u1 Z1656 1),Z2586⟩,⟨⟨Z457,Z3651,Z457,Z457⟩,⟨(R u71 Z1144 71),(R (R Z4090 u32 32) u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,Z2755⟩,⟨⟨(R u70 Z664 70),Z3832,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1327 27),Z4166,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R (R Z2142 u46 46) u58 58),Z2843⟩,⟨⟨Z856,Z3933,Z856,Z856⟩,Z1500,(R u112 Z2411 112),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3258 u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,(R Z3955 u100 100),Z896,Z896⟩,Z1530,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4027,Z1037,Z1037⟩,Z1716,Z2630⟩,⟨⟨(R Z521 u91 91),Z3715,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1198,(R Z4112 u100 100),Z1198,Z1198⟩,(R u70 Z1947 70),Z2783⟩,⟨⟨(R u71 Z720 71),Z3876,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1391,(R Z2219 u105 105),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3331,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z948 u91 91),Z3973,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1569,Z2511⟩,⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2688⟩,⟨⟨Z575,Z3776,Z575,Z575⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4130,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u112 Z778 112),Z3901,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1428,(R u110 Z2306 110),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3384,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z976 u52 52),(R Z3991 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,(R Z1635 u128 128),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z428,Z3598,Z428,Z428⟩,⟨Z1110,(R Z4077 u32 32),Z1110,Z1110⟩,(R Z1821 u44 44),(R Z2726 u61 61)⟩,⟨⟨Z619,Z3816,Z619,Z619⟩,⟨(R Z1293 u58 58),Z4154,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u112 Z2051 112),Z2823⟩,⟨⟨(R u65 Z824 65),Z3919,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1476 u125 125),(R u112 (R u110 Z2369 110) 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3436,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4009,Z998,Z998⟩,(R u65 Z1676 65),(R Z2591 u122 122)⟩,⟨⟨Z468,Z3656,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z4095 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,Z2759⟩,⟨⟨(R u70 Z673 70),Z3839,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1336 27),(R u110 Z2161 110),Z2847⟩,⟨⟨Z866,Z3937,Z866,Z866⟩,Z1509,(R u112 Z2415 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3263 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3959,Z902,Z902⟩,Z1534,(R u112 Z2479 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3510,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4031,Z1045,Z1045⟩,Z1727,Z2643⟩,⟨⟨Z527,Z3721,Z527,Z527⟩,⟨Z1207,Z4117,Z1207,Z1207⟩,Z1958,Z2787⟩,⟨⟨(R u71 Z727 71),Z3880,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1414,(R u112 Z2250 112),Z2892⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z3977,Z952,Z952⟩,(R Z1581 u91 91),(R u121 Z2523 121)⟩,⟨⟨Z391,Z3569,Z391,Z391⟩,⟨Z1079,(R Z4050 u32 32),Z1079,Z1079⟩,Z1783,(R Z2697 u100 100)⟩,⟨⟨Z579,Z3783,Z579,Z579⟩,⟨(R u121 Z1251 121),(R Z4135 u45 45),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z2000 71),Z2807⟩,⟨⟨Z792,Z3905,Z792,Z792⟩,(R Z1451 u61 61),(R u112 (R u110 Z2356 110) 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z981,Z3995,Z981,Z981⟩,(R Z1639 u128 128),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,⟨(R u7 Z1122 7),(R Z4081 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1825 u44 44) u52 52),Z2745⟩,⟨⟨(R Z628 u69 69),Z3824,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1303,Z4158,Z1303,Z1303⟩,(R u57 Z2074 57),Z2834⟩,⟨⟨(R u65 Z832 65),Z3925,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1480 u125 125),(R u110 Z2380 110),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3443,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4013,Z1002,Z1002⟩,(R Z1687 u105 105),Z2610⟩,⟨⟨Z474,Z3665,Z474,Z474⟩,⟨Z1158,(R Z4099 u32 32),Z1158,Z1158⟩,Z1905,Z2764⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3858,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R u27 Z1346 27) u59 59),Z2183,Z2854⟩,⟨⟨Z873,Z3941,Z873,Z873⟩,Z1513,Z2420,(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3320,Z35,Z35⟩,⟨(R u27 Z913 27),Z3965,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1549,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3517,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1055 u69 69),(R Z4036 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1745 u100 100),Z2674⟩,⟨⟨(R Z553 u44 44),Z3752,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1214,Z4121,Z1214,Z1214⟩,(R u7 Z1971 7),Z2792⟩,⟨⟨Z735,Z3884,Z735,Z735⟩,Z1418,(R u112 Z2256 112),Z2901⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z959,Z3981,Z959,Z959⟩,(R Z1586 u91 91),(R u121 Z2531 121)⟩,⟨⟨(R u65 Z405 65),Z3575,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),(R Z4054 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1794 u100 100),Z2701⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3789,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1263 u91 91),(R Z4139 u45 45),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2005,Z2813⟩,⟨⟨(R u1 Z802 1),Z3911,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1455,(R u110 Z2360 110),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3415,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z987,Z4001,Z987,Z987⟩,(R u1 Z1649 1),Z2577⟩,⟨⟨Z446,Z3633,Z446,Z446⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1879,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3828,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1319 u122 122),Z4162,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2126,Z2838⟩,⟨⟨Z846,Z3929,Z846,Z846⟩,Z1488,(R (R Z2404 u45 45) u48 48),Z3098⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1019,Z4018,Z1019,Z1019⟩,Z1698,(R Z2617 u52 52)⟩,⟨⟨Z481,Z3690,Z481,Z481⟩,⟨(R Z1184 u32 32),(R Z4103 u100 100),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1921 6),Z2768⟩,⟨⟨(R u7 Z695 7),Z3862,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u27 Z1377 27),(R (R Z2193 u44 44) u59 59),Z2858⟩,⟨⟨Z880,Z3945,Z880,Z880⟩,Z1518,Z2425,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3254,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3952,Z892,Z892⟩,Z1525,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,(R Z4023 u45 45),Z1032,Z1032⟩,Z1707,Z2625⟩,⟨⟨Z504,Z3710,Z504,Z504⟩,⟨Z1193,(R Z4109 u100 100),Z1193,Z1193⟩,(R u70 Z1941 70),Z2780⟩,⟨⟨(R u7 Z706 7),Z3873,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u27 Z1385 27),Z2214,(R Z2882 u52 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3326,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z931,Z3970,Z931,Z931⟩,Z1562,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4042,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2682⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,⟨(R u57 Z1226 57),Z4127,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),Z2800⟩,⟨⟨(R u112 Z772 112),Z3898,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1424 u91 91),(R u112 Z2268 112),(R Z2909 u128 128)⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨(R Z973 u52 52),Z3988,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1621,Z2548⟩,⟨⟨Z424,Z3591,Z424,Z424⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1803,(R Z2722 u61 61)⟩,⟨⟨Z613,Z3805,Z613,Z613⟩,⟨Z1286,Z4151,Z1286,Z1286⟩,(R Z2035 u48 48),Z2819⟩,⟨⟨(R u1 Z811 1),(R Z3916 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1466,(R u112 (R u110 Z2366 110) 112),(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3432,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z4006,Z995,Z995⟩,Z1661,(R Z2588 u122 122)⟩,⟨⟨Z459,Z3652,Z459,Z459⟩,⟨(R u71 Z1146 71),(R Z4091 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,Z2756⟩,⟨⟨(R u70 Z667 70),Z3833,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1330 27),Z4167,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2844⟩,⟨⟨Z858,Z3934,Z858,Z858⟩,(R Z1502 u32 32),(R u112 Z2412 112),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3259 u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,(R Z3956 u100 100),Z897,Z897⟩,Z1531,(R u112 (R u110 Z2472 110) 112)⟩,⟨⟨(R u71 Z313 71),Z3505,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,Z4028,Z1039,Z1039⟩,Z1718,Z2639⟩,⟨⟨(R Z524 u91 91),Z3716,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1200,Z4113,Z1200,Z1200⟩,(R u110 (R u70 Z1949 70) 110),Z2784⟩,⟨⟨(R u71 Z721 71),Z3877,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R Z2220 u105 105),Z2886⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨(R Z949 u91 91),Z3974,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1570,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1768,Z2691⟩,⟨⟨Z576,Z3778,Z576,Z576⟩,⟨(R u57 Z1234 57),Z4131,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),Z2804⟩,⟨⟨(R u112 Z781 112),Z3902,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1430,(R u110 Z2311 110),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z977 u52 52),(R Z3992 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1636 u128 128),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z431,Z3599,Z431,Z431⟩,⟨(R u7 Z1116 7),(R Z4078 u100 100),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1822 u52 52),Z2729⟩,⟨⟨Z622,Z3817,Z622,Z622⟩,⟨(R Z1294 u58 58),Z4155,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2060 u100 100),Z2824⟩,⟨⟨(R u65 Z826 65),Z3920,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1477 u125 125),(R u112 (R u110 Z2371 110) 112),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3437,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4010,Z999,Z999⟩,(R u65 Z1679 65),(R Z2592 u122 122)⟩,⟨⟨Z469,Z3658,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z4096 u32 32),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2760⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3840,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u27 Z1339 27),(R (R Z2167 u105 105) u122 122),Z2849⟩,⟨⟨Z868,Z3938,Z868,Z868⟩,Z1510,(R u112 Z2416 112),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3317,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z903 27),Z3960,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1545 27),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3512,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4032,Z1048,Z1048⟩,Z1736,Z2644⟩,⟨⟨(R Z550 u44 44),Z3722,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1210,Z4118,Z1210,Z1210⟩,(R u7 Z1965 7),Z2788⟩,⟨⟨(R u71 Z729 71),Z3881,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1415,Z2252,Z2895⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3341,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z953,Z3978,Z953,Z953⟩,(R Z1582 u91 91),(R u121 Z2525 121)⟩,⟨⟨(R u65 Z396 65),Z3570,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1086 70),(R Z4051 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,(R Z2698 u100 100)⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,⟨(R u121 Z1252 121),(R Z4136 u45 45),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2002 71),Z2808⟩,⟨⟨(R u1 Z795 1),Z3906,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1452 u61 61),(R u112 (R u110 Z2357 110) 112),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3408,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z982,Z3996,Z982,Z982⟩,Z1640,Z2568⟩,⟨⟨Z440,Z3620,Z440,Z440⟩,⟨(R u7 Z1124 7),Z4083,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,(R Z2747 u125 125)⟩,⟨⟨Z633,Z3825,Z633,Z633⟩,⟨Z1309,Z4159,Z1309,Z1309⟩,(R u57 Z2078 57),Z2835⟩,⟨⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,Z2382,Z3086⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3445,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4014,Z1003,Z1003⟩,Z1693,Z2613⟩,⟨⟨(R u27 Z477 27),Z3668,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,(R Z4100 u32 32),Z1163,Z1163⟩,(R u6 Z1912 6),Z2765⟩,⟨⟨Z686,Z3859,Z686,Z686⟩,(R (R u27 Z1347 27) u59 59),Z2185,Z2855⟩,⟨⟨Z875,Z3942,Z875,Z875⟩,Z1514,Z2421,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3321,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z916 27),Z3966,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1550,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3519,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4037,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,Z2675⟩,⟨⟨Z555,Z3753,Z555,Z555⟩,⟨Z1216,Z4122,Z1216,Z1216⟩,(R u7 Z1973 7),Z2793⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,Z1419,Z2259,Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z962,Z3982,Z962,Z962⟩,Z1614,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z408 65),Z3577,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1095 70),Z4056,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1795 u100 100),Z2704⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3791,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1269,Z4147,Z1269,Z1269⟩,Z2011,Z2814⟩,⟨⟨(R u1 Z804 1),Z3912,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1457,(R u110 Z2361 110),(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3417,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z988,Z4002,Z988,Z988⟩,(R u1 Z1650 1),Z2579⟩,⟨⟨Z450,Z3641,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3829,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1320 u122 122),Z4163,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2839⟩,⟨⟨Z847,Z3930,Z847,Z847⟩,Z1490,(R (R Z2406 u45 45) u48 48),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3472,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,(R Z4019 u32 32),Z1022,Z1022⟩,Z1699,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u27 Z484 27),Z3691,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R Z1187 u32 32),(R (R Z4104 u45 45) u100 100),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u6 Z1924 6),Z2770⟩,⟨⟨(R u7 Z697 7),Z3863,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u27 Z1378 27),(R (R Z2194 u44 44) u59 59),Z2859⟩,⟨⟨Z882,Z3946,Z882,Z882⟩,Z1519,Z2427,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
