import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211535) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 16644104312) (lf 125905424130211) (lf 125905424130211)) (lf 175926021586976) (lf 140202699612367)) (node (node (lf 1433745) (lf 3424567) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 126455917625396) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453701) (lf 127558852591782)) (node (node (lf 84023517438318590189256710) (lf 3342687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 401449) (lf 15906480325) (lf 1135037413930598604)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 52232641372183) (lf 208915598770236))) (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 14228267092) (lf 56628003282983) (lf 56628003282983)) (lf 46734143692867) (lf 193520355377184)) (node (node (lf 1450129) (lf 3440961) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 117661166649416) (lf 3288703013) (lf 3288703013)) (lf 128107132035269) (lf 1117020816129196200)) (node (node (lf 119309428007061) (lf 3408231) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 14966989007) (lf 61030076833839)) (node (node (lf 10671579287) (lf 12482723845) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 136903762043033) (lf 210015244632158))) (node (node (node (lf 1122313) (lf 3195173) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 17046839422) (lf 26940786663461) (lf 26940786663461)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906349229) (lf 14631485526) (lf 15906349229) (lf 15906349229)) (lf 1486230763086635074) (lf 130307900137643)) (node (node (lf 102814874558611) (lf 3408241) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 663629) (lf 1144045712428351662)) (node (node (lf 88521290514576) (lf 16643981317) (lf 88521290514576) (lf 88521290514576)) (lf 1564735) (lf 14698504347) (lf 17249059068))) (node (node (node (lf 1417361) (lf 3195179) (lf 1417361) (lf 1417361)) (node (lf 128104447385737) (lf 109962437656616) (lf 128104447385737) (lf 128104447385737)) (lf 98530627489893313900199942) (lf 61029808365639)) (node (node (lf 117110136316053) (lf 3375445) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 138553766936676) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 68726792478765)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (lf 136351858360472) (lf 1744981) (lf 3080313)) (node (node (lf 93469629776035) (lf 12483354682) (lf 93469629776035) (lf 93469629776035)) (lf 8523341855) (lf 1135028616763703500) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 17046757502) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 1144036915530088654)) (node (node (lf 1695879) (lf 3359035) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 139650057355316) (lf 102816082649251) (lf 102816082649251)) (lf 1477220814650114056) (lf 128108608659657)) (node (node (lf 963857191877664902) (lf 3473761) (lf 963857191877664902) (lf 963857191877664902)) (lf 97318323159184) (lf 5436465227) (lf 1135037413527748780)) (node (node (lf 4228128799) (lf 1105925) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 1540282755446259734) (lf 1711436585126035516))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 6912532515) (lf 1786001) (lf 6912532515) (lf 6912532515)) (lf 55531042021443) (lf 6778806339)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 128106595131529) (lf 61030211084331)) (node (node (lf 7969822186296669536392) (lf 3539303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387137825643986964) (lf 16040714443) (lf 110621361574202983892762670)) (node (node (lf 14966579351) (lf 14227767301) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 136903761928345) (lf 1720444884026638398))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10920688686960707141640) (lf 109961363914776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172895966150788) (lf 13134568224772871192612)) (node (node (lf 29139004497941) (lf 3408201) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 3506545) (lf 120409073901723) (lf 120409073901723)) (lf 170428463464486) (lf 114912791167120) (lf 7315529777)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 8389369941) (lf 3187075))) (node (node (node (lf 1679493) (lf 3391789) (lf 1679493) (lf 1679493)) (node (lf 8560081976655523119240) (lf 125355600674856) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 1612349146651181126)) (node (node (lf 7822230218758660702340) (lf 3490133) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 8389501005)) (node (node (lf 6241624093) (lf 3187075) (lf 6241624093) (lf 6241624093)) (lf 94902964506261946789871642) (lf 186922681532436) (lf 141303956185273)) (node (node (lf 29140078338083) (lf 14228185172) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044462) (lf 1135028616360984732) (lf 3178761)))) (node (node (node (node (lf 1335431) (lf 3178773) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 11275477032) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11880144576919061954627) (lf 1144036915261587614)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 14631256122) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 128108608430249)) (node (node (lf 13745439023113) (lf 3309923) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 5302214727) (lf 7449960527)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 119311441649815) (lf 139104127525053))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 15436226662) (lf 127004935774371) (lf 127004935774371)) (lf 55531042086981) (lf 6913024035)) (node (node (lf 10109040946669330530323) (lf 3490115) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (lf 8560262142083443769540) (lf 13355938164705535475786)) (node (node (lf 17044376608787) (lf 3457387) (lf 17044376608787) (lf 17044376608787)) (lf 103916265447573) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 2214846493) (lf 1785861) (lf 2214846493) (lf 2214846493)) (lf 139100906021021) (lf 1117012018962432152) (lf 141304358756543))) (node (node (node (lf 7379454313395251101828) (lf 3326247) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1333091880732508168) (lf 125354526933016) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 56629748359235) (lf 128108474179749)) (node (node (lf 83417800140907063963435012) (lf 3539273) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243499) (lf 15436824678) (lf 4228243499) (lf 4228243499)) (lf 129207314768067) (lf 7315742821)) (node (node (lf 981886983818403986) (lf 3424627) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149972701069334) (lf 1745091) (lf 1657385143260282928)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 68725718556749) (lf 3252619))) (node (node (node (lf 918828892453732484) (lf 3375413) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1400875) (lf 138549740404776) (lf 1400875) (lf 1400875)) (lf 127007486173379) (lf 13208364209366475784230)) (node (node (lf 47830433718291) (lf 3424599) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 139653681234026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 110016824868412175078228012)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 14832804037) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 1785991) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 6376054815) (lf 3326217)))) (node (node (node (node (lf 1597603) (lf 3162391) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 12483436602) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 6241787937)) (node (node (lf 401425) (lf 3309885) (lf 401425) (lf 401425)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 128107668906183) (lf 136904835670185)) (node (node (lf 1261025489527685128) (lf 3457381) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 3959840803) (lf 7449862223) (lf 7449927727)) (node (node (lf 10805829787) (lf 11274616837) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 136903762043093) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3391779) (lf 1122439) (lf 1122439)) (node (lf 1035920284480454790) (lf 16644186232) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 125907840311491) (lf 1876069)) (node (node (lf 10403111059) (lf 3293509) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 128657088397396) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 13355929156955920744490)) (node (node (lf 1270046982769180699) (lf 3211631) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 103366442524820) (lf 5436465225) (lf 1144045712696983758)) (node (node (lf 2214830105) (lf 15435874309) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913260) (lf 14832853147) (lf 140754602934462))) (node (node (node (lf 368669) (lf 3457321) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 138548666662936) (lf 128105521160359) (lf 128105521160359)) (lf 47834057990211) (lf 127558718357668)) (node (node (lf 99516339626131) (lf 3293515) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 17047437438) (lf 7449600047) (lf 7449600047)) (lf 1053962173398212802) (lf 68726792478821)) (node (node (lf 1946378261) (lf 3252619) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 1761427) (lf 24831082546)) (node (node (lf 87650737709102135901454371) (lf 11275395112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341883) (lf 139103053766861) (lf 3326211))) (node (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 58827831861283) (lf 116560312827956) (lf 58827831861283) (lf 58827831861283)) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 2080563219) (lf 3342685) (lf 2080563219) (lf 2080563219)) (lf 401455) (lf 14027432133) (lf 139104127639757)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 119311307415701) (lf 1153058409375531192)) (node (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 69825364418591) (lf 3260685))))) (node (node (node (node (node (lf 548883) (lf 3244303) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 16912449543) (lf 99517413499043) (lf 99517413499043)) (lf 175925887369248) (lf 140202699612319)) (node (node (lf 1695889) (lf 3473719) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 128654940913716) (lf 102815948431523) (lf 102815948431523)) (lf 40136939708425) (lf 1071984270166769830)) (node (node (lf 711652314142883974) (lf 3375457) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 15906611405) (lf 1135037413930598572)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 188022797295686) (lf 208915598639164))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 6912548903) (lf 14362001425) (lf 6912548903) (lf 6912548903)) (lf 55530236715075) (lf 193520221159456)) (node (node (lf 1712273) (lf 3473729) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 14631370824) (lf 4094042157) (lf 4094042157)) (lf 114912455598217) (lf 1117020815994978472)) (node (node (lf 6789122479188201341064) (lf 3424615) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661720085) (lf 16040730831) (lf 69826438324271)) (node (node (lf 12819095707) (lf 12483338298) (lf 12819095707) (lf 12819095707)) (lf 68723570810925) (lf 136903762026697) (lf 210015244632126))) (node (node (node (lf 40134926082057) (lf 3227941) (lf 40134926082057) (lf 40134926082057)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 7822338331541218279556) (lf 1603340847750594628)) (node (node (lf 46730922074131) (lf 3293511) (lf 46730922074131) (lf 46730922074131)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486246156383649867) (lf 131407411765419)) (node (node (lf 120409073885339) (lf 3441009) (lf 120409073885339) (lf 120409073885339)) (lf 4228276247) (lf 663625) (lf 7449976913)) (node (node (lf 88521290481808) (lf 16644087928) (lf 88521290481808) (lf 88521290481808)) (lf 516155) (lf 999920078253801626) (lf 17249059064))) (node (node (node (lf 1679505) (lf 3244331) (lf 1679505) (lf 1679505)) (node (lf 128105521225897) (lf 116559507521576) (lf 128105521225897) (lf 128105521225897)) (lf 98531217785703672605851654) (lf 61029808365607)) (node (node (lf 117110136348821) (lf 3391829) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 139653278580836) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 8389501029)) (node (node (lf 6241394717) (lf 3473785) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 51132995510293) (lf 3080313)) (node (node (lf 1351717) (lf 13422362631) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 995415378645057692) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3391763) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 10200743953) (lf 125905692598437) (lf 125905692598437)) (lf 6644342851) (lf 1004422578034032798)) (node (node (lf 1433759) (lf 3391803) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 109963645616186) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154248) (lf 128108608659625)) (node (node (lf 963857191810515078) (lf 3490145) (lf 963857191810515078) (lf 963857191810515078)) (lf 434227) (lf 5436465223) (lf 1957999)) (node (node (lf 6375612447) (lf 1089543) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 14967054551) (lf 141304224653533))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 6912598055) (lf 15301640209) (lf 6912598055) (lf 6912598055)) (lf 46734412161093) (lf 6778806307)) (node (node (lf 3422724115) (lf 3391811) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 128107668971721) (lf 59930565173291)) (node (node (lf 7969822190145161576584) (lf 3359083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464594523139899412) (lf 14966972615) (lf 140203773485287)) (node (node (lf 14966841503) (lf 14228168788) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 1117012018962530504) (lf 1720444884026638398))) (node (node (node (lf 110512261243017) (lf 3211559) (lf 110512261243017) (lf 110512261243017)) (node (lf 1333091880732508196) (lf 116558433779736) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 8412670172896167501956) (lf 1603340847750348836)) (node (node (lf 46731190542357) (lf 3424585) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 129758144315562)) (node (node (lf 120409073868947) (lf 3539313) (lf 120409073868947) (lf 120409073868947)) (lf 170428463464470) (lf 114912656949392) (lf 202317522370640)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 516143) (lf 6241820701) (lf 3195139))) (node (node (node (lf 1417373) (lf 3457325) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 1612349146651181094)) (node (node (lf 7822230220957683957892) (lf 3539285) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 8389500973)) (node (node (lf 85837127663781805736280084) (lf 3219847) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834534455804051498) (lf 1531274456545656852) (lf 141303956054201)) (node (node (lf 55528357404707) (lf 14362001415) (lf 55528357404707) (lf 55528357404707)) (lf 139650796044446) (lf 1826911) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3195157) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 12080021521) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 6376104017)) (node (node (lf 1187857) (lf 3178813) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 125356808634426) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 110514274869385) (lf 136904835899593)) (node (node (lf 18143619751945) (lf 3375461) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 6375989323) (lf 7449960495)) (node (node (lf 6375596055) (lf 1187973) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 14967038151) (lf 140754468831452))) (node (node (node (lf 188423) (lf 3522845) (lf 188423) (lf 188423)) (node (lf 127005338443943) (lf 15704342545) (lf 127005338443943) (lf 127005338443943)) (lf 97926090784102505085681668) (lf 7181459523)) (node (node (lf 10134659219) (lf 3178821) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 14631469140) (lf 12684992683) (lf 12684992683)) (lf 7969930299079227113608) (lf 13355938164705535475754)) (node (node (lf 32437673631771) (lf 3506539) (lf 32437673631771) (lf 32437673631771)) (lf 101716973625493) (lf 1712209) (lf 140203773485231)) (node (node (lf 2214846489) (lf 1785989) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 14967087323) (lf 140203773386943))) (node (node (node (lf 237585) (lf 3375401) (lf 237585) (lf 237585)) (node (lf 1333091880732491784) (lf 126454038577176) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 47834058006599) (lf 130307497435301)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 15705260138) (lf 7449468971) (lf 7449468971)) (lf 981897982156300482) (lf 8389501035)) (node (node (lf 981886983952621714) (lf 3473779) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973658265) (lf 1745043) (lf 202317522141232)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 68725718556701) (lf 3260675))) (node (node (node (lf 253969) (lf 3391797) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 139649252048936) (lf 58826892337187) (lf 58826892337187)) (lf 127008023044291) (lf 131407277777095)) (node (node (lf 2080579607) (lf 3473751) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 138555109113976) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 139104127639781)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 14832803989) (lf 140754200232120)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 8523604047) (lf 3178765)))) (node (node (node (node (lf 873787397950718084) (lf 3211543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782947) (lf 13422362641) (lf 2751782947) (lf 2751782947)) (lf 1630403) (lf 193520355475536)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 119310502125705) (lf 1117020816129425608)) (node (node (lf 1261025489527668744) (lf 3506533) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3959840787) (lf 100949364644900102929465414) (lf 8523735119)) (node (node (lf 10805829783) (lf 11275378728) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 119311441764505) (lf 1153060608667254972))) (node (node (node (lf 1237127) (lf 3457315) (lf 1237127) (lf 1237127)) (node (lf 1035923583082487942) (lf 16912449553) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125908377182403) (lf 59930162520133)) (node (node (lf 1237139) (lf 3342661) (lf 1237139) (lf 1237139)) (node (lf 15906250925) (lf 136353669906516) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 13355938164155175485482)) (node (node (lf 1270046982769172498) (lf 3285391) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 101167217803412) (lf 663631) (lf 1144045712696983726)) (node (node (lf 2214830105) (lf 15436128358) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 121510733373595) (lf 1153061708313116862))) (node (node (node (lf 630829) (lf 3506473) (lf 630829) (lf 630829)) (node (lf 128104447402121) (lf 139648178307096) (lf 128104447402121) (lf 128104447402121)) (lf 56630151012419) (lf 129757741613220)) (node (node (lf 117110136283283) (lf 3342667) (lf 117110136283283) (lf 117110136283283)) (node (lf 91277957943850287122169894) (lf 126459138850916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1679437) (lf 59930565189709)) (node (node (lf 4093878299) (lf 3375481) (lf 4093878299) (lf 4093878299)) (lf 101716906541208) (lf 1794243) (lf 2039929)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 139103053766813) (lf 3350935))) (node (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 117659824472116) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8486466154191170060422) (lf 130857454854342)) (node (node (lf 47830836371475) (lf 3211615) (lf 47830836371475) (lf 47830836371475)) (lf 3288703017) (lf 14832771277) (lf 139104127639725)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 121510330671253) (lf 2072701)) (node (node (lf 88255274414894044026257412) (lf 15704342535) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175926021685296) (lf 12913288357382309134366) (lf 3293453))))) (node (node (node (node (node (lf 548899) (lf 3260687) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 16912539772) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 140202699579599)) (node (node (lf 1302663) (lf 3506487) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 136351522422836) (lf 129204227498147) (lf 129204227498147)) (lf 1477224663142154308) (lf 130857387475110)) (node (node (lf 7895918115861830975622) (lf 3408225) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318457409680) (lf 8707854109071898132676) (lf 1067481769849749676)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 188022797295638) (lf 1711436585126035516))) (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 3154436131) (lf 14362484822) (lf 3154436131) (lf 3154436131)) (lf 46734412128323) (lf 6913040483)) (node (node (lf 1204243) (lf 3506497) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 128107668906181) (lf 1925227)) (node (node (lf 7969714099905612644488) (lf 3457383) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125476) (lf 13893198023) (lf 69826438291535)) (node (node (lf 14966579355) (lf 13422362629) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 119311307448473) (lf 210015244501054))) (node (node (node (lf 79790579942186610048679940) (lf 3309861) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 98966247473176) (lf 26940786663433) (lf 26940786663433)) (lf 8412634141899923931268) (lf 1603340847750594596)) (node (node (lf 46731190509587) (lf 3342663) (lf 46731190509587) (lf 46731190509587)) (node (lf 1433647) (lf 126458199326806) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 130857723322570)) (node (node (lf 102815008776339) (lf 3457393) (lf 102815008776339) (lf 102815008776339)) (lf 3422871575) (lf 114912858317001) (lf 7449976881)) (node (node (lf 88521156264080) (lf 16912449541) (lf 88521156264080) (lf 88521156264080)) (lf 4228341807) (lf 1810525) (lf 17249042680))) (node (node (node (lf 1286277) (lf 3260715) (lf 1286277) (lf 1286277)) (node (lf 6789194545579406164104) (lf 117659019165736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217821735768159698950) (lf 56631493189671)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 128658296356966) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 7315693645)) (node (node (lf 4093878293) (lf 3506553) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 186923151433796) (lf 3080313)) (node (node (lf 29139809902627) (lf 13422878792) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 1135028616763703452) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3424531) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 10201735192) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 1144036915530088606)) (node (node (lf 1695903) (lf 3440955) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142137864) (lf 136904835915977)) (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 6376005711) (lf 7449960551)) (node (node (lf 2080595991) (lf 1106053) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 14564384967) (lf 141304224653501))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 15302008932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530505183301) (lf 7181492323)) (node (node (lf 1812127763) (lf 3424579) (lf 1812127763) (lf 1812127763)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035209) (lf 61030076801099)) (node (node (lf 7969822190145161560200) (lf 3391851) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1387141674136010772) (lf 16040714439) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 14362001413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 977398781112287384) (lf 141304358887647))) (node (node (node (lf 6198790635083801870468) (lf 3227943) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10920688686960707141640) (lf 117657945423896) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1630279) (lf 130307766132933)) (node (node (lf 46732801155093) (lf 3457353) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 130857655943338)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 170427658059798) (lf 1761493) (lf 202317522370608)) (node (node (lf 3422855203) (lf 1187847) (lf 3422855203) (lf 3422855203)) (lf 516127) (lf 8389369933) (lf 3219847))) (node (node (node (lf 1679517) (lf 3440943) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 1612345298024710182)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 136355146301546) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 68726792429645)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 1531274456545656852) (lf 136904835801273)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 139650795946142) (lf 6376054863) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 12080783412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 6376103969)) (node (node (lf 139273) (lf 3195197) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 126456320278586) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119311039013063) (lf 136904835899561)) (node (node (lf 1261025489527685140) (lf 3391845) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 417827) (lf 6375989319) (lf 8523735143)) (node (node (lf 6375858207) (lf 10200743941) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 14430036119) (lf 140754468831420))) (node (node (node (lf 319495) (lf 3359007) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 15704662122) (lf 127005338427555) (lf 127005338427555)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 10403094675) (lf 3195205) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 8560226109437932765320) (lf 109411845445267746617638954)) (node (node (lf 32437539397651) (lf 3309933) (lf 32437539397651) (lf 32437539397651)) (lf 103915996881045) (lf 5436465229) (lf 140203773452495)) (node (node (lf 2214846489) (lf 15301640197) (lf 2214846489) (lf 2214846489)) (lf 139100905971869) (lf 122610379350219) (lf 140754603065566))) (node (node (node (lf 368657) (lf 3408169) (lf 368657) (lf 368657)) (node (lf 101716168335525) (lf 128653061865496) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 129757943210180)) (node (node (lf 83418980840616371454885892) (lf 3195211) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243495) (lf 16644784248) (lf 4228243495) (lf 4228243495)) (lf 1053955576194228418) (lf 7315742797)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 1794263) (lf 202317387923504)) (node (node (lf 6644097059) (lf 10201653272) (lf 6644097059) (lf 6644097059)) (lf 4228341807) (lf 12839492372788570325020) (lf 3293443))) (node (node (node (lf 385041) (lf 3424565) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 102266661453876) (lf 58827831877675) (lf 58827831877675)) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 47830836387863) (lf 3490135) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 139654620758136) (lf 3288719401) (lf 3288719401)) (lf 14832738507) (lf 130307900350669)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 14295802005) (lf 136904768684216)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 8523603999) (lf 3195149)))) (node (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 13422960712) (lf 56627600613411) (lf 56627600613411)) (lf 1663171) (lf 193520355475488)) (node (node (lf 1187977) (lf 3375425) (lf 1187977) (lf 1187977)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 128106595147913) (lf 1117020816129425576)) (node (node (lf 101715094446217) (lf 3539301) (lf 101715094446217) (lf 101715094446217)) (lf 1482805) (lf 14027448523) (lf 8523735087)) (node (node (lf 12819112095) (lf 12080021509) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 136903762043081) (lf 2089087))) (node (node (node (lf 1368199) (lf 3522851) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 16912621692) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 1269907) (lf 3162439) (lf 1269907) (lf 1269907)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 131407546245323)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 5436448841) (lf 1076488969238724782)) (node (node (lf 270365) (lf 15704342533) (lf 270365) (lf 270365)) (lf 1135011022429847708) (lf 14967070923) (lf 140203706269886))) (node (node (node (lf 9887797121271134814212) (lf 3522857) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (lf 56630687883331) (lf 1062977070777794724)) (node (node (lf 99516339658901) (lf 3391821) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 128658162139236) (lf 11879702699) (lf 11879702699)) (lf 5167996997) (lf 59930565189677)) (node (node (lf 6241361947) (lf 3408249) (lf 6241361947) (lf 6241361947)) (lf 136351858458792) (lf 1794195) (lf 3080313)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 69823216705567) (lf 139103053717709) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 3359031) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 14631206964) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486466157489704943750) (lf 130857454854310)) (node (node (lf 5838659603) (lf 3244383) (lf 5838659603) (lf 5838659603)) (lf 3288703017) (lf 15906513101) (lf 139104127590605)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 990910679573102740) (lf 68726792364093)) (node (node (lf 95119098552483) (lf 15704580202) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685280) (lf 122610245099727) (lf 3326221))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3293455) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 17046683655) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 140202699579551)) (node (node (lf 1433735) (lf 3522871) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (lf 12101424440460528091144) (lf 136904835916005)) (node (node (lf 963853893275631750) (lf 3440993) (lf 963853893275631750) (lf 963853893275631750)) (lf 97318457376912) (lf 1695823) (lf 1135037413930401964)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 188022327394326) (lf 1711436585126035516))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 1785873) (lf 56628003266595) (lf 56628003266595)) (lf 55530505150531) (lf 7181475939)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 119310502109321) (lf 61030211084387)) (node (node (lf 7969822190145161576596) (lf 3506535) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136125460) (lf 14966972619) (lf 69826438291503)) (node (node (lf 12819095703) (lf 13422862408) (lf 12819095703) (lf 12819095703)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 1720444884026638398))) (node (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 102264782405656) (lf 26940786647049) (lf 26940786647049)) (lf 8412670170696942895236) (lf 1603336999258325028)) (node (node (lf 46732801122323) (lf 3375433) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719403) (lf 128657222615126) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 130857723322538)) (node (node (lf 120407194820755) (lf 3482023) (lf 120407194820755) (lf 120407194820755)) (lf 4228177943) (lf 114912791199888) (lf 7449747505)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 6241820749) (lf 3162371))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034123428) (lf 14631108648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 61029808136231)) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 7315693613)) (node (node (lf 6241361941) (lf 3539321) (lf 6241361941) (lf 6241361941)) (lf 33539064487979) (lf 186923151433748) (lf 141303956185305)) (node (node (lf 55528088969251) (lf 14227767303) (lf 55528088969251) (lf 55528088969251)) (lf 105015844126878) (lf 1135028616763637916) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 3522835) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 11274616849) (lf 125906229502117) (lf 125906229502117)) (lf 6644359235) (lf 1144036915530023070)) (node (node (lf 1695919) (lf 3473723) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 117660227125306) (lf 129205167022243) (lf 129205167022243)) (lf 119310502125765) (lf 136904835915945)) (node (node (lf 18143619768341) (lf 3539297) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 7449747535) (lf 8523735147)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 122610110881991) (lf 141304224522429))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 96218610196643) (lf 15435874321) (lf 96218610196643) (lf 96218610196643)) (lf 55531042054213) (lf 6913024067)) (node (node (lf 3422740499) (lf 3457347) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (lf 128107668906121) (lf 61030076801067)) (node (node (lf 1269787) (lf 3441003) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 16040845519) (lf 131407411994799)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 1117012018962530456) (lf 141304358887615))) (node (node (node (lf 7379382255801213173892) (lf 3309863) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1333088032240467976) (lf 14630977560) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 47833655337027) (lf 130307766132901)) (node (node (lf 46732801187861) (lf 3490121) (lf 46732801187861) (lf 46732801187861)) (node (lf 3154468903) (lf 15302606948) (lf 3154468903) (lf 3154468903)) (lf 129207314800843) (lf 1941613)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 170428463366166) (lf 1794261) (lf 1657385143260282928)) (node (node (lf 6644080675) (lf 1105937) (lf 6644080675) (lf 6644080675)) (lf 1040447) (lf 8389369885) (lf 3227907))) (node (node (node (lf 1679533) (lf 3522863) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 136350717116456) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 1612349146650951718)) (node (node (lf 1677910035) (lf 3408215) (lf 1677910035) (lf 1677910035)) (node (lf 16040583343) (lf 138554169589866) (lf 16040583343) (lf 16040583343)) (lf 100344827939109294114947140) (lf 68726792429613)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 14564368533) (lf 140754200363224)) (node (node (lf 29140078370853) (lf 1785863) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 8523604055) (lf 3260681)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 12482723857) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1614019) (lf 6376005665)) (node (node (lf 270353) (lf 3277117) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 128107132035271) (lf 128108474212521)) (node (node (lf 1261021641035644936) (lf 3424613) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 417811) (lf 7449731143) (lf 7449927759)) (node (node (lf 86441664369572614550798358) (lf 10201636888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 999917878962077846) (lf 140754468700348))) (node (node (node (lf 581639) (lf 3490079) (lf 581639) (lf 581639)) (node (lf 783718705347707014) (lf 16643981329) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907571876035) (lf 106993846205060452603936802)) (node (node (lf 1220755) (lf 3227973) (lf 1220755) (lf 1220755)) (node (lf 11879686309) (lf 126458065109076) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 13355938164705535279146)) (node (node (lf 1270031589472165906) (lf 3342701) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103366442524836) (lf 5436465225) (lf 140203773452463)) (node (node (lf 270367) (lf 15301910628) (lf 270367) (lf 270367)) (lf 851282596235411612) (lf 14832853195) (lf 140754603065534))) (node (node (node (lf 630801) (lf 3424553) (lf 630801) (lf 630801)) (node (lf 101716168335497) (lf 136349643374616) (lf 101716168335497) (lf 101716168335497)) (lf 56630687899719) (lf 129757943210148)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 16913219708) (lf 7449468967) (lf 7449468967)) (lf 1053962173263995074) (lf 7315742765)) (node (node (lf 2214830107) (lf 3539315) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 1761475) (lf 811059)) (node (node (lf 6644129827) (lf 11274616839) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 139103053766869) (lf 3318163))) (node (node (node (lf 647185) (lf 3473717) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 109963242962996) (lf 58827831894059) (lf 58827831894059)) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 5838675991) (lf 3539287) (lf 5838675991) (lf 5838675991)) (node (lf 3288719401) (lf 139654889193596) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 130307900350637)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 121510599237829) (lf 1153058409375531192)) (node (node (lf 88253503491431971867082756) (lf 15435874311) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094042145) (lf 69825364418639) (lf 3244301)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 3154452519) (lf 14227767313) (lf 3154452519) (lf 3154452519)) (lf 1613893) (lf 1585318752055590944)) (node (node (lf 1319057) (lf 3408193) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (lf 119311039013061) (lf 1049465172316979368)) (node (node (lf 119307280490633) (lf 3359079) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834773) (lf 14027448519) (lf 69826438324327)) (node (node (lf 14966595743) (lf 12080685108) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 119311441666201) (lf 69826438225983))) (node (node (node (lf 1630343) (lf 3178789) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 17046683665) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 55531981545509)) (node (node (lf 1220629) (lf 3211591) (lf 1220629) (lf 1220629)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (lf 43435877294147) (lf 131407546245291)) (node (node (lf 120407194837147) (lf 3375473) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 5436448841) (lf 1144045712696787118)) (node (node (lf 270361) (lf 15704563818) (lf 270361) (lf 270361)) (lf 1135011022027194524) (lf 14967070875) (lf 141304359002361))) (node (node (node (lf 1286289) (lf 3162411) (lf 1286289) (lf 1286289)) (node (lf 128105521160357) (lf 102265856147496) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 1892455)) (node (node (lf 117108525703317) (lf 3440975) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 136354743648356) (lf 11879702695) (lf 11879702695)) (lf 6241755211) (lf 68726792478797)) (node (node (lf 2214830101) (lf 3424633) (lf 2214830101) (lf 2214830101)) (lf 136351858458776) (lf 981902380739608722) (lf 3080313)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 8523341871) (lf 139103053717661) (lf 3449251))) (node (node (node (lf 1302673) (lf 3408183) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 125356405981236) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1646665) (lf 1071984270166769830)) (node (node (lf 5838725143) (lf 3318163) (lf 5838725143) (lf 5838725143)) (lf 401453) (lf 14832738501) (lf 139104127590573)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 1761367) (lf 208915598770268)) (node (node (lf 99517145063587) (lf 16643981319) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 140202699612375) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c48287bf10f227241968543168a17bc1f986208493304460f899d00460084185832910e221cc43a87e70fba1f7c4bd8855113e25cc66689c90f7e09244e2877513322c3434a89b4997325c442a4c11983e267465b8995004600841ac876913320c2c194887110e61f9c3ee897b10aa227c12489c9079e30443d1821904461c2c33e89b88493008c00f830104920d1c3df8cb907f533362f78cc8999700940108bac992f0e742e480230042325a664c3cf0f49331e2f78c7d198b2e942c14cc392c223c2660cb4b0b0532fe4be88ec994b150c4728c650c35307e65b899506ae307c621c7730b4e16a44d489a51852238c3ee8ca4983f312465f8767196e26541ab80ed131e2624011801f003a33044cc830104a621543ee88e3185226a4070812900a21a346218c1e99831a543478c41136a26e44d28c9118aa329265fccb7132a0d5c012801f197e27243df89c50eea169c2d489a9134a30a42e4854311c61f744648905090e160430d4cbf996e26541ab83cf0eea2d162d389a918522d1463e4c9d9722244a60fc6930d1a307c4dc8c9d136922564b58894997b18b465dc4570cd132e61ce89c498bf008c0108bfb86162fea60ec50d18bd2026012802118391f6e03e87db101132de07b8c48996b1ea42008cb38e8e1882658c39306d932be2a18620995b32643d04cab923e25f44634ca9937232444da4c6798ce15b2653c8e312e22412652c8c918b1328e30c848c989331244d64ca18bd6188264fc3ad0f31327663d8c9090bb1f9442e4c9b8e4a1e8242bc96110ad32665eb8912992f0cb464acc8d0f05324e5f98b8c992300940118bc8991f10fc32a4c8d960621d2645cb0311c9322617c8ba6990f1c54642c6250cd1320e312866c990330a44d44c7f8c4a1c543354c7d8bde1e9263dcc5510a931e63028c778e6a1ed263ac46f0cf531ce30e8c718f4231be5eb890298db008c010801f02360cb4635cc5d104131a6175809098cf23943118c658fbe241a5a2cb4512f5318e226866898c3317444f4c5f8a1e1e8260fc023003e1a6460f4c5d92e221ca62dcbc50f413166012801f18af150c2464c5592e22452629c90d104d2e8e5d187a298a321f4627c97d113931363ef895e905725a44154c4b92be25844504c498aaa26c2623c8a1188b1f7c4af875e9887088c4dc4c418d322f9261fc7a50a321e8a61ec3fd1877171461cc3850f2d20b64b5882c986f008c00f8c358602094a619c6e317152f663b08bd90f4930c62c185170f4130be38d87a0985b1f9c4bd87a498570eb41be4c29804a00842b44c2792c62d7c3354c25871a1e0a611c877049e21663f0885898431bfc0384c1f849e266260ec5c90ad9306e4ae8c1992e225ba60bc5990ee530562ce876e982723242464c118046008418583290692303e5908870981b1f744904bb5976a093a5e3cbc710b1302e58b887c98131c2c33e4c07973a0c9243dc7e510f530165ff88e298071f9c600c97b0f452ffe3ee8bfd92ba1d825fdc76312ba25c4439832897f31f8c4744bf792262fd63f3894d929a1d625f9c56917e324644a388e697df0ca45f6c8e917d7243443c4be991922f9e4b888e297cb0d543ba4be38c8e2f865a8887697bf1c545eec76517b71e8c5ecc95b17af25f44bd4bd589122f4e226868097a32e444ad4bcf96ce1d8a5e6c95f179725844a14bc98c4a191a5e3c94712c52f1658b897a978725644264bc186d622263f38888976b2ed442c4bbf804600841944bbd887e12ea5ddcbb710b52e9e03e8ba710012ee6343876e976f1f8c4674bb58fc22ece4b1876497631f244158136975f1bcc3ca4bad91c615a25d5c5a30edd2ea622f85830a3219a25d3c7cd105a04da5d2c8f1174725844c04ba188de1a025cfc803118325644604b9d8ec62d965b28872973711bc5ccc68d0d012e5e4188865927621925cac30d07260c925c9c871172325f448f4b8f89fe01c25c6c42f0c8d2e2e3128644971305fc2f384f50a061b2a5b4c4f516d12e1e185897b13021f9c3ef8871113a220419383fd021e0d2a5c2c2c704f52e0e20484dd098210d45c0c8d312d222ca5bfc6590cae14042214b718a5a2dc25bec7370a5a02425bdc28f0d992de631386d10d652dde118868f0d012dd631386d90d612dce4b6892b92fa24aa5b8c2ef01212dbe10c81e096db0a241c14b6b8cd6092c48f897d10a52da627b879296cf24545b2c97112b92d8e07f80fd16b92d864418b5f928e24925aec22904562c26584800696b71ffc03e4b5992861d2a5abc0bf0acd2d560f1865a96a70f9430387bc96a31f8448c4b4f81ee0d2a5a6c42f0ac92d2e5a288ec96931f744398326968f1f2c0034b458fce23825a1c65b0caa1a541084b27800e07d45934b418aba156c00d4b3f8bb201c259ec3b116212cee36386cd058213dc0384b3985d6078259bc1e303c12cd64008b3380ba1f343fa4b318e1a19aa597c7c9018e2cb63e38006965713443654b29800e2c9e02e87c712d21fca592c76306922c8e4ad8b2192fa21f258fc7bf0f692c763df87b69637160c58cc8ed162f1f9c58ac95b0eb92c4e48f866896231bec37c8070961f0f643d14b0d8dc62c2e1ce8780961301f43e5896b10012c1e400807c960b1dfc581c7df12e52c064a6897d12b52bfe20a86c495fb08c43404afb83fe0cea57cc20d0cb1) (ReplayFast.packedGroup 6 0x366643e897d103d365e2b48d95817e0cea6c9cb471469364651e8d8f8db21e025e5c5b11422079c0f8894f11c628d431389cd131e024c5e58a1d0b4616a45108a0d086210a46c585670b9601743f987c90f8e363600383170eb135c6051809d0eda35c26c5c9cd131e024c06180cb165136262e7877e979716c4508842f1442169c50680431afe289432085431795361e1d68a191b0b0c4c3ac4bcb837e2f2a6c1c7bf0f2536063c98a3c979703dc18081190eaa1f5e5e588228b63253c0f18a350c4e028404e87d7146216c451c868f04de0d5450a830b0eb135fe2ce8599143a10bc5104d7d879e35ee1a48ba3110116c62d88a35122a2d1a6bcc78d06f535de385867a99430f3c1a74b478c4e1f4636886428b631f5c51a863900c601843828641083e28c411f89150c4e27344c7875d12be1f7c4a185b10fa2328450e8d310846150c51087550e96166c5a38713141a072411680ef1a97001c4258d2f92d61f2a650c0a3013a1a4423784b4968f0a843ae895f0fbe250c483895b0fce21f43208627139a263c0498d31085a108c2a18a210e96166c388870f0e2628345208d4b01e60f0403e87ff0f921fcc02e81bb19411f463ae89650fc6209c4af87df128622844ad87e710fa1904518823f125a24540f18627139a263c050809d0fa22d1c1378691143a150c3aa82a1069a0c2c6974b47847e27344c7834d061628546978353054e0a84426ca0d106b06fc20147d18c8228c411f81e3139a263c050809d012608640e482690d222874698842d0a8628843aa874b0b360a841668a0d045a21243e487f3107e01740fb87cd819206ec08a45b18eba257c3ef894312b61f9c41a8641146208fc0f189cd131e028404e8093144a16c410c81c904d21a4450e842d0846150c3aa874b05420b34388822d1092212c42687c90f9a1f443f987cb10060174003807d037a03f409885f1079a065a2d8ca2503c6107c320875d12b61f9c43e88ed0b6203dc50680fd01fe03b44af87df1286241c450875b125a21cc31389cd131e024c6bb8349078235e41a98a1503da07d41e783cb148235ec6be83f519421d2c2a1853b143a01f42d2880114421f342148b4699431c2c3a38ca10f7935f63a6875508061c4427181bd166b2cd403e4d7b87820e141f8839d07e61d3451e870b0f321ef42e285eb0c3935e6050809f013a09bc0918691017e28742d5854301c21d5450a83f1064d35de11f89cd131e0c2c1a18d2f1aeb0a9c6b9c2a107f516c62d88a0d145235cc1a9834d061628526b9c0a1013a27444c9826504622d022d8ca250eb6028c04e810d0b621a446b8c4b51adf11342c34d6d889a35ae07b85869a5f0734189831703ee20fc3e487c710be001c20486b11a5e1ae26b4c2a70542100a6a4c0f706991f5e51a86270da21c343eb48b9995612123ebc23f122a078c4e6898f0142027404986431a8e28e43ae895b12be25943f387df0fc6247c4a188270cd619a43a5874d0432072420384e30902142c15082651ad228540fb8353107e21044228a0d0f921f343eb8d490f8e1fac45c8007009210cc06181169a8f107c32f8d47143a10bc5108599144a2c4e22b85430e9624fc4be8b129a8f028c050809d010602044e8859d0d3209a46a384b49ad3238c43989cd131e024c3ae895b12be1f9c3ef887d123e250c33586690e961d3420384e30902142c6b487cd0f961fd445a800700ba10cc18880c5064e05a42b34d69859227340498801117e01f42308d67879a03fc6b2c30b0695358e35d86b309c213026b0c71f19a9357e0db83cd080135765148d5b8a9e28826acc35504dd355e5108d558bae28a26a9c0c9064d35462b28a209a9f03342b44b17962e247a6a6c38707f9352e4e6898f01260d241a781cd062e03cc5844d49939a263c04980ef01e62d726a3c23d003211f26a2c30d070e0c926a1c6d11a6135062ff8a289a7f1a4433d4d3d8fe6017269dc1f3171934e61ce8d379a261e0a582cb0512bd34d62d48a0d1a6703342b34d31885e190a697c2d304f534b61888b2c9a572fcc3214d298b0615a4226841f09692cb63e48b2c9a4f115c2c14d25960a2392691c75d019a347e68f89649a4325dc68fcbf90acd34761ce87829a3703341934d198c862c1448b4d178da634563bf8d1397fe25ba688c4b51439343e21786431a1b2fc42b24d0b883a33f42db87929a132f8432247a787921e9a469c96911a50eee20a84f308910ee61dd806b0771341e3c18d0592da340e3f3897b161d340627e84f90ca933fe11a868099fb2da42694cfb89fe110a67cc4ff089133de32c89b699eb010c08d4b3f8bb62cfa679c46d0cf532e665c887299e3083419d4cef87860ff2676c5eb199130166028568919b251c4664ceb8d9e1952674c2190d0933961248ce519cf336c4d44ce58a9e26c2671c44d0d09338610c834899bf0f6463e4cdd859a10025d6c7dd1759336e3b08c2919b32f9c4ae4cd7857a01c266ac3cf0f45334e3f1891a99a30d5c3b94ccf86ae1dc2665c7e711da160a64bc78d0cad31263bf8c4397ae25b261bc5a10ee9307e38a8c0298231a4c3468ca8849327041248cb7132a307c4ce8c43004600841ac899906160ca443987dd10aa30da5a2c6cf0ea109264e08c49183e267465b89950046008412485a70b5226a44d28c291996325c47487dd138a)) (q (ReplayFast.packedGroup 6 0x186a3f1cd870fc6252270cc8f51c2f24344424b019602361270acd850692253c4b8887e9c27256c1858bf49c2323bc4b8894e9c1f238c3ee89050c392d2e22b842f0b062d2c2b24e0d9bd62832705c0bf1a3f347c3b04e09837e1d8430e8c6598ca257a703c3850f05330666085669c0b1134051809d08ae287434984b3145a107c0f98bc89c071a1c51882231c030c041284dff81ee06fc2c288ed0fce240c30e4ded819a37b42b34dfd837e18726fdccbf12b516ce2d98a289bf301fc02f80bd029d37de25c8a1c9beb027c04e807f13a2049405d810a9be7017c4c980b701d537b66f688e09be31f9c47685849bdf37bc1934ddb8106342c3624dd9810201fc6e2c3ad07cd355e2b2842f143a34d450a835514223556180874c995b290451a85b119591f7e2d88a350fbe2904656c5ef19591f862e287928fbf16c451a86271aaa28f436c8645122e1f7c4b987e1143a168c6d38a208fc328d431385b11aaa28f436c864512321f844738d57144210bc6c4c5c90ac9355e3b38a350c4e16c451e86d90c8a245c3ef8973122a1f744a089050b4e28346c48d8f0efe17346ec4d558b6228d43138de10ece018431c80630e0a1e4c6ab85c512321f84473876701060204031805f0ac215942f1842f143a1a3439e85b30f6934a62d88a350c4e18e403180611aaa168c5108d290ece3712694cd550b52283451a8d291be21efc51e86d91bb537c66aa85a3144216c451a86270c72018c0308dc58da2191448c87e111ce159c2e285c91b8a28f26f7ccbf10e134a66aa85a3144228d452085ef1a52379e38787a09a53028c04e897b13021f9c3ef88e111e234a26dfc44d096932b631386d10e1e32b43224d55943a28d42d88de71442189c31c806300c21c143688645122624543f387dd12f625046df8a350da2169c5068ddb0f7e35543c94dbf9b7e29026f6c7e711da37ae07b85849bd317ac38587b49bcf189c2178c929bcb2f3c5c64de38c4e1d744ae87dd122a378636886449bbf0e143cc4ddd86aa1dc26edca350c4e16c451e8645122a245c3ee87df104224144a089731b1e1dfc0b485c90b9a28842d18a1d139a263c04985431b0e1d2c16682a30e2201743f987c90ffe06fc03e8115032618826ecca35139a263c04985431b0e1d2c16682a30e161c44387805d14821fcc3e487b50ffe17ac03e81b50c41375e02e84c111a61fca6eac75916032c043b14dd3837e32ba6e7cdcf0b6228d46e8c6270c89373e3688a349b9b2e7419648a7979e19123f2c7e5114d372e4bd87e71b93244c3224dc58e0a1e4a6e0c71f0cd136563878bd49ae325cc3ef89170c8935065208bd58bde1e823c3c5c90f0e159a2d8ca350c4e078c2d887dd104224845ff8a3917aa365450881f3142a350419d8337017e0e141d68d71147a289436c8dc11b6228326e0c5a70b52288450e842f0b9215a43c3cc8b0f0d350631381e31b2a28440f98a151432350405f8dc1141a169c2d48a21143a10bc2b488e1129b1f9c4a64dc19422350405f8d711b6228926b8c59d0b42287450681bf19e935060f1833a97ab2ffc51c85b10fba232443f876d1a8228541aa8357142228346b88a1907860c4c1a5834901ee08641218223144a28c42ce8d7f17aa28726b8cbff147228d42d887dd10fe350450a8357141a0d5450886d1128223bc41081e31b82289407b8dab017e0cf46e2841f1ae2371e1808d871439371651a86d10c4e0e141d68a3d0c86370e5818d8e9b8316c43ee887f17fe28e46a08a1506ae28341aa8a11119216746bf8a1d0086315a6a0c76d0ed6078c050809d03e628441ac8269141a0864185834d069203dc1e083cf144a29046a087b89b7f1b44387874b0f42150c2f78a1d0b3a28926dec42f18ad36ee189834a9b731c2c6dbc2230cd536d6120874c9b2b028404e826504de08643478b311461364e3c38b039606245a6c8c5430e95361e2a1875497ff2ffc2d84bcb88ae19b2413c71f0cd516c651a894f12de16c45088bcb1b26209c1b0838503e628543138d9103c6361a6c6c34904820fea413c5b1142236340f98a1503c6209c50680e10679209e2d88a1103e628540f1833d179628e46ca876312ca1f8c4138db3817e36c607b8daa9b5f10b43214dad8846113c2444dab837e04526c9c5b1142207cc50a81e31b260cda6d4c0f71b3b0f0c1a54d938b6228446c68bcb1b2628e2677c1bf19dd365e070833a9b2707cc50a81e3067602fc0708d93141936365e58d950b6228440f98a1503ce07c44b7894f122a238c51a8a210db6189c510857f03c616bc6c685650ace190405f833b067a361c1c287851479363631389cd131e024c2e485cb147a01743f987c90f8e361c6cb84291b19361e0908d87067936562d88a11179628e40f98a15122a238c51a8627144a36542cd8d9d14421b3c36c86410ec628f44ad87e70aca17143cc83ad14322536189894c9b4f17243bf4da58d9e368e2e287989b2b2f2c2d88a2506c236526d0c6cf0f31367e111866c9b3b167c2cd8a1d1a6228826cac5b1142207cc50a88e303c63654506859f0b362874510842f1b2d366e05f85689b2b16c45088bcb1b2a28e2600c3cf1801364e1c28d929b2b07cc50a81e3066e0e146ca8d928db7189c36d84310c85364e0df876512be25943ef87e31142209c201824702352f2e48a8bcb1b25) (ReplayFast.packedGroup 6 0x28742d48a0d1e6b043c2b34f3398922f52798c6d90efd3cbe367877e9e5b25b4795c97d12f63332782c6cf1d5b0c043aa4e998146027422684571d313aae3128e909d2f088c3374d41927e348618087529a2303346904b418e161c543da8a408fbf1a4c25d84b9086e11f23c8c7df0b663a3475687df14523a344c989d1168216dc2dc8791143235042eb80630ab6112478c8f050b8a29042f78cdf014602744c0897b12c225f447889030b0638c42268d108f230a3c3658791070135063ef8f0514523c644c989d10b8a3a5c51e85d70de6288432a8657083e1594470897d12f63aac385872b1a813aae755867c9d2f28a402f80630ef63a5a765c5a31d953ca64b088e50ac93c8e3718f229e4f322c2b24f2592c22392791c42f1e4334942b24f1f92e61dfa782cf051d193c763a58f1b8fba2502782c68d143a1a1c51687df1e3228a42d985c50bae2884217856511c625c44828d5b1d5b1efc6fbc72b0f69356e52085ef1c611f7e51485c5146a1f7c343868d145a287431386d11ab6175c6878a209ab71b443138a3d145217143bf897312c2245c321842f1ab51f7e51a87df1bee3a32755c1db168137de78c80a3013a17143b787bf14821c3c2f787a1130225ec4b0897d11e2240c2c18e31089a37da3efc7df1d1932b64b08916980325b44be8c008fbf3c643ef8a350102020c65687bf14821cfc2f7870f0cf61e842268cc4995b17142d98f191452175c51087df195a28b43b8899313a23ab41ab8eab0cb2081c5a04eab941a3c6407b857f1452175c2d68a210102017c4c980830b8a107c24785650cf6238439f855d12fa3c14073887d11da3aaa756c5c50b663c6451485d714421f7c6568a2d0ee215fc0408083142a3c6c3ca86cf1e3a28342d680cd1a6a23a448688791e3e1964247867b0e7e1ee41e08eac9e3f28a44c989d103c60ca41868a19168216e40ee83809e3b01844c989d1010616a41ac8a1d14220c046c3894312c223942b2841f0cb2084400c81db08ee1a0278dca290bae28842e283850f22195432b841f03c61594712c8e9121a21e472d4cad946a018403186390b6234a436887050f2a32b450a80cd141a16a47128a1c995b020403f83ad07ce1ee465647df8d0e1f7c5164f1994523c5e2aa8a249e0f25844114e179e0e260a467ce17119d3c561ad87749e270c2c7848d1c9e2325844654f0f8e163352786c1610c393c2e316871f1b6d3c264b988810695221e45488869e0f2d7c3344f0587823bfc781c3c314313c061e78a409dff16cc6fc87b89dfb0e741934efb8c4a1b8c6984ef98e161b1a77bc42f0ad93bd638a8ef38eba257c4b0898119a93bc637187dc9ddf0f043d14eed81720df2775cdf914313ba61e084009dcf1c3451a4ee58a863b8e0df86229dc3160c3348edf96be23ca76dca310ede1dcc76d869914223b7676e89611286355276ec9231c653b6e50e869f0a860d643a58a0d128a06fc4a389090c453b6676488a29daf0ff41fd81bf060228341ac8a109c471c2c7114ed59c561e82769c0ed1da304945064ecf846219f2766c6870cf93b2e3498bbd814602745de4ec9928e2512763c4571d8b150c2424d0b80c2017c04187bf0f2a1ee46ec83b706e6342c3654ec38102020c3c586f317721cf2760c75d19b333642b24ebf9cfa160a75ec20d0d1619625f5c8e917d60c9a75dc7b50e16373c5188eb988ae32126e7c72b1b9d3ade3688dd09d6b1c5422b8eb3998a1e82758c0f71bd60f3c70c834a9d5f005400c855e9d5b03dc066830b0ace0d2c59088e09cb339641fd4bff946a1b445ff8dd09d5701840318587069e0d2c226821906160c4c50a8a19075a1e5419e87050c9e1a02754c75706913a9e1a58b630691200e401807c9d4b03dc751c4570b0d3a8605f80ed02453a7e637861c9d3b188c485c90d12153a6e369877e9d3312cc50e4e978a9e17a25b9cb730d653a563368b630b0d3a3e10683609bf33a3c1be85b91bf13a4e60d87889d231b8c3214e8f8f1e3a36031805f0bd23a2e2a785e69d13027c04e83570b4e399a743c54f14513a1664a83249d070e4c3c14e8181da161273fcdf906f91f763ee896f0efd39f665f89029cf71c543d04e798ebe1b8c5824e778c4a367a73accc9073a3992739cb9112d939c63ab866a9cdf25e443d83249cdb1d2c735c97b1cd325f449f4e6781c204b2732cc430f05398e3bf8e6198861e8272fcc19120939763478a1096b71c3431686688f931f241158b5a9cb70c2c1924e59870a1b3c3ca47e38fc6242a729c3c11ca61d3272bc7bf0eaa1d4c367870b0e1a376c51a4e558782394e38587b69ca30fcc30e4e4f86ba03841b04e4d83e62e2a725c41f09651f9e3f3897b1c8d39262d08cd09c8f0f3c3d44e458d0e1d02721c0a3013a018c4c984b30972107c7198693123e28b422487e715fe244c720c6cf0c852e7e2308b9f00f931967188c650eb938fe051809d1c7b11bc346859d097138ee2ce87749c731d7c51c4e3786ae37f45064e35819a0ca2719c6930d3228b450886251b6d38c62a1861a981b088c3ac866b181a253a717c3cf19920d24716c981110325844404e2b930238a64b089229c4f07cc1928be1171938962178d0d0c95388e38786c5146938863b0895b0fce25ec6644e1f8c4a08a43354e1d870e0db270dc4570a86160c47687e71206))) (q (q (ReplayFast.packedGroup 6 0x3d4e621878092df25c44b787809ea316a43ba4f4f8e561ef27a6c2290c6219aa7a5c6990b3a1dda7a4c71f0f413d1e147837a9e8b1b4c55c4f438aaa2aca7a0c2f30432099279fc1af0c413cf634a87709e771b8c3c04f378dc63b6a734c74b123f39a448f4f198d3238ea786c6990ee93bae4c087a09db71d343c08ed798322502769c43d0ca93b0e1c1837b02e22cea75fc07d0ffe1fa2381c6cf0ea91c06380806f0e0522f64b488bc9d7709043224e998c8a192c314843292472584491866a9d2b0c4c1ec836c9caf01b4035870487d711b434043e987d6022c1f44c4f837e37ac1fe8c4f11d9390e4b989070b9e3c343c14e1787c217e43d24e119cda2c3a706c7571c2e1e8a702c66f17472e8c4914dd986020f241fd4d858bbe1774038425d84be097425d4d6d8bda18846adc50b0b05355e036806f076d351e2a1870d0da61d2a5e8c75f17a219b269ac33b066e05ec0734d0f871a2a5a5bfcb7f005a1962685c6251a1d334e1898c6b87860d224a7c94f0eb131a61008656969700f46344b41885e2a8a4bdc9f10121257e6358326924b15fc78c487383e621cc72649199402024248bc5c3083a135248ac6250c4e2b92471cd851c2237aa3ffc9690ffd21ce5f083249047105426a480195aa168c55147f58cd2327432147f38eb238442c147df8a9e2b5a3e5c791147a043c51685c50dc628f468a8a388f771f143da4791945a1e440878a3914523c642eb8a210afe028c04e85c50eba3b043dd895b083e10bc50685af12fa287425988ed1ad91eee5188f191452175c510810f1472028c04f809d0b8a1d74760895d12be256c20f8431085e10a44b8896112fa287448a88e310e6241c4768567017e1f2c2f78a410f7612cc092844d10451f2e50e810d14622734051809d0126263c2c185850c36187422680a70a16057c25a84630d2222fc508896b0fea204c3e5805d01a2001c3e4c1ef07320c3c19247bb9452043c51c85b317fe1cac3da878b0b6e1b123c8cf191452175c510810f147228b44e68093131e171431287bb0eba3b044b1895b0852251c4be87908f77043c51c8b190b8a3c640878a290bae15fc5108a390fbe16bc2d5844d145a3b04218809d0146107c25a875d12ba25c44718567122e29044ad897d10fa257c4b0890712c6251c492891508ba117c312865f0d3a1eec2c285f1100219ac48c87c9139a024c4c78353142a031c5ae47c9843218944e680a1013a024c4c7826503c61914373805d0f921fca48cc9cd0126263c0628b5c90031d744af8961120e22844b18947128a25744b88915139a024c4c7871900fa20044b587f51232188c3a18747171635a402e816508052466049898f0c2e06f402e86e705fe1d523ddc0bf1e32117422f85b3139a027c04e8093131e17140768581014e048c30e8353036e28541858b5d0cd60d2438583c107863bac3dd4917947228b43ae8963128e249422e845f0c4a2734049898f0bde161438a8b630cd523c6186832491d315945f886468fbf28b43ef8a20904703b42c347df8c4a2734049898f0eba3b044b1895b083e10a44a3897d1d321e4649288ed17523a52087c79114621f7c516862510463c645148e8d0bae28842d98081010617144748a1511e229043a085ef0e2a2d2c770810f143a11346f38e43146923c651887bf0f722d046ec87950d9e3b6a474ca2d0c4a288404f809d1326018c4748a410f7e2d044788e990cd224844928971128e238c47985670b0e02fc0668ed291e3156c22448e98c4a028c04e85ef0e2a2d2c50e8ee1089a3a6425c841f0d32159450888e919a638123efc8231e321e44518857f014602744e880830b8a1f7c50e845711e229046ad85ef1d7d23c64118e8d0f2216cc0408083163e1cf47618d0a919710bc2428be90ac9208e746897b0f7e28a42d987b907821e445188b410b8a3c642eb8a211e6e208c490891f124625c44be8961122a238c49f889d119628b43128565085e28742d48d35141a285471b83850f2a1b3c6ab864511cb078c19b482394523a344bd87bf0b661ee41e0879114622d042e28f190bae288479b882311c62394473897112c2251c44f89411196246451686251d7628742d48a0d1c6e0e143ca86cf0c8a190c3a681e30602351c508482394523a344bd87bf0b661ee41e0879114622d042e28f190bae288479b891712c223c4411858308ae28742d48e0c9c67078c5c54917814602744658a2d0c4a19a42b2844d08ae107c50e8e330969232e4a188a10f7e1bcc3ca83851dae1dc43498695143a28442a183011cad208e5148e8d0b8a175c5108565083e28a474685b31e321e4451885d7144225ec3df8b410bda232c50e85a9141a06fc4788823122e028c04e8f3b089a11742c084b50d261a645168a110c4a10c46d5866b023208741218d8b0dce191279dcd6b1e31232e47888cb139a024c4c7854308ae12142c3866f08422d8a71bc1bf07f925ee78c8e8d1452175c51085c51c6e285479d898112f625844be88e5120634d46ad8a1c9e773c643c88a3114823ce62f78e7a9c6f3c643c88a311d1a28a42eb8a21148217bc38a85c51c8e043e04f809d130225ec4b0897d11ca23c448185670b0a187471b80bf021e03b40918a0c9e6f28c40408083146a1cf43868b1f148217bc3d0898112f625844be88e511e2240c2c28d5b0c3a) (ReplayFast.packedGroup 6 0x282629787410c1b022c30846098c1a02343044a05811202143084a019c320d324fec1a90215014604e805093f31b4c3718adc93eb1b8c56749f181ee293a4f6ca910f020e4c53e49c7802a271a4f4c67d0d0a126435149e587261b8c4e789e1991a1e024eec06d0299276601f803d0d092756312888a93a31b144b4870892c307744b049cf83e62e524e3c0db13670cec19c82bd0425268e2d189938d1a1dd24c6c30d03e60c924c4c3c307f525c62d1896b8d261dd24b4c6c5056a1b324b0c2b10421256618983c304460d244abcc5107f5255611182511bd6011a4a9c1f1171525461858fc6803726bc00d494f9356253a4a3c9c7128d24ee4e1893a9223272c488490d937e243247fc9a711fd23d64cf88f491bf265c46f48dd9376237246cc9b711b123564cd88d49187268c46148b1936622c2048c993012122be4c988ae915b26444564039804e00e2017c98b005d226e00e889a842b00ac10a42dd85ba3d9a028c02700a10136013804c809f009c0274047812a011a022c0950089012604a8048808f00c4023404580620112024c031009102464c680908027004c048401180220242007c00f0121006e4f6801a929f27a400d4947940a006a49dca0100352446504801a921b27f400d48ff93ca006a47ac9dd0035237e4ea801a91bb27e400d48d993ea006a46ac9d90035230e4f0801a916327c400d48af93a2006a456c9cf0035021e043801a810b021400d403f807e006a01ec03d003500e601c801a805f00bc00d489b9312006a044c089003500ee01d801a80bb226c02e40079136001a423c89b108d214644d88508fe3226c3f8407d91fe01f23eac8ff0fa922ae47f88d8915323fc46147f992761fe23ecc93b0fb11f4e49d87d28fdf24ec3f747cf92b21f3a421c959108520764ac881c902b256440a47ed92b21fb2448c96b11a921864b58860908325ac420481392d6204a42fc96910bd21264b48848903325a440c483d92c220f241bc961106d20164b08804911725c44a744ef92e213ba41cc971107120364b8880c901725c440540b192e202c2437c97111150b6e45482da900f22a4403416b915205aa3fec8a90ff921b64548890905322a44144833921a20ca0cbc90d032d21ae48688f48823251c20842ad928e0ab20ecc94703b11d664ab875890d325543ac483d92a21d6241dc9530eb118de48886368a37237c28d44ef91ba13ba208c8af082120e64558410906f22b420848339162104216dc86f05b5203e43682da855b21ac156480d90d20ab20ecc83b03b1202e41c81d8900f20f40ec4197906e065a0b5c83302d502c640580b0900b203405847fd901e02c203ec80700f91fe6402807c80bb1ff402e47f78fee01723ecc7f900b9001e3ec80068fab1f5400347d38fa6001a3e7c7cf000d1fd631287f496c700cc5b14b5d806a2d723e3c0230f8d2f463128bd09bb71efc6ed4fcb8e1a32f27b4c3591ed10fae34483ea9eb30d647ac4b7d807e2df2080c0330201034e01080d281ab008406a41fb804607ea0fbc02303ed07e601181f8845b00d41164461806e1182232c03708c9118e01b8462886b009421a4b83804a2e0a219c0250865011e00f8046808b007c0224049803e0122068c02101a13f163498e3a842b0ac410a4f6781423f1267dc02d19f533e60168cf88a93028c2a4447d807e11f223bc03f08ed11ee01f847a88f300fc23c4447805a111a028c03900a1152e051854a8a8f028c2a340e580520392074c02901d1039e01480e681d700a4075430381420c0a183c0a1060d0c2605083088387027c0e1404d807201320e2c09f0389013e01c804e970b0a645c24b71807e2dc2081c03b0205041601d8104821300ec08441078076041a11dc03d047508de01e8236821700ec0854443805a110a182c0a10609085e01582168383027c0e04239807a08e211ec03d047911260168448888b00b4222444b805a112a109c02b04250846015821092fb00a47b3482389e6208a1ddc02d077523b634a877490fb03dc3b0895b12fa21f44768d6f869e08646b786829f9307fc10482928f8f18943178631000e07e43e38969107d3f1e3ab831503ee19127e2c2af06093f0e37a86569f8305fc2f48fbf80de0efa7dece6b0f453eee26786c49f7312043a54fb78d0208646bd4fb5899e1cb43624fb3899e14c27d8cc6f0c4124c64a389309f5f1b4c7d1cfa30ec13eb61ef87a29f57012c0964bd384322f4a43ac96110e93ea61058656925b25c44964fa7887a19727d2c6f50d8a13cc32a4fa392de25727d0c1a506f93e7e58887949f3b0a1c1bd47ff8ffe01f27cdc2b505253e662e783a50f053e5e16c82d706913e561f08f938bea1e927c8c0c9074a0c9a7c7c167064d3e366d087548ff7017447f87fa9f171d347c4cc4512853e1e36987809f0b107c2424f838a8639b45ea4f8185e609ba4a2c945128e24227bfc30b01ee0d3470c85889efb30644774f7b98863a6a7bcc21901da0d327bbc5cd0efd3dd63f58d2f9a5e001a45bc959116d3dce16582c906913dc6385874c9edf0e141bd48b592d622d27b6c6990ee13dae3688ab89ed31a643bbc5a90eed3d9e05a816f01d508560ee82149ecb012c0914f6383be0dea7b0c29306f53d7e385844d0cf53d76735874c9eb718643aa4f59809616a40954f5781ee292a7aacba51bd5)) (q (ReplayFast.packedGroup 6 0x43e445090f4a21743a488290f913023f3a884c42f0c95441e2ce9030a20b43bc0f98fcf0bde17d488291030de615543878ac6a20b1e541c2879f220a317444f905aa20b1e541c281ef03ca0c3486f8327018e0c04387871d07f6227c437836d06d62e5e09b8b9704f9440e2aa8ac2a2031c3c56e50ff8c4e2b1a87ec0cd1ded43ee349876ea1f321d46a250f7961e43bc87450f5870e416a877c981130e1f9487750f38b5240c2878c74d0e960bdc7fd50ef90ea22041e4838707f623c41209002a1db18cc41e50eb9d92239a874c4bf0bde439e2aa8a64a1cb033471b90e398c20c9a277c2850d8d12fe1e487a5130e1f944bf886f130221d41c383c913ae266450788f1201613bc25f500b870e3d9e0db83fc89df0e3c186829b1ecd12fe4c0887521be25fc437830d07920e1c805836d06d623c419380a9039604dc417883110861f3c3ec81f90852171c25f86e50a8213ba870c5cb037a187286fc30d072243760678326a017261c3f2897f10de260443a830d07920e1c1b6836b064e0fec0548137058e402a86dc013001e00f286cc54f1579435e193815906d9138635984e10d75435633e908d8cb219540ed908ca1a71bdc32d50d180861232867c6e50a821d2a866c81301a5432e62a90c983e6192a82bd0572021431e85d8ae8a18b1c5457450c181ee296282bd057217b153c55f50578a9e415c85cc5ef216315545584ba785a62e9a82bc30d07920e1c82b87a4a023404453e50878c622c2283ac86d130d40468088ad8a0e716843b7868720522baa808c30d210e41cc53390b120ea17d42f98ab3136227bc5138ad720222b3c3b0895d12b62f9c62e8bd721722c1c401888b211642cc2b285670816031c3e781cf1a8942ce2e585c71665422e186908aa0eb2acc3b0895b17ae1e848088acf15ae1c2c83a8de715a540463ad9010a1632b5c18690b11f9e17d42f98ab3136227bc5138ad521662b3c85c8b070ffe22d485f8a4f019a43045f78d3303de239c47588cd10f60c9c1c88d3d217a167455180430856430e29e848ca183033418686150b96171c69e838f03de0cb4438887917ea2fe4629856919ea102c21a50bf8b4242f63b7868715a242ee38a8b0ea1730f6c3d1870b0e4641d456950b7919a2092859ca2713de26c42f985f5061a2c3c1ec898d070e21c4590888917ea0d2c7cb836d0c5218ac58380ad1a5d303e607898c97df03345f78d32a1632b544c18ec9130241b455990b1159e42cc343869315a22a8c38a90b58a863482859cf071e4a1dbc2d0859d149e2a8c0668cf50c2a34ca858c98110ea2632857c41f0d0e1962856c5c7212142ae53b830113120e143ca90a98d9e361a853c5430e1e1d2a852c5990edd428e51789f716694286681895aa13f1c7c587509d84420874584509b870e0c9a84cc5330c35425e3ff88b2a12b078c6a250938eba2b52848c53d0c35423e32c8655211b0afc108508b871e42260f78324a10f15348395085860220d267ec6f319fa36143c950838a86260c840cec91a4141fe2a18aa899fb1bfc3ca82bd0566196c36386cb087614a467e507d91a634f283dc54320b140ae4c089851e4a330c815883ca0f3332c4ad50779216186a83ac6f30d8a1e4c3ca8b6920d141ce56c8a7d200e41b45335071883e41be0f18658a0db0c3466483d9070e26044c3887511021f946c688f0a0d71bcc3c987950caa13fc834c17f0bc5419e00c81db16fd41963f28986a0c73ad455650619c5a400a82fc62d20bb115c770505b86020fea82cc6870d262a9a82bc98112fe261c43a886f0fca0c9c1b68e3707fa055c0548185026e034c40a882ea0ab0f641a5505388ae2a8a828c62d0e3e222c827c97f0f4141362968476a0971bcc32a50498d0e19ea823caaf208b0c046c350438dae34f2820c6d7166540fe3b0895b17ae3f3a81ec2f70ea540ee5ce898ca0731f4c40b503786264062156c1f107120bec13a82ac9eb717143cb8793070a1b3c1808f5b07fd40d640a87f6a067150c24550318d1a1dba817c09b012e1882816c6250c4e2a543958a9692f728a44bd502b9216160c80d861aa02326c44f78a2714ce2b540f9876120222572814c387204f0c044ac5025886a001c45d501b881e142c2b38565018e1204271901aa04718943138ab70e562ae2810c6250c4e2b443958ad2a03f0c34445501d8f9e20ba156c6dd0559406e21a88b3117a2cb43188462903b20744015019911625fa80bc6cf0f25404e31586290c4a00dc2b28567085e031c8095015806e1444809c463000e23123f0c6cf0fc140461868be718ba222c19488f10c5218ac06780c7071e2cb469e900f8b8e40362188564a01720b45835009960e204c068498d870e2632803cad9200b17bc560500386260d22364c2810d914006290852b09713ffe1e1838d07f53ff61478ec29ff7150429d8b349ff32a5c1e1836c9fef161407b8a549feb03dc2c44ff38086094a7f8c4410cb53fbe17482ed03c13fb611a86849fd7294c6a38a489fd33f3c5234fe78a4215227f2c1bf0c3d3f8e7568a429fc314ac23e48278c5a209a7eccfd91fbf2bc436c8ae29fbb2bc45758fdb8e1a1ac27eccaf11fa22b8a7ebc9150db2190a7eac38d1b1d3f4e48688d91fa3189c3214fcf87b21e927e6c5430086122a7e3ca9506263d9e1ec836a9cef2b8c5398e7715d5) (q (ReplayFast.packedGroup 6 0x354a839c30d20e50916122866ea2ef01142454bc184e21b1a0abcbc102ae29f28b2c3950f020a7c1b55163831a3a5281ec71d207944ee3778952a0ab0c4c82a4e59879245220abcbc102ae396454450bf8a9a29ea72cd0bf1cb12c961118b24a17f29f41ec90bf227625b28a4c38d1c6d435e50a800f0026004447a50bf8b9230927adc95d183230925e0cf5b17822b62836c5c915652f067ad8a671eb6055c1ec90d7136227bc51391630ebe2b54836887110f62f5c4bc8bc10f4941b651389ef1362435c186839306c623c484589cf03ca2b3c8368a4f22ca1e944c0897f183221bc4f68e8306da0dac27687fb229220f4433807922ad41b6836896d17ae31f485f8ac0a0db289c4f789b121ae2f04836517592e6313484950b98e2a2ada7adcf5b217242f28b9c7d910620d2c0c6c18d015a04da8b8cd131d0514de29b8453091545be0ca85ed160d45b64b38760a2d7059c5cecb9d064d42e67ad815707b242e42a78a62a2d3004446a5167802224ea85cc54f2171435e186839321ad42e618683932172435e7cc897312da21d444490d6a173287c4d4830d072642e43d2898112fe21d44408c1910de0d2c741836d031a17348a451658be617d41868393178225cc4b6887511122f5c193836d06d61e8c0608ba6978317cc2fa830d07263a0c3c085cd17822ccc583871d0f4626044bf887510de45241b64bc1861a2f028b1c30d072625744ad8c1918ba21bc5eb8e831f320db43d285cd0bea45228b0c97722bf242c30e50918b9a42428aec0a70b09456e38f8ae6a2b314dc31051578d5609f265bc021003e32dc08b465d887e19728aac54f143d454e2468a1aa2a321e46298116a29f23c4845914d83ca2ca28a5c0ad0b094526186908b064e1f640548831026d450643b913d90b2092a7adc1571eb629cc2e48e8312e6313443a8f25147e281c4e4830d07261d8447890df21160c9c4e78af503c607940638ae30aca20f420f840b0cb22cb43498d3d227310ac5574f5b82ae0f647ad4bc1a1160a7c5e08870a2471abc13e4f5b8b923a0c4b68bd70f4a17cc2fa87a307260c34444836b05a60db44bb890b12e63c9440490ab1eb6283c4eb87f91062448a7adcf2521561e942fa87a305a631f443a88f121be422c0f285551eb5448e09b9105819e159a855c0c70acd40465af883a986317dc6184cc58a2e160a64dc5f7198a326a7adc9eb144630f42f99104987b1ffc8918b0682af40440ab8c3d151139662a78a78987b2a1c52e913d150a0f648a08a7f22721e944c08983130a261c4408ec912161f9472c8a7b215629140df8c3d0c39396689c87a51302260c76489870fca26144858cc310ae284c4ed899d0b06113472c914903e20c0438e83fb08020e2c0db8f5b1ff6186a8a4c70b06021c541258ce9150139661808e591aa9451e3138a82a15716843b783130692088c540868d2155451638a8a80a2871c3c5415141942a267c89f838522721e944c387e520b544e62f79138a27f1e5c3ca86ff167d44f61e4875d12b644ee5eb8c7d2273155453d51378ffe2c1c8598d1f0aca10c42148d3d018a34ba89ac0a7069544ce3ff8b072166347c06580c3224734f42128d2ea1d31304830c891160d415e31586291a5d33d62f78584871f064c1a54157a022415c0ab8a7115ee43a41c78a588c6f42cc699438f819a0c3431b8af3071e0c9c4388bd707b2448a651c87918a62fe443b88cd019a010c2178b4d194633d21c7c0cd071e0f648308acb0bde44b67aa8c7ca0c307cc570906103c615843b7859d225a1e8c898c9811e4a15a4897c41f0cb144b638590c5225741242398b7ea0c31a1c5748715044641843d1438f819a0c34194887917f221c45eb8b21071e0e444e28a3b14060f643d287a30bea17cc1a583491f2e03bc10d91298ffe2c1c40187cf1a7a42cc2124637819a28ec501830d0ec2257462e832907b218da893c1df052144963e7818d105e04da874ca7121d22bcc1e48387224a26345709127159643bc63e51278b421dbc343902715d144964388bd7224731f42aa8acaa23703f459650e99476280c3b0895d18ba0f2431b8d4482af415c80890e9061a0f0c0ab8a5b20e70e1c8724157878629cc88d8af5147e281c4e48561070e41cc566815711e2078c891898d15c5448e88c90fb2243156c5bf51198d0e409c57550fb8b5243ea0abc387061a21c443c8c5d164222245fc889f06960d241b6900b07fa0fec07e821b02ae0bec88c8136a0e70e1c8398ae3131a317444f911f8602262288ecbeb0acd37265fa8dc8a23728fc50389c9061a1d844ae896717ce317443787e521be422c1c38d45064e079406391190786402c09b836ca23320bc41887cf0fb2171c2125115812a02641295111859a0b5c12547238ec225745f391108c6f1d844ad8bd70f4a17cc2fa87a312ba317486f886f17ce0794011830d222a21bc5f381ef03ca07cc011830d0b8e42cc3fd8b0711161c8c39382d30c6e102c1b583230ad1445688791150aca445e205888aa22b1f4c3e78831100604dc1698370a2271ffc5838d3d216610c42b651118ffe200c5838d3d216610943e7910f818e347a212c4250ac94436626888c9b1b256c4b38b210fca363240ec34b1f2e2074080510b883e196a882cc1d0c3543e60638568a1ef241471850e9a1d243dc882910b0f3e) (ReplayFast.packedGroup 6 0x2c2c0fb453f8e2a1894371853f0f4226044c18cad1d923ee4321453f88ae14fc51192618aaa289a29fc7150dc649843a6853f1922244c5a88bd712ea1e8c1f88780a4c300dc38a86250dc6250c4a0893f195a30645eb8b8b0c8632443bf87810f460a9c216816924ba497e59992548a7f00dc38a86250dc61d2c3a6853f0902190c4898b5117ae25d43d1877f0f02497492a816905462cca92ec7150dc60b541658c7f24b7247c3a652598c0a1cd43de52578342040a92ac51524a70654583525186960b541a6524f889e161a926c0c106220c9a925c6972493012c25b4b318c5a2cc2923c029005a15f28a9c09b012a454a922c0cd1739490e5b28326a483072c14d827ca47f1c6c2298eb296332c642c24c03980625b291ec0c70f9d1aa644689810d514546010801f04922efc8a88994a47720a447b52398dc61d5291bc54f157548d6371874a8d530dac35487a2a46720ac0c6523190da25e2917cbf910d148b6313883c983f307c568522b85820eda914c6c50832149423b52279986349a75bc1f31d6d2fb65f68568a44b1e846f3871515c9488e1b5910d0ebd48865a3921f9932379a1b2c3650f454876764874aa36f026c8db43db87b6486e38e87a298431bf46105219885e2d1a90bd11503e628aa90ac44d0a7e484e2158484a42300dc0198586a41f1c3c3d1520d8ffe1fa4023520b8c5a222a597cb2f1a7947de21886e5219146764c68ace82af055c544919d23ee0f243d2897f183230942e4920994f2153c53e5207a3fe480c69e92058b9a1ba43bf52038b9e48061cb878285fb0bf43aa51ff872a47f637587809e6b330c7928f350b0947ee63f86e31b6a2e2a8fcce5f0efd47a61ca8780a33b055c5448a8723d246748fbc5ef23cd47d638a87a3130238a474b51f38b8a377a8cec3c90f4a261c3f289831d9229741808a1313b626741fd840107160e240db919d0a86361c3a986cf0e161c7438787150e362a0c5408b070d8e2ccc4b086e514fe47c63438656a33b0f243d289870fca29741808401036e0fec1c4838b23d6260c764898110ae284c4ed899d14ee46743a985411ff62ccc8f7c7eb008e087c128519d9426276c4ce871d0e36467458391b114fe2ccc8f6c6e50ea947ae0df8400a3d3055c5428a890ec2256c5eb83d918fa479e53d855514f947961119002a3c31b9c3a6421d8c620874335519d8e161c3c38a8a8315021bcc3449139a33a1b1a88cc3c91c6d273e3448c8e82af12fc0ab8a7322322b8c89c89cea233446489cc87b12f23a0c2e48f3ea233446457a8d8d157e17247418973072629cc5ca81e31e4a0c3419380c721be28fc50389c90aca20f420f840b0cb2453c3499138a3bb458474151cf8d2610fc32c5119a2e23cfe55f8d8d8a9e2b620abc4bf14e6055c57b8d8d070e0c048ee8a7306020e1c8f08a73070e23c40f18f3f147e281c4e4918f157e4794450889d239e2bc437991190cad473e792830d064e031c86f88f103c6422c87691cf17ea453c2b2862d083e10ac82c8658a3cb447c5394f3f94e60c041c38f3f23bb2b8c8edd1e11319473637286e7215f1fb43fb4f3f94e60c041c391e114e60e1c47881e3061a0c9c05f91db157e346c52d8301215e2bc437986570ece1da4349898900a22abc452812d0a86242c79f50af94e6437c1c3830d064e23c40f281e3018e422c18091e523ba28fc50389c9239a2fd4483862d1e4a2bac8578564a3cb29cc1c3830d064e031c86f908b147e281c4e491cf23b9476e5398301070e476c8f0cc5d113e26228edc38711e2078c8ed91e0a3c71f9448751e18a9a2b3432b865b0d261a1c20f8aaf15d6150c8efc4570b06460e8c18484a3b70e1c5398561060229044e586cf0dfa1bcc37f854d15e201c4566815523b6477644e8988a3b70e1c1868327197e457447881e5060228fc50389c917ea160c319862d089a453c3e98aeb0a82205c82480d30e1620d476c8750a3b3186c8ebc18b0c4547562a084eb0e95474e0f1910aa39f473c31a8bf4a39b473c30d8541239947463198bf4a39f171c8e6c7f717ea472e31987ce9b1b12fc5398af5061a0e1c3af895d18ba35141e18d8ca393113c2c14101814e04028e3c62515d5455e0eb9156a38b21d419351c38b5225aa8e0cc1910fd46fe2a18a60a37b195c32d8693088532366468e82a377323419351b985fa1bac3a651b781321d4a8dace832367397c30d51b181363fea8c1ccbf118d439e3438774897f43bc8c18a63097e17bc8738a66a35f04a409581750381460e8779182a35b11342c151a78d1a31d2877d0ef234d46ae45f8460932716a44c951a98432400a8d3c30d1f9e17d41e4838706021e8c1fd871d0e1e228444f887510de422c19388f106da0dac054815903ca2e5a8d2c5430ea5468e28f8546a2e317248b851a18cb6467e4b086caa33b258432b519b8b9644120c3c1870695466642f827ca32f2bb43138adea32b0f248c9c3871c6d46462a18e3102c618828c7c54f0a9a401a8c6c53f0daa1d2a8c5c27106d546260218488a30f1884272861ca30b21bc44f51838a9e299a819c037006240cc4f14b2384461d7c591900287230c341c851818d1231d28bfc62b0c5213b45944ba7861a0c9c1b6836b018e06445d34f8f8de61e621c8c3911f1d45f68598b06a2f713b459951798de6196a6a9c30d0722))))) (q (q (q (ReplayFast.packedGroup 6 0x265c006800b001225744b1895b17ce306462e88cd1642359c801939d0b52269c9cf894727431724741539f870e23c40e4830b064e031c86e935d135e0c74033806506c60edc9b189971322262c006800b003a002495e87bf06b21e5c46a85c52116087c121853718794e761c3895d18ba23c49ae89af0786256c5909003039208646b3830b21ba259c3f28cbf0ac226444c58027001a002c00e8009005624ec2d583fb05e60a847b982410e46266c2f682690b061a4422f88dca737019c032800d001600241be83bf0f7e4bfa9b9c00d001600241fe8d4d070a4dca9ccc5c91a394e5e1cc90b2a72b0df49c9c7bf077d4e468578044a71f210c0fc53178e6a4c5a9c6c89f2717306468e5389978608b29c3c2ef07d94e161748090a7070a341f18382a7030e7400680690056228444f887518320c9458581f30d9e46f44db537f873a0f3c1858981130e21d444087e5064a0d24120937aa6fb26ec5dc92db136d4dee1ce83faa29b26444c5801d03de453286ec39b21b9493e4c5801d068e072492753798bee114c2c1530b879e0c2c9855377835e04926a6c3c31a994dd62bf830b001a002c00480ed021606841a581a707864dce1be88c2a2ff26444c5801d0aca192c8bf8646a6e300a40138009025204b40cd810aa6df1a3c3ba524fa49e34ba9b6c4290f9d4dae1df837ca6c70024005800d258a26ac9b19312a6d30e7406685c926b14d9e2f69158a6274c4c00d536585d20e0a9b1c0f7037e0c2c4c8801d019a0454410881f17ce31745908cbf1a660c9c1a592510b0a161c2e385cb26c30e648fd4beb819a2fac699535f8ee61dbc34a835aa02f405c321535d801a002c0049312a6b70e7418580cd26b30c9c43a935792e634729aac6e30f11328e0668ca29d1701940348e8b248d4d4e3878b78a6a308dc34243e187c20d2c0c987a4a69f0e8c8fe534d87c203cc1a54dfb8ec237ec2c35345801a002c004934511614b16006800b00124b1244bc7d9112d4d2e2278b08a69318943f953478ba21dfa9a2c00d001600242e4854f129d4d0e20484c0a6834a94318888aa67f1a0c4dd533d9a4e237299dc0ff0b094ce63178b62a66f381c19e533597ea256a613c223184e1d7a606c70d0c5a3032999c3c1266317ac3de500b878e402a7c9c3dd1f254cbe38d85f70f510586200816107f54cb617c8f970ea54cae27184e50ac94ca699383fd02c6057c2b3532782d24c960b28566a6470864033802700560b1410f822b060a266c4dd869104d14c864b2890b12c63b243a983f50c454c7e006800b0012189c312890d0e5626ea98ec71b0be61e8298dc2f91f2e1d3291fc5f7247d4c661c68780a62f1cdc04853158a86188a989c55511614c464158138a59b00b401592cca61f0b5c1548b34a61b0f7c985cf970f454c2614686c6a60f0f3c1a45305983218ec3bf530397ea18fc2b453018ac60ca231dcbe7111618ec2b252ff8ec224ea960c1f3114d4afe95f92c103812e9e3d28c3f174d4bf607681af02454bee416818ca5f306fc97bcc4707f94bd680c8b0ea5e72edc45252f18c5218ac5964ca383e6328c19452ef84d609bc16f8304a5d707cc97552ed8602088c92d866aa5d710bc5f68328a5d31684973c3590ee54b96180824aa5c7088c12552e18c562ca296fcec91b0d4b764f083269bdf03346f78deaa5b707cc180926d11420fea96cc12d0252066c0e052d7896e468c25d4e0f837e383c69952d583e623a2969c68d08ed47e68fc8e30a5a342ac0fa81ed019e4b3e218842916514b3636786e30cb626da965cbf512d926fe82f89bea593068c1f352c7929e4b162a788b0a587478c1fe52c1833a1ee295ec7bf0ee600a40138009257a16844fe8123257f067c0e052bd963e1ee417783e7034e067409152bb8dde4ae61cf87889ba307d46e852b78dee1bd403852b5844618bc1a680fd0f9d4ace1ab92b181c20ce2957c38506794ab62c38edf0cd94aae655848aa553088c07b8457008635ac47988f710b220a4443825102320fd41a752a78836147c23e52a588ba117c58452a387660ed40384b8f8f2a1e4c1d983b5171d335e3ca87930cae05fc66b52a1910e1d6294ac38306f60af494a529f92e61e0294ec5eb0b054a6e0668beb0ad14a66209847ca52f17b47fa529582e20efa946c44d08ae4a32949c17307014a461a58b49969221fa947c3c315394a3625b8aaea5170df41598382a5130c2c1ce8872a50f29cc942c38d204d4a0e7c4874aa5030b3c0e8827aa4ff0df41c082e71f3549f61068656a4f70e740f9926c9e130f3c1858f09161549e6313870f0c8649de6aa927598aa2502939c62717ee3ada938c3a10372100a937c34b24a20f343ff526d995a21d4935c64524d31d5c19247a78f4e39ac6aa526789ba10ca932cbf70c85498e10686f70dea0cdc19d817b00e1497e315830f10792c9e0f68b26a4bb0e8c37787809f7318ac187888a8a7f1b8c31287151f721e8c29f8669124238a460c89430f020fc43a6453f8e2a3ee43d186250a7e250c7148c7f068220f28fdc03724bd14fe38a8fb90f42145429f80370f4649740ca86250dc646dc3a587db118a47ec3218b5112ea184c3bf51fb8a2a101c2f784609f731c5431286e3130225fc4c18cad1c5230647648b8b0c86324463f91fb0efe1e048db82a7039213a40b487fb108a) (ReplayFast.packedGroup 6 0x17bc1e79363132e0c2c18e8027001a002c004802b0b5224ec1ae876104d2256c3488bd7164232fc46e87a90692199c2c14091a6ba4d8c4cb800d08fe11dc048899b06b2075696285aa812301a44e583cf26ba26bc18e800d0016002411f835d0eda1a0c46e845723e901a69ae89af26c6265c18e8029004e0034005800903aa230c92792bd00d2220c4428ec910d6389c4df83e307ca02440858125024616a41ac876b0eda269c46a82371d161ed42f5852b1a4e4cfa745c70b2169389e9279363132e169c74549bf937e0c74004800d00160754461924f257a4d8c4cb8029004e4afc0928e2702454afe4df8069110e259c004800d00160754461935d063a27f40d0939b0f71389e03380650ed61edc3dc92c7034a4daa4dfc069110a21ac18e8009001a002c0ea88c3249e4af49ae89af26c6265c01480270216049409185a90ed6269c3db87b9262e17ac99e4069863a0024006800b03aa230c92792bd26ba26bc9b18997061600a40138d67257e049409185a70b521dac3b683591356269c46a931500d2251c1ce89bf0f6e1ee41be837b0a5e06949c249bf861626444c5802d003a00ac713406980ca01a44df879707820f8c1f285e30692024430082230f6a1cd44dd5315863a0024006800b03aa230c92792bd00524d8c4cb8027257e048c09285a906b223544d385a713561db43b5935d135e359c18589911316019c032802d003a00ac1c283bf137e389e1e083e307ca0d2c1a4809101fa087c2838b070cb226dc82b8e26937f003400580090f6e1ee4385852f0bd64b1c98b809111ba1ccc4df52c780ce019400580690116180c0d285e307061e4c35f8292a57f493c004935d135e0c740338065021627f40d3937527261ee295ec06700ca07040ce8199272a4afa927c009001a002c9638009001a002c0ea893b26ba26bc3b0895b1642259c3f293231e264d0465f895d18ba2f9c18589911316007486e931f069a16142c392bd22de4c549b880c70aca493c215936106494c7e9ae89af0012003400581d5118624ec3b0895b1642259c3f293231e260f049a08d6712ca242c65f895d18ba4d8c4cb830b1322262c0328029004e007407680fd068e04949be81af038206646b6861d06fa2c1c1c2931f21653c4e9b18997061601940148027069603b47898124a6834d8c4cb830b0052009c1e58f7324a210040769376a6474d744d7800d0016002449d876112ca242c4ad8cbf16424d8c4cb830b063a4b144d59323047e0d749a093810796087c1a4538186164d744d7876112ba317484490dd12b62c846b3896512162f9c004800d00160754461899113160074583872321662ccc000821b26560d241a6937d0c354d0601480270bda35b497e8584a1130e648445323a6ba4b142d5800d0016002449d876112b62c84185934107964c8c1a4534193360c2c9ae89af001a002c004893b0ec2257462e92c5135643742d5895b1642359c4b387e503aa230c033802700564d041a5834901fa08646b99381039208a419289bb070a1a4413482dd060a4e7e1f1837aa7031d844ad8cbf1322262c00e87230bda160c9528d4b88b2352c1164d73873235cc1925341a6ba4b142d5847f061626bc006800b001224ec3b0895d1356256c5908d67197e07544618991131600741e092bd01fa0d1c9be8583089a4e049a088dca73b201c1cc827ea70300b4013800d001601a40048691096a22c49c086030c024c5c048939784661a0a9c0c7bd0e6a151a9bec3c10ec2259c3f2896316be257462e8be71322262c033800d001600242f5858122de22c49b8856526fa26ec3de93170e6e1cac0a4829307054df64c5801d0cda18c42058d2ea57b0c2c9ae89af0ec2257462e90dd12b62c846b389670fca32fc5f38991131600741a685850b0e45bc2f6882d100604e446092bd26e215942038b5d08c54dc64c8801d0c2a42cc1cc931f9ad20c9298ac991003a0c9c9cb8566a57b031c3fe514d87360c9c0b393149e2706bc0e0819d0fdf06649b94537873606f497b41d5a6ba26bc9b18997061626444c5800d001600241e1838703aa253c78985a70b4a24ec4d3876125ee25744b1895b12ce06f40db8c5d119a2c843f288f1064e400c1a583fb014e09047b980d31022205c3ff87ef008a14da789c009001a002c0ea894f1d16453449d4e8ba6ba4d8c4cb80650052009c0048e8b0f7e4afc092810b13fa069c3dc41d587864d749b18997061600a4013800d001600242b081d526e245344e1835911aa4af44a385c91e264e0407693771a994af6006800b00124d8c4cb935d03aa4dc48a689c306b2235418e806700ca0d8c1db838707861efc3ca86cf060225649be514d863a019c0328363076e0e1c1e1935d135e4d8c4cb8029004e1d8497b895b035e2c849ba812483ab0c74033806506c60edc1c39363132e0c2c006800b00124e743b089c30b52269c0ea887f17ce306462e90dd11e20c9c06393a1128e4af43df83590f2e23542e28565085610848a641d5a6c6265c9ae89af273a1d844e185a9134e0e1c1e1836306160194016800d0016002401590030696086407e81d5128e4af43b6835911aa088c4dd8659136e389c98f867c83ab0e1c4c8898b003a1724741897312da25e47928875107a22243f293290aca23c40ea836b0856108414d8b28a73b0f0c9ae89af26c6)) (q (ReplayFast.packedGroup 6 0x314c4ae8be718aa1c2c1da8155007a00fc01788ad11361a1446e8b8b0e2e078c19e80bf01ba038c46f894f037e35a438c811501e6444a97fc70b0e2a276446e52eb80121d7c4b18ec902aa00ec01c802f11364a0c3a68d550a860bfc46a88ff236203cc07f88df00360d4c06e859f0251384600488af16220ed437d8e110f7e4baa96fc339067a0d541094e11801200f44578b11076a1be437d86f30d9e0214043803912220fb418283cf25be0ce419b816f042630ac13688c30d1e1a6446e88ff0e2a150c70852df80120ed401f803901120d5c1aa88df11aa084c180833d01c605f422487970ed6151c25991eb11fe4b7c45152eb8f2e2cfc45852cd8e1e3352963c5f907a61ea2962c5ef0c354afe1ce8788a57b10c42148b26a49f2ea422e84c3106544462c385150b09088611091110cd5491e0f881e7165147d62b481f322fe10a4194832d0eae0c4499386450f9e0aac3fb517f83da0c3c194516d81ee04528afc0cd138532366468b949e271cbc9844e558e561eda5f9c3011aaa39541fd49c3885e2fcc4e14e8b873207d41964e2785f607c41254d6f9d92355267bc3c10f7133761c3830d10e530e66618cf4939730e419349c383e64bac3ab8b8c937f1c7c3d149bb884618a432349b785e60fea4d7c5c91a6526ae1c28e36934f0be48d8499f8e6218043de499b8312062c3d2499786021d7c62583fa9323247c3a947ef86020e7476d468387f60b563c081d39832227a016c5bd09a500a616a80288057074c0e4832480530b241fd40279c32161a00ec317111500360538b28801710bc2b44009801a002c004802d12761a0c00e899f0052009c015876112b6259c59087e50fde0e141fd83fd05e60c040d781bf1336265c1a9812304ca03b410c834e8d0700744cf802900564abc006800b001200b449d801d133e0f0c4618683128e4b347d140698c4601963a48402805b019400e899f00520034005800900560cec19e835506ae1dac1c288d511be0c0401683c107860f3c46189cb0d0606fc4a387b908064d142f5915f114900b6006800b001200744cf802900560cec1ab88df06aa235419e838500ca00b400d854d0b3a26ac4d381bf0086150c1fe88a1114a3c1c788890b023601a4246402d801a002c004801d133e00a4015833b06aa2354180835711be0cf41c280f7005a255c1a5402d801a002c004801d133e00a4015833b06aa2354180833d070a01943b6802d0626230c341894707f6227c60c87810dc633da4c5c881198635ba033c3c107f9019603280090016003400e899f0626230c341894700ce171492385c913551fbe00e899f005200ac19e4683805200ac181c3ad0679019e004800d001600744cf80290056019c00e899f005200ac99b4065803a267c014800d0016002401580650786230c19e8385075a251c9a28783003a267c004800d001600a40158067867a0e1419d897312f231343f2875f13860d541ab88d5210a237a032c01d133e00a4006800b001200ac0338881110e22844b3875f00ca270a033c00d0016002403388a1189a4bfc1a5801d133e00a4006800b001200ac19d835711be03dc98940698ac6188a033c34b01da00744cf8029004e0034005800900560cf41c283fd035e049446f80f700120034005931280cb0cec19e8355070a416c46a401d80d2272c1e7801d00ca019c4c387e51e25019e9ae89af00d233344e54065803a019c9ae89af00d2272c2f783cf26c6265c0328029004e2214440886b114216140768683024900769ae89af00d2272c2f783cf26c6265c1858991131600a4013801d06061fbc3b089c30b4e16a44d589a7136e21fc442888117ce3174435890b11422604994858526f242b46b987a901da03fc5998123160e06bc66e49b786164d8c4cb830300d2272c03383cf00ca00a4013834b01da048c0d781c1033226dc4c387e526e526de032830300524d8c4cb802706164d744d7806913960f3c1a580ed024607040cc81af01fa0d246b387ef0ec2270c2d489a700ce17bc4c8898b001a002c00e800919be1ea44618f9706fa4dcc1c288a110ea330c19293790b0607249a547ef80ce01a44e583cf26c6265c18580650052009c4ad896716421f941a580ed02461a0e0d787ef03810c0e9ae89af00d2272c006800b001226fc181935d135e01a44e585ef079e4d8c4cb830b005a003400580090056169c2d483590eda26ac4d388d50d060d2c1a480fd044626ec32c89b7085e07cc33e870b0f5226044c38cad1e4a21d43f29329211245fa341c885110221ac4c08d270b061ea44dd844d0e161a0a181d35d135e01a44e583cf061608641a4888101232604666406780d2272c1e79363132e0c2c0148027001a002c0048e270116069c0ce812300ce086411b834906b2221c8b6893a80cf389c0ce9363132e009c01481a70246022c9ae89af00d2272c033800d00160024048830306b226fe49d81d58ec23cac4ad40919c4e06749b18997004e00a40d381250246060c046935d135e01a44e583cf0bde0c2c4c8898b001a002c00e8009137e269c0ea85a706b226ac46a80910e161ea44c0898510ea2204661890b211243741a49379215a087c59a4e27a6ba01a49b1899700ca00a401380090382042c1f69387024a048c04782e105d602464df8091134d07569ae81d4937f4d744d780691396) (q (ReplayFast.packedGroup 6 0x110aa18c98112fe3c949f2cc1927ca1592675c41f19d550bea098a24a85b1564073833ca857083419b54298a1a14643a55427879e2d3aa12c2910d99508e024811a9ca7394c1fd54218602100aa0fcdc51ca95076040807f01061a3c9bb867b1b8a08642268f7f21ad506e2ad8476a833020403f808312f5505e0668a0ca82b0eb46d054138aaa25eaa08c0650c41503e0da861ca81b0a941fd524f8fee34f43e788d3249d502e36787450f320e141fd540986160c9aa03c21904d12d9e3ae8b670c8d50161e08e36a80718642014d51883e10fc6a84f5b9eb61d72a00c14b0701201e36c864484ff2734049898f0fee34f43e7885f061e09fc4034b058eba17245824d198dc634629ffc5c91bc31b4c79045b1946a16c46f053fd870a0cb274fc1bf1d3d4fee2e48e9aa7f31efc52053f7847a09a29f9c3010a861d4c4a193ef9c5236da7bccd470b92250460c8e9a9dff150c217874b24ea190a76ec5c9085e34626fcc975161537d6518835514223b7434f4d9b9ec608da4c4c70b0e561d343698a348b6737e450881d5148237d4180875b0afe4fc41ae85b30eca25744b1896717ce3b243f283fb13120f0450c83ad1dfe366a6fac75b0afe4fc46fc835d0afe3de22d9c75b0afe4fc46fc835d070a28443b2895d12c62f9c7648df50b663de651e8f7927de28827bcc57f013e027403f85c91a3e02fc7bc53ef813e027403f80e11ef304947b8c0bb021516ce0ea8a411b361e542d983010d9e3dc43da4df58afe4fc43ad835d0eca258c764895d17ce0e145088df51b361f12746c5c91ab9366e051809d00c61e6418086cf1b0e287425c84bb08d2366c74384489b37107c9f786531442366c19e4df58f963a343c58df50666195a6fcc1d51482020c040807f0afe4fc41a990d71ef20e7451e838714320e6c1cc83850ebe256c5908d6712c63b2418593f31bf24fe436793f6a7f31f2c3cc4df9870a4fdc36786570f3209546fc87af0cf94fde3af895b1642258c76489cd131e4c6c8d892830eaa1c2c1f893f599c219f29f9c30b139a263c3cb87950b661b3c3da931b0e1646c43a54f798ebe256c590895d18ba0c2c050809f013a301c19381e3017e09a47bc8124a7e3027c04e807f27c54fbe3448bbca7db0f7c38e87a8a7d70c5410d930685b70f7c38e82f7043e0b6a9f4cb07073e2cca9f3c41f0ca93b4604f809d0ad202fc0668ed0a7cb107c675877e971f2e3c51053e3825604b4059810aa7c3105c22453df846209a29eec6470eae0ca29edc4b9253212ea9ecc47d08321b129ebc68b0e1134260f98d0913194f561d6837aa7a71b4435853d1953a3c2c54b518587860c4c4c4918506d54f3e14786caa78f0cec19b817b278d4f3619b93cb87520eac03853c986760cdc32b865902f614049e3c2c100e14f163ed893c96731af415f8b391d85486e165921aa7871a3c5f253c18efe1e0c37483971a794efe1aa835700993e2e1808f8aa77b140c0bf8070a7770ebc3ca53b996220ed43cb53b7995a21d49348646a76b08cc33e4daf8dda36ba9d9cd130f064bde30a92f6a7631e8c61f899b059a2c1a9d7cc6b15354eb601280230c954eae00e83150f9d4ea631e926899d30f6458783490e1633a29d3c0db01c6053a653c0cf21c2329c2b353a5941a0044009800f11bd4d261859348a7470c2c1a4539b8a82171c96252a789764a9c25b40e9816e03a29cac70d15054e4e87a8a8ea70b2974540902714e94e0656291e5151d4df62528cfa805b086434a8a2d0d1e28c434c8a1d26fa018403186950e0a1c24347808101062c7c11e801903be00b4366537d8d9e1894385866b26f338a44a18d90a6ef028404e82690eda09929bac6390f2206fc3b289670fca4dce6ef83fca53b0bfc59a4bd1880e160a5c7c54f12f5213631c831d014202744268b8f146218943ae8bd112ba258c10c8c5516be09a433481e3042a1c2c5c586cf0d8e2ffa5c7c76512ba256c62a8b21197e2ffc3958c750cfa289410c830b06920f0494e87bc909b11344268a310eca257462a8bff0e5619ea426c09d0146113425a841f0c721e4405080630c4a1d744ae896312ce31545af87e50c86191c36781e30b6209a410c866b0e161d1457f84490f3216941c2884c801300245c752a380124a8a610c00918414ade00492b69f3f00247cf52638012498a66bc00919ad44fe004913ea1b7002486d4cfd801233f27fec0091ff9021e0048086940b002450240858012021201dc009007502260048088807b002401e403f801200fa4ecc00913b136160048d849d8700247614d35801234d259fc009167d2d0e0048b4280e300240384b3b80122cea588c00916212cf60048b3ca6e31d844ad830b0d2228c49b5c62517e94d8e049898f26c303340df8e8b023618dc9aec7eb00914d2e3488a30a68b0e747d152d1a5a2159a9a0cb171f954cfe2808444a67b2f3c5a3505f8e1a417a99bc5a502494c8e27984d2a63f0ae4182531782e2053298ac2b105214bfe00492fea6271c44401530982e6053a603c30b180d494e2869252a5d72f146b04e119c2224ec3b2800912b62c844b18ec912ba315437988d91c2224ec4578b1102aa1b3c01788ad11364c24941874d1aaa433c29d82f905fe34f43fd92eb108a254493753098012384449d86f311b222bc58886cf00121d7c4b387e512ca) (ReplayFast.packedGroup 6 0x1cac3de83c126e545362a181bf0eca259448586210bd6188c4b387e512b62c844b18ec91376290475d877b03762734049874b0eaa50a438582f905fe1ef41e083fd02d2400c1a793a3074e03cca174ebb8eb6150c4dd8a41147a1b8c3e281bf0eca258c4b28ec912161d2c72ecde90c41371e1cf87809b6b2734049898f01e603bc58441bb8432523c342844d0cfa36d450e865f0c72024c4c785431cba241c4a18dc714721a8c3b0823f12ba258c62a8c5d119a12142168ebb146a1b446f192830eaa526415082d7045a212c4208b3312a207dc0dd914c9d7736d450e85430432523c342844d1b8e28e43b08963119a12142178a2101063aec36786c50832153423b54998c560724322547b939a024c9e24ebb937636d450e85431cba241c4a18dc714720864a478685089a1d844b188cd25060b5c4508485085a3aea9e2d3c50e513aee3aa8a410d4a197c049898f037e0bfc31086230bd650a43de8729078224e4a3d83fc9b8f39744a18db5143a0864a478685089a19f43478a111d76371c4dd8a410d9e1b8c6ed8a3c9b8f086433e868f1b8e284275dc5430086122c4648c55146a189c3688ebb0ea939766da8a1d0a860864a478685089a19f47888c4d09161d840218e5d1471523e4dd8a411b6a2874385872b146a150c368874b1286189c040807f010632b46a18b8e9c9726ec52080a3013a392a6dac2191b6a523c442888710d6259c3b08a390d1a525c3404db59376290410c80f7144a11bc71f86810d0a28e4348870b0e561d945088a3512c61b446f18ec91b69523e4dd8a410432028c04e948f0eae524c51c876512ba256c62a8cbf292e392e342872b146a2ffc725933ca92f113423785871449524e4dd8a410146027471f868d144a19f4340872b089a28d42c386d111de31542d886432923107c25d548f9376290410c865f24a20d2c74383c11442524451c948f0eca25744b1895b17ce3b2465f9493144a11bc34086850d221c2c3958a11146a0904a4ac6d10e99524e0e489cd0126263c2c291110be2200c8998bc303e208b2a48c9bb148238fc3468a250cfa1a04395844d146a161c313888b11dd523e4dd8a410eca256c65f8de3146a1cac3de86850bd611342378ff51449523629d871b2505522e4ae862518aa190aa44c57d0aa21112a43c30b169d521671587a8a90712e42098448a903010c0df83010a861884483890910ae3c44764825321a219046c3547f9efa1dfaa3ec2a50556100a273c4ed09ce188a8acc5f322b151ee0b48b32a8f32ccca3bc7eb008d51d6312866aa8df085c0f048e58db2189c6c78645070a2392740c1db042526ee4dd8a111d022e8c518946f1de628e2a38c6e71a792e8e1e7862504462e8c335546f9d0226ec50883cf060251bc451889d1d922f5c3a987a90a8617bc50e8e3f144951be4dd8a1106023a0431c946f0f220f3c1fd83850f321b3ca38542f912a2c1a740c715146251bc4dd8a11285e2604626875f1472261c3f289831d92330c31c8791079e27344c783010e3a502c8f5816108020fec7568d87141a06dc30b91b1143a0e6471f85a9142a3a04512542f80fe0204041942ea8df28f4371946ea85f3334a1754738e1e51c2a37c07f0102020c51e897b137628441e7946f060225fc4c1898718323b243f2877f1d5a186420054719f7a3552737c1f306160e747378b0aa8df333478b546d870a0e347a38a18a8d725eca1dc55d2875517e4b98b0aa7e3028404e826f03b609b265ac41908f126ee11f83cf139a024c4c793f114721d7c4ae895b12ca259c62a8bd71642242c3f28c3f137606fc65a83fd08020a8c17c87ff10062c1c41f8bc319aa1c543a2895106964c1c077822d20ae072445349bb94721d7c4ad8bd7079e26ec5108ccd28bd26ee51c89bb03aa28924ddc75f12b62f5c11f857f137628743d1870b0e2a28c43488c74996b0f3c2fa81b7196926ee3af895b17ae30fc4b188cd12ba2f9c62a8543085e123424280450fd21fac45e89bb17be11924ddc42f0126263c31489bb1a62159415490b2a7e324949f85469879e23dc66187e5120e260465a53f1944a17bc9f88a0d28cf37ac048ccc301214fc6a338a21144a08fc1e7810d06b24fc42d48a1d085e51a42f78bd7197e1ea469385830e1628c4226868f0cf551a62a185ef139a024c4708903127e227446393290c424e6c2468485036e011422987e9289a1ffc38e8752a8cf519c50e85430a9a2894a348a0d0b4e0d649f854698bde0f3c0df8c2d12061882a33c3cf01460274040807f0106168c620869921ae12e43ba830b089a0d64506945f0bde2d3c70c8ff4a8cb058c1fe5463817e0c9c0708a14a8c30e74a04545f8a9a2892a2ec2d7160d516e38594598106018c2a785530aa2134c5bd88aea8af17ac71054558742514e2e98782a8a317442158564a89f027c04e805f025a04ac05980ea9d03027c04e83571d0204aaa26c9cd0126263c94ec2f92539512e37582ff0e99512610c93a2a88f03b409254458caa196c12f86a0a8871b3c36254418d0e1dc2a1fc4571996231aa1cd43921ad44b61e4912ca87b0fb40ef8382a877156c4575439819a0e741858b49284d388e031870b0e1e28d471186c709a225848de4fad8e3a3eb2a1bc0f50bf21612662c519198930c665f8bd7186150d6103833c986b010c61a54338ab6)))) (q (q (ReplayFast.packedGroup 6 0x28c04e87dd0ed212d49548a1c8fbb0cec05b8e871a6918de20f81e3037628c4312810d014602746bf854d14423b7450e84bb0ed21a6450881f3142a156469a4467836a28f4040807f0106119c51c8e790b922e3a233c1bb146218940da8a3d0dc6190c61981e3021a020403f8083021e119c86b8e4d03ea07b450880e5043218dc3b887730d3235fc50e8a251b5e108c22b866d1242306462e89cd0126263c1ce924d1f322ca2233c9bb148206ec5188625036a28f43718643083e30cc0f18639014602740df846714220c0489d81e70fba088c9b98a1d196a12ec2598df5089a1c2c33687b712520f043f291ea996b107c0dd8a310c4a028c04e8d7f0eda289425a80f7089a4ab23eec1bb0c721dc43b9869f0b46288419b8431085217241c28d8b0ace322c9aa44679376290431280a1013a0d5413287710ee6086434c8d7f143a28942a184570cda249c9bc890b1cb906d64dd8a410c721e440da8a390f7e1e4c23386cf037628c4312810d13762904040807f0106435c7268b8b0c8628440f1802d0c6e039631c80a1013a017c031826926ee1a6450e842f144252242a980e48c6f107c0dd8a310c4a028c04e80810106086411e825900321dbc6bf8a2508fa16c607b84b5255a115c50e402d814202743b8802d04c9119e0df89bb148218e43c887bf0f261e5c1c286cf010201fc1d68a191b8a0c4c1e187b707fa1c2c45088a311023b245a78d550e962894508854306aa3d2c50e41b59d0e020403f80831442119c38585b121ae06d43678636836b06ec518875d12c62d7ca3a8ec90c4a34c43a5874d0a760b240da46378eba257462e8be70c721e446ef80cd1a9e190419645b1837628c43ae89631d92119c38590cf16be189433494751442259c3f28965121618e43c88093131e0c742d886cf0dce1e641c281bf282200a49ba840323f61d242e586228b6306ec518875d12c62d7c3128669089a51d45108ec90eb60434051809d171634c4321874b0e9a526450e841f085214ec150824103ee12cc41f85af117a15fc2304467944206ec518875d12ce1f943ad89bb148218e43c88625021a028c04e805f08ce16c450a86370fba2e2c32181e3083e12cc2d78bff196a50b41c2878d280a1eda65ac08100c2020c03187990d8e1b141d68291003250ba3eec6390f221b3c3cc83ad14320f0c9ba4637837628c43ae8963119a1d6c31c87910c4a028404e808100c2287434d8d431a622e342a1842f146a1b3c0f190d10d8e1e6450883ad224e09a22d8ca210eba25745f380cd0b62002c50e45b1837628c43ae895d18ba2884233896518a62f9c23f85b11c9a4d8a2d8c47f144206ec3ae896518a6257462e8be70eb618e4051809d0d9e1b4451a86c5077612d434e823f26c5119e51081bb14621d744b18b5f0c4a1134334870d146a16c423387dc836b06ec518875d12ba3174066917f12ca314c5f389cd0126263c7268b8b03ea18dc89987eb036a508a3eeca310c4a020c50e8cb5288634c2233c9bb1482020403f808300c6119c2aa85590b26134c45787bd16f60f9a2d8c08304ff106c23e41bb821a16c450e8e8704fe28540dd8a390fba1a443b0895d12b6315465f8ddb1d7611bc51280f7292d3aee75d8684a7bb1b8c3bf4ebb81020d8411b801503b634d2725c5590aae22ba6edc6750ce6392a3eec1bb14723a1c2d88a1d1376290408686390146027475d872b146a1d844ae8c5517fe52445a341bb8b62287474389bb148206ec3958a350c4e38fc51286390fba376c33c80f72925376e34680a3013a02040318ddb0d011f762d88a1d0d1a3a1c31c80a3013a018c3ee93e10969376e11b84b5003211220ddce870b622874346827f142a06ec4dd8a410c72028c04e80630cf611a422484bb0fba1a3433d867d1c7e28940868081046e03dc00a81db292e34d447b876b110e1edc694c3c1069d1f764dd8a411bb63a1c51085b1143a38fc512827f142a1a341aa877101ee1efca4b8a3d11de17243ee427f8b6228740dd89bb148234a4395827f147238fc3468a250cf603dc185834d1c32525a13fc9bb148234a439586a51d0e288406685b1143a06ec08686390eb63aec3488a1103e61d844ae896312ce31545f38c5d10b247dc9ee832d1c6a092c21482a30eae0c3418882f70ace172c13f4ebb81460274031867b18ea11a42d78449097534a67438a21019a16c450e80a3013a28d43138d2914723aec50886910ec21b444ae8c550c862ffca484d298c72028c04e80631c7e1a345128d29283b520c25d4ebb979e3ada3e5c30b069916c60dd86390f9626ec520806100c611fc2a18ebb147206fc9b98a110d1e376ca0e8a3d0e12523c51a8627293a28842a68a2501ee527c33d870b0e96250c6568f070b62045405f9488a93f020c2a88476a93b10bca4dc5c91a31523e04180630e561b1433d841908ee50be2aa84d2a83b3aec51c81bb26e6284434786390f9626ec520806100c61efc3cb876f0ee21e4c382872b1caa1ed433e867b0bd6163c12a941d1449376e4dd8a410d9e1b8c3688a3d146a1cac6ed5373837e150c049898f00860c04a40825110b6216442b8c53176e228c4a1811b21a2122c41a91eb0eaa1d4c0b2842d05560b648fd514da24e1b1a75dc9bb14823aec2a186390f9606fc3b2896512ce242c3f286210bd6453436786d1146a) (ReplayFast.packedGroup 6 0x8641118385017e28c4091812d0e561a14776859102151e4631e8a111472116c3ae895b1642257462e80e5141a027c04e808100fe020c3c890d7061607cc1a58ea106511e466bf8a390eba259c3f2863d14220c041fd83850802116c4b18ec912ba2f9c31c879101ca283419c8799017e03843678a211d5a18642b3463d9afe28e422d875d12b62c844ae8c55109a286431e821917fe0d249d18897142a078c1d6833697ff213450c845b1afe0f046ae8a15075a2ffc19b4d5d9afe0f341e5863d043228e422d875d12b62c844b18ec912ba317431c879101ca28344e6809f013a024c4c7830b069a03b409180bf1d160c9c1c2839b07e23fec7c6463d909a286422d8a390eba257462a863901420274040807f010609940f188970c7a0f045ff90d7042a3dbc6034bff88b635fc03f805f075a07fc6158339016a50ec0a748979afe18e43c8875706161914a0a8a148c7b0274050845b04ca078c136884d143235fc51c875d12b62c844ae8c5d17ce315431c879101ca283404f834b01da048c05f8329142a0eb4070863c909b35fc51c845b0eba256c590895d18ba2f9c62a86390f22039450680a1013e02741e1831306920d2c10c80ed04da099409181e3017e351450a80e1066a18f63cc8a210d9e002c5c5934b1439116e51c8d7f0eba259c3f2895b1642257462e86390f22039450680a1013e0274040807f0106116c50c831307860d241a5821901da2134508835321ae35141c38d4d03c607b41938029037a09a405f80a7024a225c31e8bff1439225e0728a0d0c72288406985a510221a6c424865f045921364b387e512c63b244e68093131e447c180821f070a0e241c58d5f0f323fec782445b86c628e44dd8d7f0eba259c3f2896310b23b2431c879101ca28344e6809300c2018c22d8a1506a60eb4508879906021b3c38287550e9a361c352850f0a82357c426947b0ffe088c3f4804704a121366bf830112ce1f944b188590ef6024c4c783cb043e0fec0b08e270b37225c1d3445b94721d744ae8c5d17ce256c31c831d06160d7411f859b144243744268bff143a35743488a3108b63aea631cc630965116e312830b14721d744ae8c5d21ba256c590896316be2f9c0728a0d139a027c04e8093131e1b943738dcf0fee34f405f80c7024a03b41a6926f04521c5c3e7845b0cd13576051809d00c650725ffc963119a25745f38c5501ca024c4c7842f0a8612346ae91cd008921361858a390eba257462e90dd063a0d7411f8963119a2f9c4ad80e50126263c6e78df50dca1b9c59987eb008a18f46de8a1c8c7b26ec5208d7f14724dc4426459b863a0d7411f830b14721d744ad8b2112c62334764895d18ba31540728a0d139a024c31e8385180e518c73f8bff0b3616945128a1d1ace150c9968d970c82121424684531e973afc0224e7f813e027403f8f030249365e4b18ec901ca28342d28a1d0a86516c3a5463d80c218f44dd8a411afe018c31c87910f321c146cb87af28b1365e2a78e7e9aff1f1431eca390c7a28f43b286e31397257460c8b8e8c7b28e46bf8a1d0106020403f8d9721ae0394506809f013a0c2c3af895d18ba272c31e8a21266e3c0e2a9854d021518f6041808100fe435c3af895d18ba0c2c31c879121ba3c0c3cd8385180e0c9c6fa863d11153c0e185875f12ba317486e8be712b61b3c75dcdcf1beb31544e68093131e031c6fa8e5d086210a495e8c07114e0e649704e5d97ce15926fac0c7139a024c4c785c70ac6192c32181f503da18a45944dcfa6060ca24e5c083010201fc86b86390f2202fc4e54d978c721e443cb8385075a28646cb8a1101ca28341a98a19014202743b2895b1642373c19a82651bb708646694dcf813e039450683531eca03b46ddc3c31b75365e3ae89671b171f9488f4d7f947218e43c885430f261b3c6bf8a111f123ab26bfc6390f2228e43cb806100c61e4c38286cf0a86017c6bf8a211b161d944b18ec90e961c2ca2c83b69b1735fc51089bb148218e43c887930d9e0394506809f013a0d4c070812d0246166c0768a251b2e078c3ae88a712ba256c3128c55197e16145188dcf0bd61ed26bfcbcf1376290431c87910f261b3c6bf8a1500c2018c3828797010201fc6988625283e28c26bfc42f0a861d944ae896318aa2f9c466848d1abb10bc07289cd131e34c4864800b0c5618a46a1c045018e3dd265ac1b703770f341fe40e5837628f437180e516a225d45c7ce8d0efd1f763719288837718e43c887dd01ca24743f28797070a06fc1fe81bb075a3c0a0ddc7dd13762904072891d0fca06fc31c87910f2e0e141fe83c10f7217ac20182cb10f6020403f808321ae396c072891d10f649344898cbf037628c44e68093131e07b418583cd064e0334510854d144a4a947fa47dd81ca2d444b189bb14821f743df8e388fbb03945a889751376290431c806100c628f438486e326322864040807f01063a3474d8789146a25eca1d828f28da1ebc3634637878645222d8c45f252d119e1e093310c3906d6050809d01021a649fb40e5837628c40da8a3d0dc630cc312864308ce1f1431b808304fe06ec51881b5147a1b8c61986250c86119c3e28637144a043c20f81e3021a028c04e808100fe020c3ee90d71c9a284407282190b621a6450e842f1ab91f760868b8f14220d543ee4b8f821a)) (q (ReplayFast.packedGroup 6 0x27402f88c70916010c5068245124e21ac2c380ed12f6153c07581230eda0492122c4570a86231c245893f1f9628d4363870b048a1d4a692c4570a8617bc38a8ccb1a81044e492802d145a044c3458d251cfd3c7e0168a2d040e154c2a888ae9e3710742694d259422150c23f806101063494108875f0032076c4b184771d921a143858d209cff044c0168a2d0d16284432d86cf171f3e248224113924a28940168a2d1462044c58a8b911f9628d432d8a29805a28b436786f31cfd044e4928a251462115c2a1802d145a1d6c23f86a1041a1d744b188cd09164d0451a864f03c6020c040807f21ae1d744b2890b12ba31743ad8c0706160e141948113073a28f2089c02d145a3e3c2e28a290bae188c5c7811314193bb63ab9306976b088c5da4c238086308c71a4df38e3245f2127c8811462284404f809d010201fc04190d70616088c127834d141a03b42d08df3024939fe1218a3c9c730e1460349898106020403f90d712ba2f9c4b18b5f0ac21d6c4a1802d145a090c51e857f1a661594506841f1c721bcc51a8e7f13121964100946a9cff00b45168a110602361c3a68a1d0e161c34518868921a938e65c78a110602361c3a68a1d0e1600b451686550cb61a244b08a310d8e3b9a701c96310b225745f38093131e0c047568d8704a64caca3c4b8f805a28b432a865b0d2e097c2d5944e931300b451686970d1628747e58a3084872e3c4b98c4d1c72090c7438a210b922e3c4b98f2512ee242c4bc87e5131234960168a2d1397081c040807f010651aa4c4ce7f142228844e68093131e26241c289cb06760d5c50681bf106a159c2b286230c3a0ff417a82fb0196138c599925293972d5c510498980be0cdc19e8357016e039a121c2431d0e288431ec5c91a49090e7438a210b923c7c4e58a390106020403f90d71d0e28842e48875048634cc2b38565141a02fc20f94190106020403f90d70aba18f40168a2d013e027403f810b073a0c2c09283250eda41ba121c083010201fc86b8e8714421724699888110ea215c4e58a390106020403f90d71d0e28842e4802d145a027c04e8a0d0b420c2ca27835914220e7495f8325064e25d40f180bf1d920494076834d1e12088c1208243148228c47018e3f131244aa76ed4510842453a75dc39325b93a861c6911e8c7b017c075809f013a01fca27863d02453a2613693f10479360634a8d809cff00b45168695014202746ac4df581c2373e1a9833a9b7b00b4516868b0142027410093de9ab308346ac4db587261e026cdc38d1f4536062d38d7f86b21dd2604c3cf27452fce15382a30495272e4e5875e942b076c11b49bb8432302222dc9431d59093e111830b0a86010c42b88811e220944127834d21a2122c17b81e5080e11546da42479b3619f2072cc19161500b6040807f010626ec52080e5141a116c50a802d0f7e28f46bf8e8921ae36044b982471b0225d47648973195a116c6bf89bb148200b43df8a3d17e618e403080630e1228540728a0d0142027404083590eea1a643478a1d1462150c5c58d470e96078c51a870b04ca51648a64d818106020403f80e5141a116c6bf8e8921ae26ec520802d0f7e28f450a8e8d257d35fe4dd8a4108b600b43df8a3d17e628540728a0d144235fc1ab87751b02284434c868f143a28c46cbc6251db936060728a0d08b635fc1ab89bb148200b43df8a3d1442172431c806100c61c2450a808100fe020c6c08b5118aa25d44a093551e6235541c28a350e1625ec19b86c703ba50ea6c0c45b1afe26ec520802d0f7e28f451085c9142a3c6c22d89bb148200b418087bf147a2fcc0728a0d06ae1dd404f809d025618e403080630e12285405180831b0e355450e870b0d1a28c4312870d0c8628d420f84b30b2a4f626bfc9bb1482116c01687bf147a28842e48bf3142a0394506808100fe020c86b8d7f289d091e93d8a10805b020c040807f048e435c0168a3d142a03945068bf31b0239fc18580bf073a4b726c0c02d147a116c5f98083010201fc12390d7142a03945068a21289e17246bfc359142235761ce92bf03e649b44b94bf388b6039450685a70b52288450e85918b923c8a123c02d147a285422d80e5141a3a246678cd1144216a42e48a1d1a1610bc5188e5d0aca1a3c464894111ce28445a88d870a864424123848c805b116c4dd8a41021e1e5c1c28a1501ca2834040807f010600b486b8bf31be616442a7854d0ee6182c1ac87b914220f0496d4bf38106020403f802d21ae116c4dd8a41021e1e5c1c28a151aba28440f9926d1142250c5f94d5d88b60394506809f013a01fc1ac8773024616847b8402d88b628540728a0d0126263c1ab8e8919a228842d48a1d085e150c016833b03c6442448d8c5517f22edc4a08565091a3ab46c385c70b96011417f90ae805b116c0728a0d1376290466885a9143a150c7448a21085e043c1ab87930f2e285405f83350ad200b44738a1117ff3b247564a1588b6043c3678a150dc6360250ac45b137629043df86e31479225e1c693190f23074c88f463d8b42042a2c8c56f1be5116e22d8d7f0c72018431e879107820f0c50c8591142a0eb49ea8337109b07741094591937629043c883c314320f0431e8a11060228e422d875d12c621644ae8c5d18aa0394506809f013a01fc18581f31d6e092c6038329146a) (q (ReplayFast.packedGroup 6 0x17c3b0895b1642044c50e8e87144204242cf8a251ace0c2c4ae8c5d21ba259c3f28cbf189a00b451689cd01460274049898f0cb2195425a81e30d9e113419289890b060e642e390b30bda1854a268b0707961002084c061021e2834041808100fe435c51c876112ba3174185802d145a033471a81e30cb2107c5d6405f821e28e4041808100fe018486b8113143a00b451680a3013a12ec25c8bbd083e28843b0895d17ce017c2378a250b660424768405f821e00b45168113143a2ef4051809d0976107c0da8083010201fc03090d714721d844ae8c5d09720c2c050809f00be4a64627835f0b2a049405f80eb065200540f193f6836b020c040807f00c2435c51c8a210ec225741ae8bad289e505a087c061022628740168a2d01460274765810f03c6195c5148a35036a28342d4944f09720d642268a110602091c5188ee7123e2d6a123c1b5141a01840168a2d0226287476585a9289e0d6408781e30cae28a41218a3d0106020403f8bb90f7e1e341f681570e7e091c50c41b5805a28b408781e30cb2107c041808100fe018486b8113143a3b2c51080cd037e06d42ce8a2501ee15a4520c115139720a447541b5805a28b408781e30cb2090c51e8113143a020c051809d097206d451292991e3e4fe45dc41b5821a00b4516810f03c6195c1218a3d0106020403f806121ae044c50e8ecb1442028404e8fc51c7e4d7c1ad81b50f7e1e3413481df14820fb41bd83cf20e62862087c02d145a090c51e8083010201fc03090d7022628747658a21061625ec0878a0d019a06fc71a887918a6045407b8f16821f043c4c08943005a28b40898a1d1d9601842d4944f06b228444e58a311c7e2ee451287bf14820f3c2f78d950f5228d45148e22821f020c040807f00c2435c0168a2d022628747658a21021e0c2c04f809d10ea220472d83291c6a0e1405f8a0d0b5204943cb80ed0f7e3c041a549cb8602020c040807f00c2435c18582231dce092c7b8885314822c8498342438106020403f806121ae00b45168243073a1b3c4e586571442078c2e48c951cb5313e0168a2d0226287434b80a1013a020474449cb822628740168c8f145924963168c26915f17b42c1406392b62f5c6ca406180c601844578a2080c3249451e8c4f005a28b403089cb0cb101860318a390ec2256c590895d17ce249451e8c4f005a28b4040807f00c2020c20f8569017e25eca1d82070cae0cf451483ad14320a541e191a903c1313e0318a39005a28b40898a1d0d2e1a243b28a11146225744b189670602088c5f38ec910b21f941258ee703c6196c20f843f144215942e28799070a0eb488f8a18924b018c51c802d145a044c50e82430ec21b3c4ae896317ce216449286970d12284451883010446092c0f18e8d1aa2196a492c2430d9e044c50e802d145a195489d843f1441018e0168a2d022628743498925189e1dc44e58062989f28941ab8a0d005a28b40898a1d0d26313c51e82430d9e272c32b4c4f821e020403f8f1f14821efc3cb8385075a371450c87b9078617ac6274f1f81ee06fc2f7946919e922be0168a2d0226287421f8a39115e3c7c32d48af805a28b40898a1d087e154c2a888af040e196434b86890eca2844518896306023b24773c6cf14523b9c3a6513b805a28b412185c90d9e4f9c2b24063805a28b403080630cae0cdc514878d0e0d435600a82071a6941161ce8e5a9ff7107c2b24f8d882e15342214ddf9bbe0c927bace390f313d962f791de8227044c23f80631d0e3d927b8c10f1b053dbe76490a69ecb105c2214e7f98de4b12725c543250536f6060832888b7078c603424f8dbe2cd2089c45b144a36f4518802d145a044c32a824f1472150c36786590eba258c764874b0e1619f40ed8e4a9b7b00b451681130caa093c51c8543145228d4367870d2505093e0168a2d02261954030806314521c1c51a86cf0cb2116c5128081010615346de873d1cfe3d9452090a71c96250c103824e9ecb1efc58f858b0edd39fe512802d145a08047254dbd88b628940898e7f1eca36f47254f6580c2018c0168a2d0caa28a438386590102020c84781db0d0219f439f87bf1d2f16343b74e7f805a28b408986550d9e19640f1845b144a3af450883011b0e250c42b8ff3141a39b62d08d4186ae1dd222dc11308fe00b4516806100c615fc22d8a310caa1b3c5148a350e0e150c73f8d411cda1efc74b876f199e16b26a0c47f022615fc22d8a31005a28b432c8e7f1eca0184031865514521c1c041908f1a8200b4516808101061a0482482550e7e1efc79e4f65810600640ed84770d0139fe0168a2d022619542a1845b146211fc73f4e6d94821c3c7368d949d2f00b451686590106154c2a88477115e076c3404e7f94721b3c2bf80830eba258c764874b0e1619ec6a0c41b08ed116e089802d145a19543678a29146a09162a1870d1cd23f2a089c02d145a2494512811314721a543438a111462091422d89cb0cb5116e2a186cf145228d47e58e2908b509160898a39124a28940168a2d0d2a28443438a311a4a290422b808100c2020c03182450cb628a451a87070e7a1c343168b1f0bd63b82122c02d145a1a5450886871462115c3278961048a2e447e58a350d8e1c2c74b4245805a28b43438a3108ae1a545088083010201fc3278061042200544b08543013e) (ReplayFast.packedGroup 6 0x1a2423b54a58e6e1edaa51c62d1601488e1e492229fe3528c1d983b51fe1528e19e94970ae630843cc54a18a9a153c560549f8702068c0a7549781c60cf2a49c30b24155246344809ca91f196c2208571290b1e64a41c3b1075e01c2a3dc7970f260ec46104ff180e230847f8547996f61b1c59e82c109ee1c22727c3371c9e0cf2a36c6271b1e1b645b9546b8e6a1ef42958684a81b0aaca064b39829e01c40d183af05060dea016c02d16714ef601693bca77f00b49df53c7805a4f1a9e6c02d27994f2601693c8801300b400452a3805a4a8a610c02d18414ade01692b69f3f00b47cf5263805a498a66bc02d19ad44fe016913e99fb00b467e4ffd805a3ff2008c02d0021003e016800e802700b40094d85805a3612761c02d1d852cfe0168b3e96fb00b45be404d805a0132027c02d009d2dc60168b7080e300b40384b3b805a2cea588c02d16212cf60168b3ca6130e041bd81a3261151a60fa8b8b05560c92a31c46d0cfd516e0168081001e004c008803f0cfd51660bb92b0900f189c403544f805a4a8c3ca944d857e0cf28b3c02d0026459a48cc02d0c02180c48c47c99a5e1f245995443805a3614383543b805a083493e86590a024f1a8ccd1990ebd50be2ac8102a79700b49e5542d82fe0ef2a11ce59283f074c98c541d8b923cc28b0c1b70be24582a0cc02d0d1a12d425885a90099505e3b09415878646629fcc02d16221b1a9fbc02d07620ebc1ba8071167e13342e15169805a004c8b453f18a9a15640734fa183563e829f3c2230c4a07cc3238913123a2c8442e887b0692092c1f88324a7c30bb411b5183a306161a9efc30123d629641ab83fb070a058451d8a03138a1894111833703c6092c42a885318aa2e445908b8b0c8e19b41a486e50dce101c9e9ca210fed4ee638a948518fd4eae2f78eb0a73b00b400780131c210a4636586c505d20a428f0c2ff23c14e560168011001e004c461537987863a9a9bbc02d0bb2176c9518f9ea6eb00b49dc87929e732d7c4c18f389dbf17bc75a458988ae3f2c76f8588a6e7149420c84d28ffb1a3c33e4135966634bc06281350ff92e863488ba0a6e308047f753638e6e1ef29afc6d315054d2e2fa8b06a6931a2433e533782860e0281cd03901a14cc631393349093212441f532d844608a40fb5315873e0bfc1fd53039a7a1fdc3ff884312a24c6a970d28110be34f28ccc9670fca256c590895d10de30641c68313184a4c648ff900306da0dac276815d0da634f401481d1233148ce9198d3ca57b012c2d752a592fe2c3a944cc43199149ee30190d69e6b3cd430e52799cba2412933c1b72361495ea4e8a76a4ab09c43595253961e310c98c5247846209aa8efce611e6143a62e48f3112ea24c45bc8b751d9225cc65686d90c4e346436d874b0e9a10a429d82c721d1473698c915798863f3a8a7cc192631453638f8ba2a2774b4c33e512b89a211da3fac42f08ae1fd2893c31314e9436e965877e8fbb2a4c52f87dd1529428e54981f314bd427653a838d270940560d383e69faf01ac2f44fc58dc62a4a7b8ca450c6e29d2762c42f1d893c5e53c8a811df629da780d2bf14f93b9e31286429da34e54540451d83c60864179826689e3147427885469d9706bc7ac4e8da0222d6a6d5c0cd1b553a260e081c302ea012c0944e87861618949a487591076222c71f845f08ba21ec5af88ef07860f2c1e68585100601f407e8b630f9e219ca3a81ed0e1a4e741924e3f8fe61d6422f845d110e3a9a711c2710d99380e4c68c6121e937be1f283871535377e30287310f69374622b842f0a86460c6934dc585de1cf26e0c30b01ee03340df8b4f1b3204525a4cb49169d354601680110026003c4a34cf3896e12e427c844899d33de456e4c9583c630ca627cac314ca0e743718872977b012c1374bad809609b25a5c2ed010128f69b48a4c810300b40404a39a0da1dfa51ad27b14d528c61898ce8945b08fc50e4a298da249e2512c30b1bdd263e343898e8e771a947eb46dd8dba374239cc02d02de01c22f2c739011e1cea2f0c5e100da1792510c757275528763ce81569433008c9234a1180464af2506c0372549273601a909c931f460489549899372428a2d9c62727a51656206901486bf18b46e0429f8136494a123c03724a9090e3958684836b10249334113853e455a087c2e5224d04260ee9314814702e492b40a1883e12c204fc02d0022003c00988dc813b33cc049c02d001e004c00889d8810700b45a540818022436a03fc5c91a6d017e57b8cf5159500b60898a1d005a28b402f86930d2e1a2451c8a1114620c043af89631d92216477382230496078c32d841f087e12940da40618422196a02fc243147a020c040807f00c2435c0898a1d005a28b4050809f013a0c2c0878a3900be1d844ae896312b625944b38be718ba3b245908cbf12161f947438a2121ba0424086859f144a359c051841f0ad2159405f85c50b8e091c32b86cf01260c8c1af86150c321614076812306ba09a410c93a307ea1d521afcd6d289a100a049c083010201fc03090d70ec2256c5908d670616257462e90dd12ca242c65f89631d922734050809d0126263c19283991c0642cc508826904324e8c1e583f31ada2c1a123c083010201fc03090d7005a28b40f186531bbd028e041808100fe018486b810f1472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124425484a50032107c22483bb2b6201b4ad7806f00220bbc36280e507d155f65398af715c62bac54e8af106021c341c68f369adf558c64c8b671add326664c8af49adf55f457140e5802a05342e1801105de0f043d885ff13fa3fb40e087931ade03ac10b81250d3203926b7c1ff0d3a5334ab18d6f15362b8457795b58da256d26b7d56313f235bc32195b5123a297c52395b78fca52fa6b7cadd156a2b6c3868d6eab6b0c4c93255b38032111c221865109e656bead795b18356068c2e155af8022020cad6c2e703c156aead28157153a2a4c29f8a94ab5305bc0a655a7950229ec5448f392b3556960ab8a9aab472f5c4df4bcb959a2bac5e58aaeab4356845704cb1861a32c2ad0cb4715dd567e7e5959d923e351aacdca8114f62a0c7e58a76a927524caccc08f011a0f9aacbca6b152a43d45405595825204ac0ba80eaab2718b43355591952a2a048c98a52ab1f2ae43168ab6ab1b2bcc5778a7115d2562e3868924ab13172455a55878c02170a64ccaed15be2b9c57989bf19321ceaabed5632afa56145b3915ba2b62bb2ac2cadd0e3e2b6aac1c7a513023c94626875d1b122aeaac0caf515ee555c55f557f8eba2b9aabec7a3130232b462686470eba2b7aabdcae915ce2adc7288ac4a97b0d54a5e556baad62ab2abcc355066d4f9e18593e6aaef2bdcabac5ef159555ce2f78ac2aae317bc562556f88ae2b1aab4d569159955b65758ac514d62b945298d9520ca52faab5caf715962bbc5748f391f953fae7f58a54aad32abc578905f15d5559e5148ae4aacb2bdc5658aef15c21b443218c991b29558e48a8add0c5a2b6aab0c53f14fd557e11d81e0aabb557457b8af315962bbc031c0630eb95576aa495590eba25744ad8be717ae31f4aadcd89157d556657693ff1575555e2e48ec0aaab4f3c2f28530a927524caa855538bde2b22aa8c08f011a0fb2aa7c7c30f2555369b48a50aa970cdc19e835301cd551e3138b66aa772b0c5a38ac6a927023c00c86012a8e524ca9d86930ca21a1c34a823b0a9e0784221837909e6170aa9dc54f00321804aa39493011e0f0420f84490776111c03793cf0b8654ec346869906f21ebc11d81e1042e5334aa68ae915de2b8453886d10c5a190caa593deaa9b27e43858d6f156a292c8118a630c8652fcaa5c7e5123935be2e485651bc2239c6b78a6caa932ac49ff8ac6aa8f54dc2629484aa6f170c1ba8798a927153ca9b86510c02023c04687c518ee524c34b823b03c20de42e185290f69524e3288019002a0f0422186a100da13cc9e785c30aaa0de41ba810b03c2086412c825b066e03aca4955458616115c7465543950229ec5428a83268229daa49c5ab025254fcaa0954315ce524c57655438eba256c59093a2aa7f2a1c5428a8314f254f62e48d16aa730c2c59255378c0254dc1ba95390b8554de300808d078254f463b869d0d3612a42a784a52a7e006400a841f08920eec03693cf0aaa0704075810b024a0396a9a954101ca54dc57940e593f20392aa0c87f12ba1d7452b9487159154d6a9a8a84aa7f07fc1dd85c306f20cdc12c81e0aa7b180400c87af2a7254ee2a78449088e13e42488530aa73153c1dd553795de4cf4570553595064cf453f5533876201c2a98cb5d069154be29f88d8a66f4f2c99b552d85d60fb205cc1a10172042aa95c6d10c4e4992a94c457090a2edc4345527825a23b40284b17962e51d21ebc3d507ae2c1aa7dc01129f53a363168e8caa4b1b8c453524783fe491aa91cd131619548618d8bf4aa3f08c4a7f551d8cf61a143458236aa371a2ca8cc20116fd33ae76488cd0e9633ac2425391837a06fc9c855178fd60112933d26708013e267c48d86aa2b1714a0555138d1619f2a88c3bb0969543e2178f26aa1b3adc3689276aa17074c87a4fcd9f9a2962a84c3931b6a48c6918836caa0f0e4c7c354638d22518aa82d07314a5518e39a9462aa070e741fe550196961a02a7fc68b0d0153f646087f6a9f7003c009891085f735d417d8252966f09c459b54f990861fdaa7bc4d10521495692a837aa9eb0c0476d54f388e611d4007803ea9e3004c0078011003553be1c591b0a9db1ffca75c7e9009153a63e287b8988f311ca5f54e782fa039aa72c385067d538e136826b056e0c12a70c7310f79537e28f8476a9bb081c19d54db80a204aaa6cc20f278e196a424c0510b5604a2167c1c9059e0a6c42454d781ee36aa909d32b2425535606e83389ca317bc2e48d130f061d844ad896517ae242c7288c7ca7630e7401483fb064a35cc1208849845a21240fc400d879e198c317800ca2f70e74450897313024dec1fe8b0b1a3a0a949d8816322f5534e440883d0c5e3a9aa68c6cd12d2043aa67c55b0aba2372a66cccf19a216a434f54cb87f631841924f9d875e3e72a64c7950f261774951400d873a0c2c3d1898112fe261c43a888118321f941a4834b1a3a2c2c6b983270056059c276800ca98f0acc14a54c59b0e3b5c98c42db860246141c58389161e260c4c38ec90fca0b6c3a994c39abe46c2a60c2010cb13b5638f8ed5104d52fe18091eaa97b07fc19b504d8cfa413434054bb840e196aa5cc98112fe24b441e94b786ce1acaa5ac04d096552ce1e1836aa9630a2c00854af8d2211daa56c20307660cf2a55c62d1ba952a60ef8295011e3fbca53c6850cfa) (ReplayFast.packedGroup 6 0x3b045465631a1ea2a12b17ca8d157e12fc53c562989fe46f42e2841f2c5258b63ae8ec112c62ae455b8a6316be2772b15cec114c6311c525562995322bb45379627ab822b9ab12ca9b150e588e1c3961aac43189468c561f8a9e1122591ca9b15d22bcc5918a70ac3b309454951e5910231343af8a9914de479457356078a9e581ab0dca9b15d2409c538561599321dfc1f78973113e32b43218a931d4229a2b08c6852ac50fbe64c83eeac0f2bfc07255d3956a3b0456f4e4592362d445fc89630eba159455d4aff8ab633e21f7cc5518321dfc3e840e58a9e2bfc07283c12c36574c2ae83ef0d2610dcb0343efaba606ac1f78aff2b76586c07283c12bea1b1429780131c8a5842ae9d61b07de2bfcadd86512ba603941e0855b0aba5854b06808912221334afa91bd0d12459c5ef809eac370fbcb0d87b30b7a1b12b0dd5d307ca0fbc57f95bb0ca203941e0841f0ab61574b0a894f011200f401f84cd2bea090c8de8697013e459c46a8b25180a0c2c05f90d72c334f2c19e4aff8a9e574c1f780e507820eecad8855d2c2a2bfc36287b30a5e004c2f584470112583cb0bc68d0e812bfe1778aff010d58562e183790d9558460079606ac13003c8b380132c1158362ae8084aa6f57d4a9b8442a4872a74544875f061a490aaedcadf15ea2bcc29f8ae6aa6f01bc14843ef81ca576cae995b307de1e4c3cc83af076201c427995370f620fb21f7c54f07dd581e48885eb2c190fbe07283ef2b66576cb0386870d2a5842b09ce2b137d58462ae95cb0026354404f9169121a496e4ee83010e1a1b4c92d560781ca0fbcae995b32c0d583e49d8bd9122158363d28bc51275581e31c86512c0e576c1f6555baab62bdab03d5db083e0f8cb0386011232004c007960b9aa25826aab894eac0f0f8caed83c1083e1574ae795cb0b86004c6a8916706ea253c486875d12ba256c4b38c0518ba2c843f280bf067a435c185839d2746482cb02c02b2761541e54c8aed15e6541c54256038ebe2bd2b00caf1155e2bac9a08acca3132aa45368ae5158e462452a46a9937e2a5418683930d5236d2affcaef15d23c2c53855fd8f0617247c38ab8abf72bc457b8abf155e3de457555f9abf20c2c25f8a97152a303452f55f994ea2a0c52e95c1150157b655d8aed2bda2bcaa9ecaf715e22afca9e8af4a7a32a549e88a5eabef1cfc0495143a2862a22afac4f3082a110aaf9ca9915ea12fc5425381a7022992af8ca99150a0c341b655ef951e12fc53d55ed95563de4573518988ae4622af5caf515da2aac5648ae7137e115c715835eabd332dc4ca55e78da62a5aaf2c6d315e1578e2ad855d128e24349ff894eabc32a3c6f58a46abbf156c2ae95dd928e253caab893aabb7023441195b09c3b0c3470e55d98c5a40644df55d7950229dc5418f7914f157560ab8a9caba703942ad95d18aba56cc04283e687df153c1f755cf9046105404455cda14629d2853caa5214e2b72248c4912b8f104c23b55c3873a4b6a9a8ca9715264cf454c4d0d86a60ce21f7c3ef07763434a9b87930f62571cad883ec9fa71a3c9a84d0d81ca571c1dd95b1083e572c009800f1aa2111c48688d90db23f4c4898b511722258c3ae91670d1a1a648b4809f13bb088c59843ef877656c407295c71a1a0fbc1dd95b12b962774ae185c29a1b0eecad8949307de0eecae5841f13ba3432ae5c55b0aba0222686d5870b86004c00780831aa21ecc4a7890d11b21a142e48d0d0e752776009800f13ba1122ab2cae115de189cab2549d95c62afc5788aaf15ee189ca4e55c988ae1fcaae3c0e52b6557165718b4715e1570e3d88792ab5302d4ad455c186263032aacd55915e556ce2ad855d010d1f4657087d115dd56164fc87809fbf2b8c55f8aaf15ee2bac7ef8d9689432a6c543898d14e1112e25084f908950ef6036806f0779524e2488413088d03962a780e4993327e4ac28ae081cb524c00c80e5193219446b795a3002205240d585c31046133414784430d8e1a243a055a385d6551e14481e09adf0f8c1f2801099330394a4980190782107c22483bb088e01b403793cf094a12a42488d6f03560044041828907c6551c64c86992b46327ca3755a38bd6558c7ec95af0f4a2604656864313f256163688aee993306ac00883e30512020c2f593cf002a0f0464c8c9f01d607840f1821704be155408581292a6a568cac287611592295c1858eb0ab0b558c4ae895b18aa2f5c32395850f51568ead18af499334f3c2f583c119322f64ad1cae3267a2bc2aa3c2890bd61a3434881e103c6551c3d28981189a1d7456f8a6f14522bb2aa3cae315e2551c57a4d6fa79e0f04a9b85c302920de4008808305de0f8c0f08fed03c635bc34c8fd92a83558cad786472a82244c57795a315d156be5348adb15ba559e4df8e2b1e15550629f956714d53f665398af715d62bc47ec822312262e4459840e5a92656cc24884a9094a107c07286510d121a5c21e86932b5e208cadd8011035656ec00881a70b2e55041f455bf8f4a1e8c38a9570aa8356ec008819d034e0f0411d81e1050a1b0c03887b50f8a1e64951838502f64e14092954117ce3174adf8abb1a9e295aadfc30b0ebe0c9c4b387e52b2256fc0668b2514c556fe5928a42ab7b2a645469245148d56ee17782e70d8d56e65398aeb164a2bd2072d4932b66)) (q (ReplayFast.packedGroup 6 0x14e2a0ad42114d50dbe1b7836d05a209f229cc3310ca2107c22186a12bea01b41de823f0d96170caa58271025e449ca0a89c113fe28dc54c8aab15ce2b24b3184570786223478894d30a721212a0ad1270eba257443794152cc62a6aa0ac95b197e258c5af8ec912ba21bc62e9127282a3014b5692112cc62a2c53a8a951976031c1ce944b2d5f1f1c93456ad951e59c453d555f8d2e10f4aaf86c38d860a142e1813f00e15aae2a184571b122fa424256a9919a3b1ab53caab15ce2b242a18457117322e433756a59b1229e2a54c60301160234328854f0aaa15743de80850e7a1a2433a844303c201bca54552f8a9e54bab51cbbf13395a7e5af8d9ea7032a3c1e19380a82b287c4d49415151954be19880e5083e1574a97899f2c161cccb4dd66d2b65582e8b380112c1554be2aa855d0ca2107cb4d85eb0c021244aac952f0eba00444ae89631fde3fb45f38b5f2d3e1a5cac68d8915722adcb50c9dd14c55a7eaac875d12b632fc4b18b5f12ba2f9cb1b8d892d3b2adc5588d27153d5a6e2ae86510f7a59cc2e1814d00da01ac22186890d2e5a6439e82952abe572ab4ccfef2b655a5e0668c04ad2b2a64537928515cd582650f89a9282e2a32adec5c9156156d6afa95372d0e0042a97c6012c12251a198d52f2cae1e4c19887c29ff356f453a43318662022ca97854f07763fe436581090aba02140ef82710d8a595c2248447038e12a426d8799070a524c2aa80e5083e180cb4085c30d3a355c98f812f047e0c7413283532b6a2a645648a5706260f0c1b48b4f11022232adac75d12ca314caf4910d0eba257462a8a1715262a3481696330b962d9c32186e729f353e40fb5351980a059c7604ff9aa5e595c2ae854f0892111c19880852a9e022c0378295011a1e641c283bb01ca107c30185c30f7a04bc385873d0d2219d40f081e32b6a1d744ae896326a2315476483131ff2192c3a69693860229a2adaca9915be2bb431395b49ff321bc445836f0d563fe2198c54f089201bc03683bb0aba54bcb2b83310d8a1b2cb448290866354bcb2b954f2a5e153c1dd96570aba1124036814d0b8617ac22384a9094a1e643c994930aaa107c30087ad0382355cb4695632d2a5a4c073833127c55a5654c8adf2b6a2bb2b49c75d12ba256c62a8cbf2a76161407681252bc25a46ab1968f8626222ab46c0931fda2762b45c22b2cff03f450655839bd6296a059c0b3007554be072841f2cfe153c2ae8cf908920eec036806f0d8a1b2cb4382912d120234a9787410c0653a2a97c70b0aaa153c39595812a5e2a64579955307b2560aa97c75d12c6256c7648bd70f4254bc3d1965b0dc639e4309874aad130534a58852f0b8559d655a967515795a1e36282e90d9554be5878a92a38f1c547e78a949d57003c7554e9195c6471c7484eab9aa2027c008952f29f52f3e5e78eaa8d931ccc3644eab801e354404f80111d562362b42c1fd03c15a0e045874085031ccc14086c6828f051c04256819e9e3ed472a86030f5a090c36382e5012559fe20f967d8a9e568664c95592ba61d744ae8c5517ce5684ac48fd12cf7362455c56798e6e08cc342567784120cdab3ac53f156d59ce2948822a21b1d74189910cace30e4c1b7566f87b22c92b36d4b10d8d59ae14286caacd356a419e566787862c92b32cacb15d2349c556566387860dc2893c30b224d5986563965918f9597e54d8ae9213e2bbab2ec3c91525596e1e48a9aacb30f2454b56578bae33e2591ca9b07862c8a886d10d06dd01fe03f8ab8ac8f58743c18f311a1d03962ad80e48aef15dcb0fc7150e1e2b922bbc7a313063b243a940e581ca13fc2bb961f0ca2591ab0fc0e509fe587a2bbc55b0aed574e72295d3156a2d1c55c55d39c8a574c7608b4715d956e614386ca8aef153c2bb4e9195c63a4457b50ffa1fe2b0aaaeca89061656e27d9cacb150e521c52c4cd98c021cc47d9457781ca336467c8cfb0d1215dcaae5655ab760a1c36386cb099e1d02b26d64d15e5557667c841f0aaa15742db955d2b764f3c36280890e8155761e0955d167e0ebcb29c7c3227d559e57a8aed14de559c57356519a3a58fab15cb3f075e44fa2bbc0e519f233ec34b8689095219442bb8cd9083e1554b1583e3060e1eccb2885b72bbf4f3caef5651967e4fdc14382c2ac5b5634b16964cac9f3b044a7564d95da29bc5738a852c971b4c38687eeac570f8c18383e509fe17141e0841f0aba16e4085964d06ba592caca8b3f2c560ebc16182831275593627f85c5083e4f2cb1d838100e20a0cb16893aac970d742e285e92c9605e49f1564bac565562af7d5ef15994df62da86c50a5e1d022bbc57726f9336666c83e8ac93150c7b2560797aa2a3a66cd6070ca2039427f855b19b2591e2a791bcac633144a5f5629a13a2a1a3d9c5b50f661b128f2ca991d062a1266cc55b0a9e58a4b03865101ca13fc67d86890d2e591c2e283c1083e47944508cd9151a298c87a8a7899b347944508cd90ebe2a64b188a6eac8f16dcb1d86c50d9617a403887af05662ebab22ce31153d590e5508ac71ef22b12af3d6412bce1dfab04c0872c1158a62ad9628ac833a0cb1fce9b150558f67608abcac7705f40bf833cac53153cb145639951e03dc523563795de2ab45658fcb15d158d617787b4ac53581c32880e519f61a2434b9628ac67) (ReplayFast.packedGroup 6 0xe142f4841f088e1a3434c96f10aaa5504ab196152d862604714883d06264f42b44c1572d722a4c52f8a750e1e5432082c1a1020958562f78ac314ca28a4563460d811e1832755c0870112021475555f995d22b8453895ab8e2a2e8aabed28715ed38ae2a795370bd20b6c22386990d1a38acad55541ad0e1b1414886cb0aba585c04696889c570b6ca9b84470d1a1a6422485e9083e0eec715549b8c4a526a715c06f00da0ef4b7381e30426077436595632afa38acaa0961507b25acaa9bc54f2bf20b6c34986950d0e17a420f8cfb2a6e1e641c285552de25bcc54a93d11e722a3ab79d61f161e26044c387e5104e447c53548279e2238a4677835f104e38a49c9822308ae2992b78ca9d15d6409c5394e739ce63a6ab77d5d52bde055c5458a5f1a4a2a52b76c97f1832597ab75cdb714b95ba654096d114b957e62a795f8ad6b2b948138a6ca50f2a749438aeaabf30b6c34986870ca217a48de8cfb2a6e194403683bd2dce1a1c34986950aaa57e4b5a56e78aba0cc22f4c2db2dce17a4343868d0a9e111ab73c2db0f7e153c3c9879509fe33e459f82bd23791f763ee8a74adcb2b6c535898d1501599e53896d10786220445093de912f1b8c44b5621a50a29a29c9caa913ba29822f4c54f0bd14b569c98a649607409c53245e985b6107cb338449088e0eec34c8b030bd24b5455a8abd2c422ada96acbe315c22ba45388a870c4a4b525f1cf272d9917a6581806f0aba17a40f1821303ba1b2cab1961515c223a455e4b03ad662c0c5f18ab5157a2adc66eca6314f21b8c66e4be3ac6617245708a71150e18940f98be313192c0eb59806f0aba17a40f1821303ba1b2cab196e5156a2af4323838d160657f2b72d563193258cc2e48a7115de1f44180870d18aa5b8e4a0874caccf107c16d86930ca246f42aa86950aba17a4b5596672dc55aae5458a9b152a2a34b558a8eadc75b7c2b28abd156e5b869428a62adbf239c79288cd12e65b34b675667acce5acab6ed633156d599e16d8651237a1a542ae85e92ccd5b6eade8acaaccf58a4b11838d0b922adc8138a62ac67172457445e980da0ef4198c33d066e0d5c07342db86620b6c2f485d719f61a5c34485c50ca2107cb198a9915ce29bc55d96d11cba21fab19cb3f0bae1714b19875d2db6449c7608ab72cce298ab6dc3b3067a02fc4ae895b17ce2c842b68ab72da2298ab6cc7e521e9345e68b890cadaf2204b685157a2ae3092b6aca992da7341461245e985b60cc42a785e8ada3088c66956cf95d22b2c7638aacad9b1e0cb65c38d073a29d2b64d65f2c6d17a627f85c50ca2107c2f496c915e62aec2b28f2512e658ec8f256c98b8a58cc3ae963d12ba2f9c60c8e832c765a92b63cf271849597e3c1877f0da6343a84fc555159137662f78d268a731d7c4b387e50a7212fc6ec8a5c8a73297c1e7905a85b714e4aa782da9c5757fc715965e9ca3427c72846a987b21aa2728ca971ca229b2b5aca9d15e22bac5398313044618b4b5a883aacf70f24545414d8b8615740a65663acf62bba03fc07f15dd59663d296590e3e5ac216dc2db0a72598ab60d6c115e9598e2aa9662ad8b1b4c3a656c39f9e379c54b56638a9e598ab60ca3f13922a74a0b8af6acc7107cb3156bf98322c2c53a56bd95320f64ab356bb95ea2bc4575958b14e55ae654b84bf15055ade5db8948ad6b2d7c5e556b39536172454656b187922a527fbca9715163fdc54a41a183520682b56d55315e959be54e8af72bca4c62b00d60115e906860d085c2acc754f4aac875d12b62f5cab7d6610e1e2c8aaafd58d0aaa55643ae95812a92256cb0f8bd717a92c8e587960685b714e41988b230d121a2c2a7841f2bea1b14365870b04e2560477989c113fe2a6416d8a6e964714e4591854f2a6d3946189966e96470cc421f86970a72107c59196950aaa3942aadc5ef151d54deafa84432a6e1b14365968700da0054b44808d0e81417e18091849ca31d744ae8be72ab61d944ad8bd72b7e0f2454d8a8d1ca22a3a7fbcfcb151d33be5728aa920fe55bc24249378786387229cc3310a721e4c3cc865101ca107c2a785550aba24dc6779317295217ac30087ad09225a34aaf84430d42355c7fb8aed15562b9c82f8ac89fef1d744ae895b197e5a7460280bf1b9e57841898ff7111618b4adacac51bd6294a7fbcff7158d557e1c284a509521a5c21e92a32abe2a64537902715cd557e3af89670fca042c9c2912706ba5654a97924514aa294c6068a42a9531ef4b3985c299df153c1c283310ca203944cf95b50d121a5c67786c50b7a1ef2677c55d2d324e5404f8c57a04e45a249bc3310a7215542a7855d0f320e14328863901ca107c04586032952021498f87bd0d4a3d3c385955f08861a84afa84db1aae1b2c2e1827103be04bc49b8a9915562b9c56483130a86115c1e1848506d2222446349378eba258c4ad896512ce3b244668cbf18a61f9449b8dcf06a602fc1328c050082315c54f4937863a1decaf48937151e33bc5264937a2a624dc54f8ab71d4a292a49bcec1126e0a942a186131bd6292249bcc0526a21f6449b88171bd64574068555f81161944aaf42a58ea60a943a5552f949642145314937a36e4d4476085c70c2601743a589370de114e6198865101ca54bc045860329523d3c2a785550aba1ef4042870b2abe))) (q (q (ReplayFast.packedGroup 6 0x33bc7d58de7104e26028c4c1c12a4e33bcb0f8fab0c5a209c4c087a10bd65554aa3821916622d7c185883a9f570f3cab64cef95d629cc5578acd2552296a66cc5550aba23fca67801b2c9224425f4c07f0a9e19448de84f900de01b42aa8bcf0d2611ecafa869505b61114072841f19b22fa42aa854f2bf655acaa4961f2df252a47d58cef02920df41c18385231152a676f8aa899df32ac1c2854f0aaa55acb7c8cef2bf546261388b7299df209c4b98f8699570df47b185bf2aaa551a5f4c54f0aba03ac34986950ca2155420f94a919de1d9c3b483bf03820dec1be952704e216fc3de870b19562fa4a9e95d697d346245f49662aa7b3eac1ce8b738da62dcc7c3529badee2ada655d6cf195658da7d5d58f0c5a5bdc5744cef8f721edc3008fef0e7933662ae855511ea23fca67801b2a8a24325e7c6870d1a111a03fc2db179e1e643c98cef0a9e01fc1dd855d19b21b14365958b0f5a54f266ccbcf2a9e107c222855d00fe33bc16d8bcf19b21a743cc83850a9e112403680eb088e12941dd80e52c1652a40e083830b7e1ef4385955703c2078c12f8fab2a6a301c94d55578d3a086412c8fab2a6a555c94dcabb14ae0c2c94d5557aac61d744b18b5f0cd62b6c99e8ae499b324ec46c933d12192f3e677854f00fe524c1dd844b0aba111416d841f179e562cad04bcf8a9e0eec2ae841f2aae4f3cb438cd9179e24eaaabc41f2ac6555c5798adf150a2bb41ce873aaaaf1d7c7099534a1970c2c4454cef80fe432c677954eaa7f07cc6034cef8a9e11240378445088e1a4410b94930776157416d80e52d0233bc47a88d913b22354486870b2a19432e03f854f088a111c34883bb0aba0b6c20f967d279e24ec47a88d9128e23543ae86e321962572a4dc30b24e552160438089010a57da03fc5550a9e01fc25285aaa397472c401407f8aba153c222841f00fe1a2c34480512e02111403f94850a9e1a24afa82db01ca107c9e7949a948303dc520549b8a9e526ca9f5549aa922b2aa9ec3770b8533bea548cef1ec651acaa3549b8aaa153caac875d12ba2f9cb31895b17ae3064b79953d1bce096caba54858a9e11142ae8689088601b4075868b0aaa107ca42893b129e23d401d8c0506ba033442488dea90b0b6c3cc854f0d1257d432880e5279e553c677d60b070607842df86750f79096e1ce8f8680ff096c2ae854f083e57742aa854f04b601fcafa82db083e4f3caf6875d12ba258c5f388cd2cc65b3caa49557156e4d0454f46bb91fe526ca67425b8a9e11142ae807f088601b4075841f04b624ec01c894f11ea00ec0428c05019a070409288de84b701fc328854f2bea0b6c9e785550f3211142ae844300da03ac072841f0d42553ca54960b03820e0c0f085bf0432096412d87bd025a1c2cb53875d12ba258c5f388cd16be566c6779593156e353c529407f8a9e0b6c21e948505b6039434b855d083e57742aa841f2e065604abd807f279e557a03fc41f2b0212f42e0967306fa0e0c7fe838504e25564b0f875d12ba01fc496862d0d755c0ea7485bd0b7e4f3c1be960b07055c0649d894f11ea00ec60280cd11be0d74aca5421a84229b2b39d6730b825bee1478382888b153c22255af879e56ba2f4c1ff0462551a222c2db01ca111427f8cf919f64f2c344869306fa052c2f456f5867a048419b549b80364d044864e2b802208bcaa3444585b60394222855d193e107c7158449088e01b4b7a86990d1a526c9e796fb070a5bfeab18c9907de190c5a88c5512ea2504ac28a7115d22bbcb7ec70d1aa95bee1bd81dd06615b8e2e48ab887df558c64c8adb15c229a456e95890e1a0c041f796e2a953052430194a8a937253c46e88d92936251ab7ace2b05b60394222855d193e107cb7a93cf2b415bd649d894f11b2251c6e1c5c91cf11cee6e1873a80ff01fc5764bcf810a2f3a8a6cac514ca453456355e3ab66572c39e4e2b85b60394222855d193e107c3288e2b0d0e1a5434991bd00da0cc41c295e32b161554ab595492ad657ecb0f8bd5188657f2af1cc9f083e1554b7a95e32c165bec0f0560b86ee0a24a5495872c155bee11d81df1fde0e0c2df87bcadf32adc57296f7ac663782b7ac55d279e1b2c4a788ff11ba251c00d83770b92170c2f58e1aabbf56cc1494f0f8e1a53d2715c2db01ca111464f841f1c56577c20f84452de654f478785eb1c425562787c6892a7a1574328844309f2107c2e185552bc60524aac875d12ba256c5f38bd72cc65bd478785310cee07841bb833d017e30143878bd515615bd62aa865109225bd2aa3d54700215bd6b4696992bed5bce3e28e550f6e1ee4a5295e30e6a582e3018010ab9f0f3caf54e2b85b6327c32880e5088a157420f85e90d42110c036954b070a38acac585552bda55ac3ae895d17ce30647c39662ab174f3c04495418d8a5a1c3a04e2b85b60394222855d193e17a43508651088601b4aa5838509f2107c2aa847b1c5657b43ae895d12c62f9c60c88cd2cc63e1cb674e2b99b25a1c9e780852c1517a63288697087a4f2cb0c837b06fa1ce4143828312762354486958b11b9111627983bb279619441bd837d2c32052c39c82870506573a16dc41f05b617a4a9b8e2b2cae1e641c295411aae111434c868d270a055c5498a5f27ce2a52aa0c54f1c5654dcb2b82db0f320ed495184f30766) (ReplayFast.packedGroup 6 0x13dc28184fd0d7611ec715c5552b9d11ee35d85e528ae11ea35dc5552c0111ee2ae85c30292156c2aa847b0a6238ac35d43a980de01aca6c83a9056a58641a994010a9e039aaa1d61f0f453f7646e8fdd0d2e1b3cb0196f30aaa2c2caa1560392e625b46268bd72c06587c3d187612e453f7636783631fba587cb2685550ebe316c4ae8c192aee4a0c30996509fbb2bd47ee8af6abff25744b18c1916be1dfcaff5723879e2bd29a2d34515115c4655696498b922a7aac5c97311024e8a7bac5b90701237603f88dd1eea196c2ad962b167e3e3c1d88071099a1574ac5562b857a5954b248f8ea5c358ac3c94f75a5c22bd446e807f0cb6078c5fe8a892e22082c7ba5711ad764b8603f865b2e225c8cb888aed15ce237403f865b14de2ff4970571191ba01fc32d8bfd03c65c44100820b167e1e641c2855b2e431574b90571191ba01fc32d9711040a2cfcaa757118cb62ff410882bd2ca53dd659f8f74ac1f17c469352e1950a088c785830b16c24c1a5fecc9f041e2cfa46ecbfd25c25c7c46e855b0aba2442970d3cf051e4a5426684cf0d8e08140388741028656ecb7d4e398aba24ea46ecbfd00fe237432d82071c713bbe1e0960e9c73156c2ae94cf2b161d7426685c10e2a256c9e58bd71dde0df246ec75d17fa01fc4ad8bd70cb6156c2ae958b099e170446e828f2df61b1cadd874091bb156c2ae958b0b82078c47a88dd0e2a1e8c1e08e3906f94a569e7828f03c2133c36382ed0e812ff694a8af706c62bd45fe8a8900fe196c1068fdd94e61d745788aeb0e1a18b4af289c9147e25744b18c19125a3b245af8e9b1f0e3f7435991b90cd605a426f92e097fb2bc45fe8c1904b5577e62487a2a52b4a5403f865b2bbe1574b8855df840e0834b0f855b0aba533c46a892512194a5694a86972c3e577c1e087a3130231343ae95eb8aaa57aaaefd29500fe577c32d972384025c7e2ae855b1275577e94a971f2e3a078c10095df07060dec0a583850ab65c8660388f4ae3f4a5403f97198416196ab8bd61f1de54a5694a961f2e2e5c6294ad71d12c24a52b8ec07f0cb55c6e60c8f86ae330f04ab3571787822f728b3c00f22cd5c562ad960c9faf01bc7eb571386fa0e04173829298470c2c1118c22ae23196c2ad8207127554e65748a7115e654e454343bf857a0efab87c20f0cb55c36573835f15d95c2e76c8eaca14f25cc4ba8cad1d92555c8535709a34a2abaa19c21b0e4501fe2a7807e95ff32b4483407f80fe153c0728689286501fe57f807e81cb01fc27f854f01ca156c2245537873a2a12072c0e50ab654dab83c5ed16c55c161ec928eadef2a5c54e8d6115295b5695196f48ca329945628ac70446564a222d6d515e90396328854f00fe13fcb7b80e500fe1114b81cb3f0b724a2ab80c543153d5bde2ad91bcac5b4f2c198444580fe13fc072844500e2050c0bf837c888b039403f96f7086e592422286970a9e171420f962cac9f459c008964eadef153ca19c07f09fe50cab79caf315ee3bd457456a78446298ab40d5930cde115c554567d8efe59ce4b9966990ea4112b2cc5e508f614c4a7d8011013e53c4b0f88ff121a18b46c15649ab7216ec945403b807e00ec2cb563d8bde2b1ab0ac2b30d9557065758a7315e2570454e560b94c62ae455a950d14f157b65458e1b15295776b4495d4ab4f2a2c53096d1154d56860db8b06ab035564b1e875d12ba2f9c60c8e9b2cc501fe2ad807eaacb559454355759aaa29c2a9ecc992a7955b6297873eaacb2ab455e8a7115c2328c52c553d95de2ab455e953d15c1557e64c898112fe32b460c95572abe2b82aabd5571fa22a0aaafcadd04b629faaabcfd1219229b2aaacaa914da2a0c55c915f14a94c5e98b96689a933524525554587862a4aa9fd6590f4154f6313870f1dfd524e53c81f314c5487e5768adf0da2487a8c4d1891551487e5768adf243e3f428c4cae51a4e2b1a7ecce6b1c8d360e79c8cba99b336dc5344be9958e289452a48b986ee1b2a39dcaed15e61cec56f482782920e0a252caed15ba2a0ca9f8a6c8897379c3878f5c87df14ac297868485b708d400841a18506078203fc2db088a107c2a7855d00fe2f3c413844707761a640d093cf11710686413854f089201bc222807f088e1a6410b84a9094a01b41dd8bcf0aba155420f83ef08961e4c3b48be91b060684aca8cd89b0703ac0e0812d19b332ac66c95af1b062a0c9f38a6c9b0756bcb0f8cab1b0608640f0961504e21e847d5c97f125a2de26c1d6151da933665718a7327ce2a22655cfab15d52fa62ae88b991ea2364a6793e711a9112e20f85550a9e01fc413844707de55942ae8bcf1d563264222844900de1a6410b94930776112c16d80e5117205241be85c3070a17ac7ec87812c3e398245cd5630a9e32ac1c2878112e63c9441e830b2d490fbe03f854f104e111c34c844900de01b45e782db088a039420f8d832ac6153c64c83bf07de0dec1be864304e216fc489891b0f7a24ac5fc870b16f2598a413c54f00fe2f3c2ae855505b6107c34a86932bea209c9e786c511fe533c00d88d50e16115c2a182231171209e03f854f0ca246f427c806d0aaa2f3c349847b2bea1a542ae82db088a107c5f487930f7e1d9c3b48cd9104e2aa45728ac715e241fc7b24827ab4e03ac0289189029206842e195950bd6)) (q (ReplayFast.packedGroup 6 0x4f461d68c9f1a1a4dde06e8b10a68b3824b0f85d9167e4a8c3ca82b50ec2256c5eb954327a23bd61e093d49c134ddc9ba4dc79dea0ea45718af70dc6576c9a28ef507522b8c57b8aeb2bb61a74a728a5b0aaa2b3485e875d12ba315460c86e31b8e256c65f8b2112c62d7c7648625140e272451f823f0b925154aae8ba91c1217c498154e59dea0ea45718aeb0c4a2bdcaed869d06a61d74a92895d03c62f9c60c854f157e17242b39355017e5392bb8c3210c8d5dbe00e8b5caedb0a3c0f04ef58a9e0ea4aed8ef515b62ba455b96331cf15dae86e8b34aed30f3c8bd5767a1762a6abb2c17502ee0ce2bb1c53f15795d8629f8acaaebf34f4a90d52116595d7610981dd2e555d6e62e8e5aaeb3351486f8a110ac92f863238be11cb55d5e173837caeab12f42e15753ad2e0112ba8cb3f0b6a56e2ba7c32118095d361c383faae9717bc55057498136025c311574784f6130435c5745ae461e92ba1cfcf14e95d0604d80951446115c24551e9845651d2377c6ef23d15cfe3bf8db52d6553de00c94f6ae7b1554547573b8aaa55dab9cc30d17e95cde0fe828505855cd64618e8311e95cce6128a94ae633094461572f899a4f3ab96c5c9129d5cae99b84cd0d954cde99b8070ae5358341f65727850e2cfab92c30b10791c96392845f0cd11aa63548fceae431554b56571b808e094ab7bc31b14195bce04b809908015b660ab8a92adaf003c8b456bb8a1619a2a99d6bb1f3a54cab60d2a30f3148062e99200ad7b4f2cb5dc37d06f6050caf556539f3a2cfab28d55d166559363778dc6ac0717cc2fa8b071666173c1d08782ac0313b432155ff84460942af5c28700e151964b387e512ba30641d094650f05573e01b80350cd955ee2668504a8a713ac3bf4e41874a514a072c41f1c8203927b3cb330b363d9c583484d85622132ab3c5f5226d557621886ed0c85541e85994b9837a188a8f2c5132685384e62a8c1911c92376067839b06591aee709875e8a7325fca5c971a875314e457a83a91ca21aec37988dd0cb62a740f18e2b15122d963b08b651a891aee29c91e50d2e1aea8f2c53914e60c0457a8aeb15e218b4386876112c63b243a686cf11ba2c0454e4e2baa0e557229cc3a91ca238ac8f286f30ab6196c29c8ae70e2a559c1008e38aacf29bc54c9653161e0f24a8389872db22a1229cce5107524794379865b03c6156c29c820d0402082c59f8f8f070a5c8229cce5107524794379865b1c5614e2aaec20f167e3e3a29cd653070a541c29c5539941a19a2a83c2bd0de6081c95184cd052153d659f8798a9b32c3c5465457a0fe1d2a8f2ce2b23ca2a64b5e83d90d2e57aa8f2ce2b23c94f4658796f6a3cb1d744ad8bd72a860f64b7b4fdd9aaa29b2715c3a911ba30841d881430de63f7434b91e51c553f761d488dd18420ec40a186f323ca3f72931c931130547963af895b17ae550c1e0837c8d535b5c4c043a98d520ea4b6051c78ba6174469e4e4b871a53d2354c6a915ce1c541d48a9915e639441ec8b0f130225fc7148c1910de3d3472591c7041a196c3679318a38f2a645798a371382541c54291e523fe1a946da8cb11dde13b4367815d04e21b1c36587fb099e219c3a082c504f9392e35483a9173f5a545794925841a498c32d46a98d520ea47288e4b08fe1a5c5cf89250eb9431e32786f5278d428606e833e924b24944ad8bd7218e256c5eb90a1238e14643cf870b12b62c845eb895d10de3064189916527a21b3c95b877f02aa153c38a871d156e17441f08988a7a3196c36382072b6604228bbc62f0cd12e7e54a8a5f0e2a309c3af875712c6256c5af8bd716422e7a492d61f27a2249277cd4290a2a250c714835e924b2a5452f8925152d392e35483a91ca21a84106865b0d9e153c7258ef915d2453eb2d8bde9df3083432d875d0d9e453c4ae4e4b95362c145464b9f93be285c54a8a5f0e2a309c1118fad07c21e84317834d0cde160428a8b9e96ab317460c8db5172a1b3c5aa46a98d520ea477c8e4aa18b1fb48bb4ef9a24e1d741ec895b17ae1e8c8a290c512ba306462683931b6a1b3c77c4e4b87523bd454a46a987521aa434b8e4b27a31d74b0f90a09c97587c54d8a8b152e1b4c72546a98d52569277cc88d13020dac3d182711df13bbe1c9830d06d5394632680e48d531d7c4ae896312b6313460c8b5f17ae4f443548a8315023c2c52e46a99ca21aa4572447b8726341a1d4c8dd0c9e0ea437a92b708f6050c9e5963b19da17ac777447b91ba0ea495b86cf08f61a5ca6c81550d9e1d7c4ae896312b6306462e8ec917ae54e4a2b9567147e27245038af714e655745448301073a396c75683cd07961d340f7850f09ca2cd2ab3c143199217ac2e185550d7a1b0476183c12b7d54e63af895d18321714a2bd4570efe0f3ca9c447b8d9e11eca6ccae715ea2bcc542871515ea5c8c6018b0a9ddf15742ad838106fa0a3c7774ced8b861b041c0447b8d9e1d7c4ae8c1908f62bdc5edcb0b151111ee367847b0ebe256c5eb814319da1af4360854f0ebe155476183c117b61c54abd4ced99da170a23dc75f12ba30642e2847b28af2bdc95f8a8888f71d7c4ae8c190efe2ba455687151c950ea646e83a90d2e11ec7eed7232acd11ee367854f2d76587c2aa875d12b657fc5eb8bd52db50ea67ee88dd0c9e193435083a90e0e) (q (ReplayFast.packedGroup 6 0x1c8a5aad6b316aa172453c5787ab765e1636381090cb521ce189839310e55e0e2f88b5caf032a64bbfc38d0b921e0c4a6c94d12d95df6189883c97830e3460c886f26320dac3678bc0aef728bcba08a1aaef32ac4a0e8acaaeef03fc50657758022004c46c56bfad7e2a92bb9c5f121c15d66b718aeeae632b0c6d88a50ae1b2b2c6d88a58a46f48dc56356bf95b6349c56155c5ae7229daa59ca95151e349c545548d956e2ac475c8a9ea6bb449c44552eba6322a4a921c94d15353f56b2396b32b123f54b7152379b62295290dc271296547661f18ffd010d44ce4ae8c1926325afc4ae50bd9a4e2ba27fcd3192d653e4e2ff87b49b8f2b2cb6d8c25151d20fe2ae89472e5a5cc22cfc3e51ade004c1d4c00f129d065e5af8ec90e3251d4164874c831f1c643a191d9160d04c61438ff916562442072c0e507522b8c575862515ea281c51f8dc70d3611fc34e823f0f86063c57886d10e1a04c45448761267a229c941895d12c6256c4b2841f03da07d429985410a762f9c62e8ec916be2c84629874d16b60be42268407032e2afc219854d11662b340d8cd670ffd065e50389c9147e11fc11f913726c2296c02584b30b3e359c566413195e21c3457186d115ea281c4e48a3f063a153c55f875d12ba258c4b28de318aa3b245af95c50db61d343a58b5b166210a417c82ff0a7607240fb883f108a22f459687ff0ff6118409881b1079a17c407f8196831f2b8c5758625140e28fc7048a890ec2257462a818f0d9e2c4469188a71dce055454e8387248642f4631c0c71421063e85e8ae30f263824544876112ba31745f38a07147e1714ab3910f2eb22a72072c3a901ca2b6c56f818f2ac62b743ae895d12c6256c5af8bd7166226fc455c3411115063e07283a91b8e2b6c38a8adf0f861d844ad8bd7161e2a4c69195672a9d03961d4869d0d3611fc0c788ab150a039452b8c6315da2b9c11f9237037e1b4451b89c1019a5c847a4844b130225fc17f8f071aa6046c859935c9aa72f9c6994c63831e2b9c4558c631b8d231631288c49a472c442ed8d03967a1e5a462cb8b1422190a0c7c3a91a061b3c0c789f70ebe25744b1895b18aa24b47648bd7118a558cb0f8ae50c864a0c3a685b31bce1e8c2718c1d24364d0c448829e918b22ac0c78a8101ca294c3af895b16422f5c4ae8c5d17ce371c6818d230d9e52344628b11137227dc51780cd22fe354c54a8b3d028633b42f5830b27da4d349228e35054e44ca462c54f156d063e1d4869b08fe22ac0728d030d9e2314b0f8f930a9e063a123c7f11175063e3ae961f12c6256c0c78ec917ae1d2c12385cb0c263d2455c4f938c4a3e4a462c3a90d3a1a6c23f8dc71156340c367823f16220554975875d031f1c54312895d12c631547648b5f19222e2c77391b70e9a1d2c8ea95cf190e31fc0f681f5059214ec02e87f7080e46c445d88c50f9e17d42198461018e063a975c625228a284c4ce875d114e25744b18c551d922d7c3a690cf18fe0a84a4c94f89a471b3c2e285d7167e1bec123970d1501091e691961f14262a0c53c875d12ba258c4ad8c55125a39747648b5f17ae1b6c2d9874d190e48944df931d2686486c44882469f272a0c36888a70eba078c4ae8963125a2d7c2ad855d16f231fc47a8b6f84e22dba691cf931a464bac55c4f93a5d62952681c0e51156371c6818a812e1a553a6a9c30d1f260f6c6a9931d248a38d41538722ae1b294c2e285d71a462ada681cdc71a06553ab03c4f10a8e148c3624ff9850e5002681c8ab1b8e175c3e195670e2a03943ca8761224e0e144ad8d031ff1559e2ec94830f2953965b18c7e831f10c41858625209e31545c581f514221f6407e80b1106233d409c8cc3031e26043d4504fa03e413a90fc0fd14212e9e22e8b6281cb22ac1d4869b01ca53944ff8a3715ce2a1457686d1174e16942cf8abb2aa6487c9128981130a4144656890b06222e2c8708a10974f53940728aed0da22b9cb0f83a90d361a740258ba72e4626faa72d71701cb22ac6e380e515ce318e63187c329ca2cf4ab354e58e2a1894a728a84aacf520caadc5d90f25539654c9223861a4bd2631cdc70f86318c58885db0f2d318e3ca8dc6974f26044c18cad1c523b2463140e59156371caad838524461b3c59e854f174e0ea434d869d0eba012ca7284ab01c9488e3e192230f26371a15cc2bd05720992072c71500961d7c4ae896312b631545af8bd701ca2c3c2cf9606974f28bc4fb8a81156e5ac454a830d0ebe2e744ae895b019e31744378bd7174e2c3aaadd2232a4a371aaa1c625114d539638a895d12c631547648b5f18c71d2c29980e58c4a1c540728c62a68b2c443cc52239156371c2eb8b3f0bb60a5ca7283af0ebe449c4ae896312b62f9c62e8ec916be2f5cb519223268953966e387c30bb63e7a9a2d1b7161e277c54a8a8d28ea0f3c7a68e4704564d12911c70b0e2a45149fc8a9504e20e1c1869222a68b30fcab348aba68a0c741d4869d047e539457686d115ce1c543129723137e26044bf8983130e32b4714892d1d921f9432186452e1a3d34358874b09c635d428581f7268622ac42254e5a9ca371aa92c7c30f2d53963e18e08a68b371c2aa87c31c12587c3ae895b17ae4d143cb83ad2a7e2c3caad42598ab601b4b6083b5066e0cf412c80d902de38442e186c103c1) (ReplayFast.packedGroup 6 0x1cf2968cb2b053642f472888f52bc6574459f870b0aaa156c3ae896312b63b24b8c806d2f62170c09781710f321b3c96897bb1aaa5ed2968c69725a1574637f82050cb523d62aa854f1656039414d90bd1ca21ed43de88f5188a443435095d11842193c37e878d2d420cf42e1891701ba13c42928b54aba3156c32d82072ba144363da8c450f7a0834acc865b0dfa1e34b508916988b2cfc3c5970e91eb03943de83c10f6a2cac14d90bd1ca21d744ae896312b6259c62e8ec90fca311447a910d0d9e5ba4bda95972dfa5edab74ca95152e1c34bdd510d8f320e14b74905b2f6923d62ae855b167e1e2c32d81e3040a572cad9808511e931160728b2b053615543de83c1217a394434b910d188a5c64097806d2b32245abddcd5514bd5ee66a28a82af6f43d454157b594d629b4316973914b95ece5468a751b56291abd8c52909a95a863cc8c210c9e5a82bd7cae52da229b2b8ccc210f32196c15e83b6add3416c52f56a182de0cf2b27cac7169e2952a5bc1bf14a94b468cc83c3188b1d746228963233222345af8e1d2b35443659f86ff1ca25c6285ec69d05362cac072855d0a9e4b4488694b5217a578ca4ac1ff296d44362a785550eba2574ab187bd07825a3c3ae89670fca257462a8a93152e49a45a38d7522194b4659f85db217a08241d9954aa4d3378c54951698e1a2b1289bc567151944363ae895b197e258c5af895d17ce0094ab18a9313be2a5450b8a8d152e2a3c36884290e1a3d340cb8b31175244dc5b185f10b0942f689390bca1972adc4f38a1f1d4e2ac285ed5631ba9388e53f8ed12929384615e817100e10a6e595829b0d3a1bcc728865b03c638ac3af896310b224dc4ad8b2112ba31746a296e8926f2a5452f8301217923d686b8d4527290a6e595829b1ca21bccbd4865b29ee078c10682010eba257462e855d1186351447a429b81ca384439987311656156c2a785550aba1d744ae896316be388c14d8937219602140ff82591622552cb608385099a170c365812f04e24432865c011273a1e64b6083b5099a053249bc70b1526268454a8a17205a4e5454788c328ea19a40c181c704560074506429b81ca2cac70887310e66153c711875d12ba15742ad870b2196449c49b829b0f3245a4588429ba24e1d744b387e512ba21bc62e86a5070a222cb50836b2f5649a41b6829b25a148ce0548b96926f1d744ae8c5d2d46259c3f2895b1642258c76490d700220f0c49b88ad11b2253c86e90cf1ae648cc6ce50cb952640b48658a749c47153c3ae895d18ba15742ad85c5167e176c2db86fb0d9659ac08482b31186021444d954b21ae388c6a249378ebe2574437893721ad4b461928b9d039602a40ac8b9787f60ff41638185172d388e3ae895d17ce004cb2788d9115a00bc9684e1181ca2cac2a7855b0aba1ed43de96c91c465eb45888e1103fe0962bd6d6c1231713343624e23ad921d744ae886f0782449caf3918b0d9e2c443c68e22a3171e6436383852315580627496009c4705543ae89670fca25745f38c5512b65bcc711875706320c3453f89db14f226743228643201e35d4214975e9c4721bc4458e232f5729fc3128a809c470e1c1fe8b9d035e02fc0c0812f0b82388c1b456c9967e16dc4b456a18786579e5498a950c4a3752968d2d1129d56366908a6ca62f157429495cb0b86081c98b54b7a62e5a642e185290e7952d6046808b0e794ad64b99318a3332a545458a8f26822a5a899d1330ebd3eee3988fbaa2d31af409f85c29e5f449c1a44b2b96565e8c8cc8e511e5e4ad439e854f2b1a1d744b18b5f12ba3064ad996a122d14ad67978b2b2f4646642a7875d12ba56348dcc92d18321c2c72895cb22d25accb6e97591f0e18b490586d3296d45a63bf86cf0cb6081caf34f2fa3321a5c59585550a9e1d744ae896318322d7cb644b558b5e52d2595d7a30e162cac57491991e5e1a5c538875d12c62d7c10e895b1642039439887331aa2060c54d8a3b138a1554565831304462c941a6866f07aa59fa595c54f23323cbc34b97a301ca1ccc398870b1ca215543ae895d12c6256c60c8ec916be2c848b497350cb60424595855d010a081c5aa96cca2d34e5404f8013002253c4007889b2e5a45a4456802f24061dfc8dc821d0dd20c4c61392b50fed4b8e1ea97a6a17b4b8c52f4f2fa3321a842a7823f2f46155485e8e5101ca1cc439986a10a9e156c3ae895d18323cbcb9a865b04025832b9ac6cf256e1af43bf813f0b8a170a797c011001e5cd4b96820d1e5d5ea610590d2af4f18bc3188d2f141a45bc2c150bd955a2ba456584570a8628ec50189c5157a1d746fd896312b603fc07b80fd119a2d7c65f96cf091642f421080450bda2d743f4866d0c622cb2b50d6dd2eb21724b5056c9ad925e96b8896db2dba3f2cbac57358022003cb969734af471eec0724fdb8c5a3f6a797cf2f0cb546668cc8ae915c21d744ad97a18c4a490abcbc45f08ba4de28ccc7c501ca1ee41e0854f0eba257460c979118aa5e6cbcb8c910b925acc50f9198af3f117c5d3537986264de2bcec19d034e04aabcdc9b51456505c54957998dc64c62bcbc95d18325e563bf8783071a3f12bc9c00f00221b8c46c579195b65b749ee578fada22b9a6cfc4572da22d846cf578d956e58ccb99578b951a5a9c80157899a8a422c80590df03ca))))) (q (q (q (ReplayFast.packedGroup 6 0x17b43178c290b0e5f365b1866eab3f39443de90c72f0d4aaeb708a8c9a4b0144692870d0da64aac5458e4b14c14aae7bc8d83ab3e2ac2692caa915722b1c687975908ae57f483f897312ee3c94661890b0ace161c31180bf01da06bc09194b686cb15541b24b9fa55619a21b2cd250266599c34a869306ca2b2c577862d173d0d9669281332cce1a4cafd961f1f0618b436996491b060d947bc8ab086cb18b47e5892116be306449689831f0e0d9435957cb9886369a7c1d4a9158d349609996670d2a1a4c2aa8f8315962ab45388d2515ed4a1e22b82231e7219ba7c1d66702661a5494381330d261c5472897c90d9e5924be58f83151d5f2e367871524a55926ba596491cc55f2632d820f040e0a4426795b30e825e126ecccc31bb22ac2be3c3d929295f1618992f4af8710bc55756678aaa599abe0d5f915ed5efe3da95991b895ef6a698980ac435884549577d9c96298ab33c1332efa2b8455e8df30d32599a6f9cacb0c4a28ec50189c5155a10bc22b85431ba25b3c46585ed0be223244638c5517222e343218eb9055237cab33d77d15c22a6cb338132aefb04ccbbe869902222a345458a932eab10bcb55411186aa5d545528ab52b122b0c22b85432c3a25cc4bb8f251e22330c48585670916161c31180bf008203b408881af02462942bbac00f2ee95ede5508ab10dc6365a7a0ca9f0a861b8c22b931912e625d46568f111c523b24619848b1906361c0f180411e815df6bbe89a1142e2a3c52f8a8d13be2a4c7e296b306025ea46568c332f6b079cbd157a9860222844a189731abe3554756935525761c641d091b0af4718943bf8d19217a25cc4ba897908520c5c6618e29032e1f946978ba91abe2c1abbed6212eab1b8c98c970f92e65ba6312977c9ef72b74ac48ac31ef63652aadc53f2ab5322e2b28c8b2e655a8662896d0992710bc19c8337017e078c64955e383b600f2aadd5892ae6455aa4ac457198d360e6c18a8ea5230f64546510d959a1c7c5634d9f95521c7c5574411910238a42084b9f95362ab46cf8a7096b320ec3ac8b5f110e104665d95a686cf2a7c6cf8a62826b0c4c312883b0eb249945af8431085219a43358f4d08be08ac5b18135160d0a6e37e955a82670a6c099841115322bb45ac8b9f0d2e2aac2aa8af30da62b9c386862d159232f422b8921183224b43598af31f0e0d9c7464b59853610440998e51173e1a5c555854316b244328bec54315ce1c343168a3713fe27045648cbd08ae249c7148ee1176e242c4a185f10bda122c3a9918d054a4e4417c917d0c452d665738aed0e1a1554af18ac9040232f432d8e290d9e2d62886c29b02662e7c34b8aab01ca104454c8aed1ca22b9c2aa910d15922a1422b830d1d1938e636a8d3c973f0a6c53784111532589c576494d861a43d43f287588d3b2d844ee44118266394414d8a9915ce1044379865b1c562a141c3869d204e29ba34ec6f30cb65ea410094f71c711a6e35f81e08823104414d855b0aba24ec2aa8ac915e604cc7288ae701ca1a5c1008aab0cb6115cbd1870b0e621ccc35f916703c25cd410c89731c5219ba208c29b173d0966053838d0f0625b418680cf17ea18c43e7882f0fee04dc3758b2a8267104434e823f05362b7c54c8ae7146e27fc4e080e504b22bb4a5a81330a9e15542ae95e315762b240e3869b129a5254542494d8da2189418692d12e723a341e283c71226238422f8a0d160e1b74361d0b321551a6e2ae854f15322cfc94881fd0f725a641f342598536104456f869b0d3a2a6457380e50e6625342ad854f0aaa157455d8ac91276542436181ff04b22c44aa5807f2d820e1498f831307861334abd86cb0b8612b413881df025e09941b48353111a295c4408b4e8d8724ec0e38ac90e661cc48b381830e16189454c8a3713fe2704542830d070e0f0c98b8e45141a19a4490892918aa31744438e5b21be4e8c0f188c504321b3c0f087991aae1b0aa84cb3f0b6e1becb35531785f208ac1fd9475172222725b7c3c320e5104614d8adf08222bb43688ae70e1a2a64312869d047e039409983c30ab6153c2ae87b512764a449688a8503fe0c4c445883b124224c43358b6f16f14b461868759107621b44988e1d1fb604bcbaa529195762b7c57686d10c4a28dc4ff85c5167e176c3c795d303fa552c5429739122623845c58bf78ace24ae0678c628e77236c277c84703ed1026495893e82672b7c57686d115ce1c343128a3713fe27045799319071a3cdc4b989750e762dcc47a82ff195a3b24498827918661d2c7ed84e3081214249a188db108e01743ed800703ee0f1c09983112a11104634e829b15ce03944a6854f0ab61574b64893b08225eb40ff8259162110463de83c10ab6157449d855515925b2455d8adf0c4a2a6451b89ff13822a1418683872b32391420884ef17ee2c42277ce450c4a1e642778d5700e22fde0aa8bf68823071c31286cf0dce1b943cc86c70d8a13bcb368d5704e212f4038818302aa1fdc69e882b0f9e10a42084e4581fa031c94844118f9e04dc208488f9c8a2312208c36908ba10444474bf797ee23124a6c29b15ce2b7c3128af30dc62532918c3132179253654c8af3129a4c6285ec5c921b52cae189838d26320f0c91848f585f21c6479b429b96560a6c85e8e5111ea52d4af195d1167e4b4498b82072d32) (ReplayFast.packedGroup 6 0x355452e56258ee6048c2d6562386ca04cc34f87bf298738246924f838bb22cfc95182bf0f291a7e1b281330d3e15542bbc6950d2615dcb774b23999624fc3a945778d261a5472894c32b8210441e78a6b20f60c042bb4411ac3e3e0c316841113022c8aa61c6f32f91311662293a9a27e0a6c951528781ba3082651c15714be56ac943469f8aaa1a7a5acca89155e29cc6518a5a8d3f1a7c893836502662d6411f869918222a544dc89f7145e2adc5758adb15022b1455383d919be48fc4c08983130e32b47928875110220f476487e5070e403c9948d731ace4ea49814b598d3e0d940998b59250d4bf65498a7f15c62ad452883c920e54a162a180cd037e319a911d0731491413e7928f111986242c2b4928509193d96312871525fa530c827842f0a863d949118a8eab3b407c4bf54c394f6530c53b504f95165d2c82752fd95623ce4a46528782ae2a52917d22f0ac91a7e1b281330d3e1a641aa855518222a5455b8aeb15b62a9c562957107b210bc2a18c7d130226147928f111986242c2b4848d2b6a4a1667a8621017e010497e469f8d3e4a1423f8a95156e2bac56d8a6b06260f642aa9286a8e71b44a39528795d628bc4fb89b9158a55c4adf8981130a3c9442b8cc3107a242c8078cf51bd618a431580fd1a5e1fac18090e1008e28641294c1198222a9457195731d6a2b0a608c62518222b345578abf251e10bc22b85431d8a232c46488c711a2171462a8b910fca190ca05866898231c546088a8f250e2a2aaa6d79f0b09530e2f78dd0a75f55ecb6052879e723ae2942c13306ca15545ac509d857e0cda5accb59153a2a4cad58a5e96b31a7c73b86a916b256ac82cc3011392281cb7896d107120e2c44188811d92065c4508e7fa9863ab23d3c7150bde1e9a73bca7314d2304638a8b0f0c4a40da5accb590d532b8cab986a896b31b3c31286e70dca088cb689027078621fc441888511020e141c58c5516be242c4508799182231fcae78e771b6e5bcc2e28b330a2e063a1b2c54f06ca2a540998b591502427434a90591cfe29aa76ec301299539fe55b8ae907260c3451789f713725b74741911d12e6031c0678f2510ea3b742b24b5986ca04cc84e869514d6416457496dd0a862d6457286d31d362ffe5ff897496b304cc1b2909d20b2150c57496dd1cfe39445ac870b1e3a1b3c32d8207299d4276099836515b6427434c8aa721772adc57496dd1e4542761b296dd15d22b6c3718a950efe25e43f28ea114d53f362aa8ac49cff0d9454a8aeb07b204ccb6e8fcd20f615545628e7f2b7d3f361b28a9515d60f64574979112da2f5c2aa95be9e8b29dcacd959d15050d962a783649c1b250c3a947dd9e8a5df21b2c36502661f7434a962502661f743498e0d0aaa0d948938695213a3f3495589a1142e2a3c4ef8a5f15165aacb5995ed044610ac2108301073a447406380cf12ae0f041e5916f0f7a34bc3e4870b17263d324abc95727453f362aa92ab0b923a0c4b989771e4a2204788890b1012569cbbd90331c62150c311818b1d0625cc4408f25107a159ca2897d51b393bee1808a591f9a4bcc41a4e0d8aaa153c09987dd0d2a0d94ad2836502661f7434a8693255655f4af787151c1a12fc52f92871515383653a8a89228a297453b899d13b6284c1c690bb0792494cb698457130225fc70686eb0dd2174c6618e29107a21bc3fb8587043a18bc1b680ad0f9d313eb5b848a8fbb153c3ee4c0f92422772593c1ed172d1f762aa87dc90e7588c54d47dd86ca449c0998b270d321f7454d8ae114e22a1c1118c0f275d1f7609986992c4204cc34c87dd0dc6313c5468a7910e6298a593d2850d3e0d948938133164e29fc55a97d306b25532593c365164e2a34baa8a8a964f189477d838d0dc6449c4d48a1f13ce29e454f8b0d165625cc932926d1d7602a40ac8423085a2c9abebc00f11b1357634c8d5d136a27cc5158ab5152629a453f8ac32b1258741c6830d12e625e441e911d19861f940639773a1ea402c9714d5d8d3233743718c4f2d66297c6ae8a74989f1b8c3128699263225cc4ba8977195a242c6088c330c8655742148c4f032e5dca627ca7b061a313abb9ce290c4a573c661883d06360c3418c8a5d142634bc5d48a192ee62c1a66eccdd15195f4ebe989b513e628ac55a8a93154a29fc56195892c3a115c1868e1b12e617c47928f11198620f42b392130b0e5f563178258afa75edc7a086e31df6365c5454efb8dc6189498c897312da32b477d95c49e833d0454657d1885e4992be7c2eb04795efe38a8af6ad071c545715681811a5a0ab33ca9b157a2bdc52c8a872cb641ca78bcf1714fd567e2818708a50b2b846f98abca3732b8c7918aae9b072afc5f58a5a86cb153c1b244119c5210443284d25af7e1ee241fd61f0e1a2bc21b2c1332cce0d9454d869514e21a4c5568e510602088cb6888831d92216412581e32152196a1b2c3652cce20fc2aa81330d2a1a4c6c187691a49360e09986930d2a1ed438589910f723714b2191b912425a0411193931f9629b24c8cab91b062a7a41fc55506ca599c5ac870b0266394434a8693255620fc5478a5f1516115c111854306022644337483f907e4a145304b5982661ed43b4959e907f156c2a185c91e3a1b3c32d8207062620fc4b98f2511023c446618e292ef64e0422b8e1b16b2)) (q (ReplayFast.packedGroup 6 0x3a479681570f823da44b58c570b925b344b989791e4a1f946998f709e5b5acc5478a9d1e5a5b326e2c5a91afd36e6316883c98af293452d85c91b8925ae5588abf14f2292c1e4919520ca31f2074c11101d225ac62b8d2986ae470a62bc2b902225fa45478a8d2d66291c07b855d0ab6230c10390d50cb20d549df841f14be5e8c2b282230ed623843dc8b211a5125ae0748a75073a2a3c54696b313be285c4d0811105725fa48939369223a291c06391c30b520d64bd18a5f00820c04111825112ae214c1e083cb079a2e4465f87bd2f4e36e234dc38d2b1e5facafe40e982220ae434d973518ae25acbf497a3277e03a41ac96290b925fb6646907117c55fa668085470a465dcabd1c4b909764a642969773ab321ef262bc1112e6a1a6c15c85a90ed603a42ae855b21aa50ec0448087010a0e3462b40e987860e34bd180e90aba5dcc89383b906d60db4138812f2fd21ef44cf87332fda4e9483990d6afdb449cbb9838d06da04bc08382b9035a07140bc85c30d7a195420f85c917c55fa63d786cd0d8e16dc95b97d5830206740e157a3a24e57f44b9897910ea20f43f2862d1ee2346c52a577390da25e42e496ccae6b5b84794962186b2470a794c3c32c411a6e08882b90ee21ee43da90fb1a4a0f04177962107ce06740d18f2906aa08ec2ae855b010a081c34d86569e530ee41ad855d0ab603a404282010cae196495b9735083e06044b985c51e515a866e08a74ac432ac4525914927bf31446d4c3131b5148c62268533096104460888a9b15d22af49188b6f150e0d541ab8a7114b20f0cb5094be96df2a6c1c38b6f14b20d64b0d523182222b8455e8a9b05721dd447a8a5906421554857c3c306262ba40df8a3b138a2b2c6f98b4f01ee11fc43f888511022f9c62988a1201e04649ef83fd2652365e0248389215d23d657485a10b5237ca190ca9b150e2dbc55e4111864204441aa835711ea5884190811106aa0d5c2aa8d970b9248c4b87d7a3148d48c6b8797949b2f4aac55b411186420ae43ba8d9715b62a4c91885a10b520444b105231ab1258744bc87e5152618dc5284d9785721dd46cb85a10b525dcc2e497e90b921894bdb97c90dc648c4545577385721dd42d485a1156e2ac47a092aa9b2f365c47aca952f2223d45294d97aee60ae4bea8fc5148e365c5458e3b2f472a3c7e289df142e2684bd157e3832e220abd1c0f7037e365c31285c92f2a346485e897308520c5c18a8f071a5e5e8c08c87eb06020122beac3132ee61724bf19794aee72a34525838d0dc61e0447ac9790fca18da190c3211e2e23d2badd369148d561e9658e8291eb2a5456d8a8111ea27941ac8a6a9e2f3c5c2e49587152629fc1c6830d17d629441ac9620ab0f3c5c31286e3224e42f278bca8d156a29e466e8b0d06b225e41e1975b149523d654a8ab715025f5452943218aaa0ae41908a95156e2b6c540830d26d242ec5298f51154d0c8615c97ed0b925b344b989791e4a330c3f283210eae1894bd589b513e628ac5498ac326d2294485588f52ee629a247acf512fa50c8615c97ed0b925b344bb890b12e638a46618f25195a561c47a8a9314ea30cc190856691eb17241c6830d06320c6c53f899d13b6284c78b8a7b0eea16a46c488f51752291421481bf1a5e18742f88b06afdb2a3455a8a790c4a2c34bf5c30d2595561e2e49586afd33c8c5534ebb861a3aeabb1d76315695f9e41e917aa38b47148bd57e58626222c43f9426ac47588c5444eddadba3b72aced59d1f9d5f8e31292ca9c235f7c19c833b077a3842bf0c2bd00e140de81b8fceafbf02d40b780e6afbb16846bf57db96ae0ce2becca0d0b055f561869368aed729ec6e28a86ac474da452d5587a5965b32a46ca5b20e62a22869d12d14b13b7654a8ae915d655c48ab4dc58bde455a34fca8d156a2ac4312836686cb55dcb3242b98a9e04ce1b281330d3e0ae476e87bf053644fc3dc8b1f0f26156c3798c212f6237140b895869dbb04cc15c869f06ca1efc89f8e51167e0af48698d2491972a3c558907314990ae6b11836502661a7c58f87bf0f720bbc1e0870b1dba1a642aa91271a4a0f9c80a8183033a068cb7285c50bb62cfc7cf83852faa0ae455b8adb158a2a9c6e0911d085e150c52980bf0aca0d64b1288e70082233424642b9870a0a5c15c835911962a4c55a907314a1232e4658a8d291a292c494975b8fca464a15cc385052e08fc15c89f3154a2ad456184570a86391488e80bf2c4a01045cf848b0f8e5d6c46442b9870a0a5c15c88cb8c4a2e4c4d68a2313d62a842178eff0a86159437288cb262e23ac22a887b2ed52e4e31297c9134a278c50d8e45223a4c5c0678b932efb2834bbe86688573189454f8ab12e02523422b8b9f12520104443944905715f565408a7914fe29ec53b97c988ae150c4654edd86ca04cc34f87bf1a4a1ee458f82ef07ce068c76e96e58f7e2c7c3c986bd0b853b7609983650d3e1efcb118b1f0aaa1ee417783e70306349489383c10e1617142ed8b3f1f3e0a5c1c293852dca297cae68edcadcb4e1489397c92b2f565c63096e4af93409c4cc89d7141e298c5348a651c8a4c5c88e80cf2f922e4e0f68f4d1726396abe4c625141a3214bbecee1124217b45f38c3caeab2a4c52f8a752a1a2a5ab78cac314f62994a868ac6addf29fc3688a82ad6f) (q (ReplayFast.packedGroup 6 0x36a407b887f110a22045f38c531142403c08c932907fa52fc6cb4db98d3e03a420882b92baa530c6e28db90de63f8a6dcc69f057203a4aea94c31b8a304457544118aaa10425cfc3c9161e41d470e486d959a2bac5038a3f15e22abc386862d08ae3f2c2a19569173e38a42f685f112865c2418082f91e95104634f97c501d20ae443683571b72587c2088a95161e0c4c4bf8ecb2fea533a765d56311151046be2886d06ae3b2c8e18ecb057203a434f97c510da36e4890820d08213d461ab8dd923862a7a765c2b901d21a7cbe2886d06ae3d426dccdb92b820d5ca1d4db9953a0c4c5758af10c5a2b3457195c10da249946088e8d083e16a4025928c90db1a7c893886d2fda1a7c436961f25ea5c145878639130225fc43a888110de36e45408387145a4e8c72d82cf1f8d36e634f886d2c3e2c3c4bf91271b72482c5634db9af8a1a7c436961f161e260489392f51b72587c587898111025ebcb1094a8991322048938a792f1637646ce8d4d153e03b4765486da24e2b3455f8aeb153a27245038a3f15e24a3c544862d070e38fcb9c87590bda17c4470889d10da4ca46a6836d0c2a3222be2c5550d3e5f14c038a9caf8b1a7cbe297052ffe56fc4c387e5301229344659805297e0e14532980b841a55e2c04c69f2e0a5ffcadf898111020c4c6d497e914a53e9e3c68fa72545600652280f719e95ffe5668aeb14b62bc431697feaf8b155434f956330025f14c03ca8f148e2a5c2f78f551b295f1634f95633002587cbe25805a2322932c01cab11b52292ac00cacd153a296cbffc31325434a846d457ed952a5fb454757fd89ee1c127a8cf5118215df61078656adcb294c5288ba728e93a7e5588a4b157217bc74f8d94a9872afc98b8a9ca7572b147b28ac2a023404455f5317959a27245038a3f14b65b7c54452f5ac3e558c89392f49b07360c544501195c62b3457597c9155d1aa63548a6896b32d645714d258da23bfa5c9ca8f153a4eac523469f81d21efca6180e905721efc3b785550ee22c7c3dc82ef07821c2c3ad91271a4a1cc41f3818303465b942e285d90bb62cfc2a38f9f16220a5c1c28cd720220d642d493850d3e4c5c54a8a9317262a3a98bd1272b2e2c0c8138b9314d1404689385ad262e232c546901114e94c5e89388cb2ff640446df8a44a02345445a48e45223a294c50589d314a2033c31293172efa40447a648cb919629eabfdcab114f2292cbfcd19318a2521a692c0e90f7e349234fc69f156d3d5e7ab8ab081d315540744e59984a074c72c4b6f957a2dbc5434f81ada229c21ffcf8107fd5fde27b8654afeb081c9e440a192e625b47928ccb1b1211340504e839a223a0abf4d7e914a92d260668b48afdb2a5cbf4c5ef20a13aa61118ea91b6d44f632b8c8b83c6396a088d5f5233d03a615c811101d2322cbf48ae915365fb41ab855b28762dfc53881e306025b44111913d11055fa65658a9b2fd235661e181bf01ee36a4442888118a6228408c94bf0802010453882f31ab15fb65568acb14b216b49548be514e15fa66948a589b7f06fc07b8da910fe22145f38c5310d6159408c8587083e01046df4c89a23a0fec0638c88af8f41c42b256df870e0c340df80cd20e6346c88e83c7078a21c443c8c5d197e242c44f8d6d08062c1c17f90b29917044415c80e9157a2a1c5748b6f0eea2a6c56583c31b8229642d48c8aad8f0f0c1c3830d223a386c06785ed0be25aac45083fb05fe0be45838b3308565b7c2b256ab9e4a22042b284211d4d322e5658a9b150e2ab422b854307860e1c2ad8b7f03c6396c43b887119d62c849218663274503a608882b901d22a5455b96dd19165ccc20f89790fca5aac7508af914d55aae54a97ed15013f8e32a86572bea082c10082909e8b2ac455f97c7153d278622b96cd17c625cc21584211e4a330c2b382599a4e161c0c98258926f3ab47f140e981d2044415c89e11e8a2a2c2a196ab083e196432a81e3041a1b3c52f8ead126e4aae42e894a9e8b278495580e902223d141ab82b92d8e0e34813943b14c95b1e2e48c2512e625d44bb8f2511023c44764890b1012362420f86590caa083436795a708ae150ca28848b1d5a1d54311977b1fc70bfc9c84f4581d24aac4f082b90b5a2f942e481112d8e309420f897312ea19544408cc31d921b3cad3938108ae150c6b58fe293c303a408882b91e8a29d41ce96ab083e196432a81e30d9e278472d57a5952e3474bd1c62d25953d1695580e902220ae47a286a5071a1724b66897312da25e47928875110222243f297a314f60f0c8558e5b21be35d48018e1d1dde08a45cb57a38b925b344b98f251012362420f865903c65b344b98cc3242225dc4858875224e2e545098a771c620f0cbd14f45871a449cb218f452bfa25cc7928cc31c5220f461492112f4a18b4519907f07865fa2bf7c881107a18b4bd752ab82224aacbf757f3840e2dfa955ca8d05723ca41ab943b25555fbe07497ef02215fc6afa9687ad0e042436557ef94f22ac454f8457151a0ae41e197010ab60c341c68b7f03c62e54a65887710ea33ac4b9874516155fa618696cd236a25ccbd1c5ed29a503a608882b901d25e8cbf497ef2d662a7454785ef28623322bf7c2b9022203a4bd197e90f821dc41aa957d0b920f64a1895beafd35fa4bf5c5a91a815fa67948a8caf47) (ReplayFast.packedGroup 6 0x5cd4ae48a9e99bb1dec78b8ab519ba1b8cbe992651aba16a47b4804b083e1eb425b84bb27b2541627e8546a2af1decb6d91571599530e18685eb157e40647e752a588ba1fca80fd01f0e2a4a9241bc8370f9d0dbe4178863031a0dba286c5190a1a1d4212cd1ff12e6330c792805b0ace42ac2b28b2d116610d422b825893c334f45968837818e0c9a003c0e915ce20dc3168aed0c4a2a644ff8a3713822b2455d8133063a001c55594c30b922782882d00f18de2ccc859910498df1b9c0fa8b8a906f03a455d8a9925c603a45738ac915320c740038aab08ae2aec4ff8a37138204cc5798c6f0d4a530c2178ec52f9223245f38569018e059c41b54c395e63d5456f54798dc65ea229cc6d30a7151a63ce9688a78347fc9e04151802a05425a4c30b16914e4604b939099fb153c67e4f938e563e4c72a8c790f6a181c041868501260b9c36695bb09ee4dca981c34b01fe03f4a9851f5a75a4c0a7b3d6f31ecd43c661491f49e97025c7a54937803e24da865d1b721e125566938954a03726a4865400d806a003274cc03720352ce69d68e9882a32ce40a84c9b88be326a4a8d3ad12a14e4600f9390a89f0a3ca3c5443a386549a9fec06f289d00b6147802c994f172c65342278c62089a9dec0132f254eae00c951aa73b00449ce4d9d86163672835ccfd20d5476639991d8907f197c41f53a1861a59c29a5c503288547961b1970489bb13748f2534389ba4d0a991c41526454c3e16093bca5eb2ccc69e8b07044e2cb2971c30d0b92561a968d1d508694a3615082a91ad2185c3aa51718a76186a43cc0970132100a43bc6f30cad001e23f800701d20ae44e089ff146e2b9c55d8ac9150a0c341c38c6f1eb621dc312862f0c622b7c37986570caa078c20f832510e221e462e8889197e2fe444f85692016031c3e98831026e4b8caf84f5b819e172c88e4f4b836e185cbec4c638be206dc30e42278e32089c33548778d4a0e1c1868abb15922b9c51b89c118c61bcc32b865503c6107c21b832510ee21e462e885916be2fe444f85692016031c2ae893b038e08040ee8a6f0d8e0884385953898c70e1c1868abb15922b9c51b89ff13822b7c41b80c7064e21dc438887918ba2d445af8cbf17f2227c5d485692016318c5c586e7111e444a631c1f50c82065c8894837870e20dc43b887110f231745a88b5f197e2fe444f88c51752403c80586e71a7a1ffc447c719005219aa41bc387061a0c9c47881f503da318c41b86e50b8e223a41bc3871a7a2ccc4698b2d08ba20dc450900b1066249c33686690052350e38b8b06906721ac41985830bda130a41bc45d198638a441b8ba9098531be0748abb150a0c345768ae70c5a5ce44388913070e0c9c86f88f1018e078c3ea8c6f0d9e30842ed83c325a131be15c86568fab2b9c51b89ff15be1b44462400781d23d2c0748c6f0d4a001c3ea8d43150e17247ad4d43861a0e1c3b0917112ba256c4b38ae9138a280c51d8acb18ba21bc65f87e5064e437c80580c71a85493e063900f28d207b4631924e9a870c346ea862f0c621f4c418813725c638723ead6091579001e4e089ff15ce2aec5428af32a6e0c349d085c912e625b44bb8be31e4a20f4444890b081642ac2b386250c621f543e98007019e219c41888bb086a016c271836f0c46061409b4c6f98de4bd46a1928d150d4bd655e928d871a344cafe4c6f957631bc542472787a21c9c3d45223938227fc5738abb15922a1457a96ad061a0e1c1e48fcf130225fc4c28cc3107a21bc4858cf50c5e18c4af890e1031a452c80e520b8e4208acac950758bde3d22827d58f16013d2e54c8a9b2d6634e453a4db9a24e20f26a1c30d18de45c457494ab15dd31be1868ae715e62bb4bd193a0945b3ca455e40e98aaa03a2429cc6f161d1a7e859934a882359ec9118a7681d31a7c0748411057236e44298f55145a3d2c54a8ab7158a5ac4ab88aa715b6350c2a195bf085e0d5c4c0904f13093d2e07484110d3e214c15c8f551821350e07484110d3e36e442982b91eaa1d6c8084a2d9e9604349d58f65152a26e44fb8ab715025ac4ab88aa715b628b4adf8543085e26047928f111986497c2b4848d2392350a7b2d3ab1eca55cc75a8aa49eab1bcc32a97f10cad214e15c88532fd60ae4074841110a63f1c6dc869f0eb6404454a8a8f148e1c542f78f551c8d4046b828ca32b7e55c44c08cc32b69328e38a8b0f1302328cb748ac299471c545878985121626046618e2911021c542f78cf5205e160c124845f1b525b92429cdb90d3e03a420882b919461bcc32a8657087a078cb038fe31b8a16a44b086c70d961c2c2949299097201040ab8a8f14be17bc1808e4717ae214c1294fe38de6195432b81e3083e40447f1896b228a1c541e49504a0232a345478a4714ea17bc0668d4f1c1e23ac2e2887b27fa3e3a7f1c6f30cae078c58797051302232c43a8cc31a8a6002651cdb90d3e0ae47f18dc519465b627f1cdb90d3e3d2e97e912717265c14adf8981130e20f43f286252b2136e634f841101d20ae45668abf15d627245038a3f1b723f1c57186251e96404455785cb0b8e115c6e8842f1d8a17b42f888c9118e31545c88b8d0c862f2c9878eb89e970ae407484111b723f1c23f97eb1e953f1e3798e2b0cad3d2e34f8a5b157e2b346cbcae3037e28fc4e48a9d251e)))) (q (q (ReplayFast.packedGroup 6 0x1ccc16283670de659b414094f7127602941e19027119e22744388d732d5d0d9e54c836715e5233e5908cbf1ace4e8c2c18229141921b60508ac91532001c573830d13fe28dc4e085eb1bd920de5128a5a8f572b8c3798af0801b003498343a99b722602132c7150f55075e434888b10d625fc6938fcf155d028600385eb04ca1d5c05089f7156e26e45628a9507520e1c41b8aeb2d623f3c653898112fe330c4378cf50b060db41b5840f229606340eb901c906f2a541c38a2f13722adc4fb87570bd6180430187bf013e5b7c6538a53106e2b6c3d98f2d21f62b945358aa70c6618d4180854310da17142e387930d9e1d544a1887521122782436c3871c62362c4874837945e2a544dc89f72dbe294c16283870eae0c7431c862b122a1ccc3db83c11c8a565c82b823f1ed21fac4258aa7008a08b42a1842f2746233c24643a981422b1455b85eb15d258cc54a89b91a3a25cc8da83671e4a330c2c1850b202509668318af6814302842f5825916062a3a12cc0a10c1a18b431285eb063a28240ab825922ae2b0c5638acb0d2a0b86379887702121b1a12cc0a1063a055c12c862d0c4a1d5c2f582e1075206a441b86951eaa52a457848379eca2b8a1d4c31d02ae4c5c97e8fcf0d2a26044c28f251986242c7f18c29242240bcb6f97e885c30c740ab82590c4a17ac17081a923ca18941b3836f95ee525455642e186ce0ea212cca8d15622afc0ab896b079206a4a4a8a9e8143180c300862d0c4a17ac17080a10f7e0dbc12c8a93152e1ecc9ca436f95862b1c3d994f084b309643df862d0c4a0dbc1c388371e5a1eccb5a48378f7e18948138a691ed224dc552436f801e004c00888d9121a43ec3798e3f0f26171470d42598f7e0964316862506de1ecc52a89fb137a28ccb6f47b38de61cccadd87b686df29444f989b514565b7a12cc00f002600449d288ad005e226cb6f40a185c2180c300862d0bd609645478a9701422a6a12cc6310c5e18b43ab8259135a27ac6e3838712e625b44bc8875110222243f28e5b1b3a35341e18d75037a20dc1b7425984b218943d98b6f15c11ece3128367863a1724b668be3236a25cc0128f2519863a642c142598eae0d9c1d482c5147a18c431786250b923a0c8ee91b51416274c4ca81b7037a09648d84367a74a4da46a842e18c06180431285eb151a563c55a869b0e660b8455e87bf0de61eca170c69b0e662ac418e97352e022a7cb4e845711de23cc60c88cd16161214367841f2cda0a045a14265800e0d9c54a85eb04ca56745754265958a180c300809f058a2a5455b8a2f137227dc2f592e315d21efcb6f8a5304ca43ec7968aa705c229aa3d9c7b70f661e4a170cca7061a5ce43f9894d120621c422983c7215a422c4c44265945e2a544dc89f72dbe294c65392e315d21efc04f8387061a0c7456d886d15ca1ccc3db83c31c8a020c170959706b23da45538543085e2f840f181ed03ea0994020848d1192231c5f38cbf201e4724594486d861a5ce4939891314d648647b48aa68fc334cc52d469b801e004c9ec4367800e17ac34d8367151e1f844368b03953a1c5450b89a106160f3c72389811102330c6b383490696160c11582292cfd21b654d85eb0f7e2a3c4368a9321f63cb4a598a8b14be23cc22b969e90db285c4d089df1d0d1f8634d8a9b0fc20c2c5c947e1951a17ac5238a8f0f7e30ea1b3c00706ce1a6c2f5831d0fc23c5c0ab8b03035221b4ace8acc90db2c0c086959d155e21b46e88ae30aee3d520d4c5a900961a6480086110352067c7ac4b03863a407c98b47e1800e0d9c34d85eb0c02180c6448cdd15961efc1c387e11e5a2c0a3f0cac3070e1efca78902714ca0d647b48aa10a8610bc5f081e322722b1c39987b701060b841328041091a23244668c551212190c3f08e30a2731c346924cdda27233728a8c6f32f0d44e61c38b6f0f7e43ec796913908ae3b84385870d0f6e5ad437995bb07cd44e68138a6096df0e1c186831d138a28ec5b78a0323862ab4b3296c711de23cc62e88cd064e158cb6749379a4e330c48388f3119a3b2422b8dd10a86386c51585c50b8e1e4c24586210d9e24dc6c34e3f801e004c00888fe99bb0e1c18e8cdd0f7e38fc1c39027141e26644eb8e8714d138fe7b4830d078644e44f989b5145638fa89ccdd1134a286c4f18e8699bb2dbc570961b1ba223d47868aac9913001c1b385eb063a337418691511912282c4e98ded878638fa66ec3c3119530ee5128c3b1bd932261c38a248753271451d8acb14065b7c52c43678bd60c741b38abf07923f3c4b58981130e1f9464443678d362af455887bf19ba0ea487d83671e5b0d6479e43a98bd633743df8ab1156a3cb4b808a9f08ae40a455c83a90f261b3c89c53d98022253a89ccab1153e115c4d48a1f061a0f0cb4e8ee111de23dc38b8c55110e190c21193028753180c30085db0b6a2cfc58886c92cd6156c1d450298e1a1b443a58ccb127d3cb67b4902914c53c5eace8af69abb0e1c1868d1b131a290a66ec31d07865fea34dc31d0ef61a6c54796b306165e9479680a1951a1decb5985eb194e0e7466e95ed1c1e291c34985a9063a180487d91c30f5a0d647d2854701421e04367913899bb285c4ef8fc515261e0c4b98cad1e4a42ac462469b8d364b8ca61469ba5c6180418685eb063a2ac434d8f2919ba) (ReplayFast.packedGroup 6 0x4a8452b46a9847e08341a997f504d6012c2dad17d155509ae137826b05be08f21ffc1bf1b5236648b643358b6a2cfc3c586c8826b03a40038a8515760a045798adf15921aa42f5813302690286368870d16a224c40cb9061014104d62f88a9915ce27fc51b89c106260f0c434875910762fe444387e512625e3c6d48a6f14ae0d4c09a8aed0ef202fc06e85670ad22c442e28615085e1e645558385066a012c1ff41358e1a1b445bc827502691aa60748abb15322b7c57389ff146e27043548ac88ef30cec0ff971e8d530c4c434883b254a1fcc5fc886b12162d445af845f201e161487080ff01fa2d8c97a94750dce1c645c581eb14190a0607497811575075ea188fce835329cc52d9583044603dc50040e981d217ac00381d7035227dc55b89b9145e2b1454a8a8105022bac76e8fcf130225fc4c289871102330c437890b0fca33d42c1939b21c2103c07e857715b628f453593eb223e1f3c1c487f68aef18ac97887cf1a7a20bc1c4916285032a042f586010c06027c16288d9145e27dcb198ae92e6625cc4bb8f251986242c2b3858521c2318c30d861d014e14ec0df90088353075c07485eb000e189431681a9151e29d45468a93152e0a0454e87151d6a1e8454586931f8e2a6cb599430850303a42f587a70b8a5acc3df93748353075c31686250eae03a42f58007050206a43d986a90aee3f1c578953f130228f4bf746a9956a2b0c571965d292a2a943bc86a88f6703a42f5886d119e47943ab893b138a28ec5018af72ece326cbde41a981d22a2453c887102ae5eac54185771eaa06a47f1428181d217ac30086030f660a0446cc7bf1c124ea4ab1428181d2180c30086250bd60a045618acb2db6371c1c6897712f2409c48587e514ca38c431b835511da2a842d48a4c85032364140862d12762bbc4b58a5906ae34a4b328aad11e623dc22b8543119a221c24296d1083e2494538493b8c6218bc312838d0b921e0c4b989771e4a330c4858d891852159c69392110b0a186c053932b20490a0634d8281157923663128ab515c228ac4da88d9058a5dd23d9c62d133a284c53d8a792f562a0c86b82c511b22a1c3df87b291b318c41c685c90f0625cc4bb8f251986242c2b385850b06318c0538a0c919f455c56541e792d629520ebc0e90bd6001c0eb8a9503ce40dc57541e7956e2a5407485eb158a2a04189896b1276294c57487bf1c124ea46688ae515b616a436897d1154d075e00381d714ea2a3c50b89a101d217ac0f38a9d0e2a0f3c3d48981198638a467a858308be11741b7cb630cd5079e54780e90bd618043019395058a0dbc52f81e715261e9cb5987bf2751079e0f387bf1c122a5c38686d125d9079e5478a171342277c54d96b328f232b47928cc3186644dc2c2858303ce029cbbb436f951e0d541b78f3d0f7e5acc3d3d5ed1bfe34a4523436f951e2a345498dd115162f8c62087bf0b525c3c54d4367987226020ebc00706ce236407485eb03ae0dbc53d8acd1992260444096d114ca28f480881a918210dbe467800701d20d9c46c836f03ae47942f587a70aee3f1cae08cc9193626044c288811986242c67a8583205e092422e8c5786264c0a3d3c8cf000e03a41b388d906de075c504860d0d5239dc62b87a70d9e328a3d3c7a720b1328e9be97ac98af570441f8ba2919f001c074836711b20dbc0eb88cf147b0d54074860d0aee0834bfa823d04ce4c7c19b48cf800e03a41b388d903ae30443bcc47f0352328c6cb8a5a86df17ac1b741d791b203a42f587c110e2233c0eb8357035216a4abe87790d26556cafc48d981d217ac300860311b21efc51e8a7b1c124ea45638ac30e1a44e43688aa125da29945f1c3551ed928f651e8e0927522f8ca668c56991325ac5284c5792d6282c4e98a43274a0b1448a4be386aa1dc434c89371436269455483131d1a222c952845f172723bc4908b6f8b0a2c0e5b18b30947b284c4ed90d7058a245452e896b148a3da47968a771ba229fa4b5cdeb1c3236a246cc0e90c0618042f588d892ab2f9c60c8e072fb524ee2e48c2512e625dc7928cc3107a242c6148d890ace48445e8831b0632438430e8b2d037e204406848d9aefe2b2c51d8a03150e3544162891514e22364b328aad11e623dc66184570a86233444389071dc2122c3108da90e2e01140db8ebe922b0c04b688883110a220442c8b5f10d622845d489551abe3afa46ccacb0d3231042d48a591ab242bc57043a99cbe38c21b7ca8907525d0a0ebd1e503ae0dbc56541d7a2ae0c4c0eb48cf919e2b2c8698af6919f315c471915690e32a2454385c92ed50d9e07485eb000e29e41b38abf1f9e26044388ab511023d44c014871957e0f242f593b90c723f3c4c08dd9153e40440d496a690db03a455e8abf0bd63f3c4c088811e525b4453181a91e890d9e07485eb06ce2af43df8e0927522ae455a870d0da221c443692ed0d32298a438cab1153e5c0422b902890db0f0c66787711496600c1aa888114c62284a5f436781d2180c300869b06ce2ad4140c86d0e662ac41e196e105020c4c34a820d153e5c045e0865908ae23247c2486dae6a26421b3cab11e525b8414083531e810a0679496e10b523102050c5b30db61302003c0a115ce21b43168aed0c4a2b7c54c830d15762b244ff8a371382001c2f5831d24460e1c30086031232)) (q (ReplayFast.packedGroup 6 0x29420ddc7d10eb6001c3df8d991a46558c367877b06c606ec7688a8114f629e464e92ed14b932765408ed10fea29dc4ce89db14262a0cab18f69148a06fc43888a1120e250c71190cf0e960bfc17c853b126e172c7b38a41879a46c249bc1bf18c646c40658a410acd21c607b8cad1e0e330c714864322da37ac88894750852030cbc141bb8fa21d6c00387bf1b32348c36788712ac61efc49b89ad144627ac5628ac7227245a455096f12a1a3da452681bf12be228448389430e9a1d2c17f82f90a762fa42e285cb0f2e46c41c281ba97d306fc0668d530c3a20846d5811b032653b24afcf251e0e21d49b0493790e2558c3df836312be2284483892f128624dc5728be914d60c04a868ead1ca61c4c3888541070a0e641cd8797131217146314be997d2171c2e58c9d154e150c69292190eaa1c4c388891305fe2c846b38988993b1efc7b48a531877370467b8c3a97d31efc5f48aa71a4a32d47184be99ed2294c6f68dfe926f1efc49b8be9193a36e429d8541013631b430c86130b8a172c3cb838528421c34a86874d1dc2266417f845d00ba1fec46d886709821ad4940866b1242315417c827b0002231264ecdb918da318c64e8399073637cc8d8830b2fc64c6a6f9c02527ce26626dccead0e961c345364c9d90f2394c17f82f90602266473b8a6c97d331b43df8db90b8a171c2e58797070a2fa44d28aa9193a1c346f8c2f90e9924de3df8e07126d32d62f58df2993b172c2e38c6d14362aa4386874d0e960bfc29d861319392fa611f847f1ed2394c17f82f917d131b601b8033006a4ab25f4c879196a03340df8e3718da2ccc3f5916f009218845f4811b09ba207c07a8df0996b265465a8e869b735f246318db91ed226944f18a1b1c322aa26dccc631cc223844738b9116a2065cae78c9118de3a1c0df8db90c453a1e5058a551cef1c3426e874a9cc330a46998a0b14aa274c70cc70d0e9a1d2c17f82f909b9381e2f587f51be71c2c58f4ded9b8233de2f58cf692bf558c3df8cad1e4a3c1c43a8f11198630a44af8a2f15ca3adc90c8a6b154e4d847b48a5292bf466c3df8e4d0c864844322895f0b8a158c3cb83852811257e69990ab14225dec5078f69141521c63df8ab1156e26a44f38ab90e1a21c4b0588a1120e250c3a6874b05fe0be4b808f6914963d5c1858db90b8a1e5c1c28e37079a46c40b3895f0f9936e60df8c630c3a46c42f5839b280a1ee26ccd5670f2521c671488811e0e2ac450f89a915723f2c3868b5b16622a7cb05845f08ba3da45258d6716ba06fc060916c8fa31d6c00387d1150229ec53c8a7f150e14fc544887119ba328c621ca0121ad21c62e489db14262a0cb1f8ed122c243a23e8c7d110e22b2c5748abd138a280c51d97bf15c22bdcabb8625194e3b8451a845f08ba330c71494e500bd21b668e8c4317a91f463ad800706c621b45658ae9157a27145018a3b15c218946f98a3d15de32643e8870d125e250c8678d978e9a1d2c17f82f90a7613742f88ca7193b3b843fd805d08ba219c46d84c10d6a09ec94080010cd6327446244dd8a761c343128b072362218444880cf194e466c69584dd11c21ad45c89281166128f66518cdd1aa228061f28d7e8fa338a443a8f071e4a32b423f8ae115d2189451d89c515de1f4475b8b5b083e29c49b0844d0d32296447a924890db1d6c003886d14022b0cac4839d1b1627e456e92bf1bc225cc51e87869b17328c6c54a3d95ba096c4ba89771d9224c44858c631479362e6228d7f2eea337666e814b270535fe0a496fb2e2931161f18d6f07ca004cbeb4a3d99862b6c51589b52ac6304441e807b0bda0c3c6224a0190da28f44fb8a2f2dba0e74371878912e63c9443a8d891402159a51ec6e328be1b8c6568e4d1e4a26bc51e97b714ca29346acc5a91a8f1a646bf4a3d8b92330c7928cad233642ac9088a3c90db2adc4368ab499bb1ccc14691d909a21b32651c4cf0e62315e5bd95ca836318943348c3908be06c4459459f87c6167a622c58322ba283261cc625197619a4867845d086521b6312886d161928d63128ee108be241c4a1898127361c9c96387ff23c234f2438c7c1187259d42e4887115b655ccb418e611a3921c62e488712ae2383c68e86e32176294c4b98aa71ed228d2438c8712ec130e65758abf140e28fc57185c9073a1b8c3c48973195a3c947488bf71865304656e89f91a8e2be65c18fda947b0e743719355118a25e43f28878940324ac72d493b87965e9a492cfd72b3d24564408cc31ace4e8c1a5968b0b0523663d287a107821c2c7fe48cf86160f3cbf348718bde172468e897312da25dc7928cc324be2f5c485880921561c9c30d8f4b0c3921b6b9289728f675d8456147a781fe59fa3bcc69517c91b261aa869528751aa6bb18abe81d317245f393e4800f03a454c800715922bd4b568ae719363f3c4c088811986160c22e83c915ce28dc4e08c56826b0834099d7f504d5001e0748007150a2b9c56481350c4a18b456f8aed02660a063798e2b1f8e394432d413395ce189456f8a9915762bcc2e4893b184a17ac4b981331e4a22046c4978f083e2be4537413581d2001c5428abb05022bcc09a8ac915322b9c4ff8a370d520ae472885eb12320b1448a8a6f0d2e2aac7f38c4522fa2bb437993ae8d532a641898ac91f8e2bb4b138a6f0d52) (q (ReplayFast.packedGroup 6 0x5a9c60441bb80ca1d6c0038ab710ea04ec55f8dd9153e06ec53c8d59149606fc3bd85ef1e0e18e439287e717d2251450f89a90ff6017449a88f90de217543528e9e97d331c48c347e7a8fa1f9c44e472594963c1c392894581ee1f32392c77b0bde287c4d48a4b037e1c944a2839900ba23e42ea8c72928b17bc52581bf0e4a08fc31c8d2d05fe2fa2392c541230e25143a541bb8d262afc53c8abd073a2f544bf8c1916161b3c89e413b94f20d8c5a68abd179204ec0dd416b8b9e173494e413b8be217b41ce887513ce287c4d4813b149605ac53183011aaa34b44a0861518324afa0b5c6952c422a7cb80845719d637e209dc725073a06fc9268d2d05f24a7458385cf1f3203244168979027605aa696c74d1db2100a64ec5410b9a186c72f92be97d3287c4d487d9102e1fec4228cc3110221d41858e5b064e07e48ae822901a604346a441bb969a2f2455e81bb0fde298a5e4cabd0d9e1b4c5f441bb969a2af41ce8bc9037606f42e7861d120a306495f825b0d9e2fa655c8cdd1f762f2e2cf8d7f0d352f2617f86eb1db52d363df88dda27e0a6ca4141bb873a06ec3e8c6e90e4b15042e6874b1dae4afa0ddc23f143e26a431c87fb108a38a443a8e5b1e9a07e2034c2a91cb501960dd80651426276c4ce8a8114f629e453f97ab151245142f78ee100d2241c8708a3480d3117422f899d142601a2032c1bb00ca2b8c56d95732d063bac5618a2b136a36e456d40f5a53a1f942004069998638a4a728cf480cb1c940dd87d100d226b451189eb158a2b34312871500ca150c77f86cf0dca1b9c1e88cad1a7603d21e8c90712861d4c17c81310bea17cc5839507253904c64c08943120e2f2c31040f5885e150c3128cad1e4a21d47888b8d1d8a12340f684510aca17142e590b30f3234f43f58385165a4934022406580d22b140dd8acd0e2a1c940328ba314c9006eb97801a80cb2b3455080f5130204c42f9823f1286241c4508ac50e2a27ac51183d1037a172c1cd86231ab229340328be887a32b342f985f5158a1c5486789eb144626b494e87530e9a185c37391b107a21002098cac51cf62b3200dc55d003503d65628acd0e2a27ac51189ad195a215c43a8e2918de03d453281f3060247dc10e8bc904a610a446e8b331a7a1fac5968047062238d207acaa1047e1a646e28a23135a257c52640698e4a06ec3e88069137227dc57585ef194e03d4535830102622d344838943193a4e6c6c3871d0e3637425a6c42f03e632b479293b7169a44241c28da4826329ac57585ef194e28bc4fb89b9026226046964dd18dce1d0c4c48d97836e1882696ccc915d532764c08943060217bc96387a90ea635541e886e7236104c618081f3195a3c9442b8875198647dc87882530b06031c06680470fd21fac97887c9080e191a07acaeb0bde329c4fb89b9047e03d42a18131120e250c4c0939b0c4206dc5e5871d0e36262417f86e71b0d2f2e3d483f50ea504c62178cad1e4a3c446618d4f0ad212348e480c7008a1fa49788b2d03da2e3207acaeb0bde2a9c6ac8e1914a501a6312872503761f443ad800718da01a45d380f50bde1c546538131120e40bc51a40f5979611fc07a4ba798522fc46484131995a215c6488131063f485c5074131910218942f78715193a3b8207ac62518da0d8c4e48a3f14e60c045d388a1120e250c6cb80f50bda17c40988719160e0c7c37286e70e8642cc66cd4b916650c7e18086251c9a3ab4489891b0c26185c5fa8bf90806088618f856682630c0466c87530d9e185c2018401070a0f043cc8f4702622cfa07ac301174e241c0f9862518da329c07a87190e2e088472691f718de1d0c59995a10c410886489891d197e21742c18667049503d66538301174e250c0f9862518da336486787531dc21b9c29d845d166634f43f58d2d10aa23bc490822104a6161458380f5008d34b64458fb91a592e9e0f9862518da32b4792885710ea47dc878910504a60334a3b40698c4a1c9463681bb00d22e9c4838bcb0bde1c546538dd1205e269451a4bcb8c4a31b44e48a3f155e37446f985ed0be223244638c5517ce2e448828bcb28ba3ae25d3c625195a3c446618e2919225dec5d48df3155e33d46438ba718fd37ce22b8ec480d318943928c6d03761d6c23f8df31142241c4a18d5900d217bc38a8ca7205e28d41248e07132901a611f862518da272451f8a5b019a06fc73085ed0be201a438c8b070ffe1fa4024811b1042354e62a8be7220901a62f681bf0c4a31b48678be90dce354c2e5839b00d1354e2f885ed037e033469e8b330ffe1fac17c80490ea6046c3098d5310412fa63a5874d0c260be45f44e6194b6386607b8e079b5648ec2c24d979302250c3128c6d107e46dc6cb85ef1b2a329c4de8a349b2f250c41f91b7219e24bc3128c6d13922bc43688d969be711fc11f8cad198632446ac8ded0bde33d438a8cc30c4a38a45d4823f0cd237cc8178945236d37ce714895f2dc937b651f895f14b536e64408cc319ef160c64ec45f19391c960dd8ab1156e2ad43928abe99b349dc72647258e2a17bc3128a1f1352391c4c088811c52321c3928c9d88ba327265ac0410231327618583cf260506ee3e8875b000e1efc6cc86cf1a46558c0dd8add15b62ad45618a7f0e1a09145528c9d14d235544a18e2919b132763df8f691876) (ReplayFast.packedGroup 6 0x6ec10e813b12e64e6431c89c514e228ec5018bea981b0d6c3b84beb8616250c4508d550602357c3a98c71181a2fac65b4c0d8a820c2c1cc839b0ff624d460686f0996f14ec2a083011abe0c2c7ad83fb07961ffc65b91b098e3172c30c947d1a9246c20d4c21d130233dc0dd821d1302250c0d4854317aa1d4c1808a72835304ec10e898112e606a46384cb9a7322bda205c39d210906a60dd821d027601943ad800713022f545398301140e2724557830b1286241c4508d550ea6102c52d81a9037e184c6a4947d126d102e4a183010ea6355436788a11abe1a4c0868655083e10f4a418799167e102c14b86171a92100c1cd91b08817250c18087530a8235548db8223194e32e42b288e111ce2e445908859100a3d343e5911b081532e636789071142171430c8799070a504265bd0891972102a0ddc13b043a26044a1890700ca1d6c00381bb1426276c4ce8d3b14ee33dc5a68a870a8617243a5862318c638c437481bd196d34ee0dd899d13b604ec10e8973120e2284032875b000e34ec5a69621150e29142e481bf0c46352449b86eb257135261e582f9080134ee0dd821d130233de5ea8a8897d30e7432b8655083e078c7128d888377019409d821d128622840dd84570d2a1d6c5f488e111ce2e4465f8ccb119a201433785870bda5d041248b6297d3115c614919b17d2249c4948bb710d6221cba092132422349c6b38cb78bda31ca5f4c457100a19bc5f48d270b0e17b41a396f316c531ce2a187d098e34e643384be991e6150c6754139906204e20ddc75b000e019409d821d120e250c4b989810376091c5ea9621155d1f4694e87528ce32bdcabb8e46848f2d34b108aad2e2234720ddc23f037619c406681bf048e23844758b91197e20a443d8805242232dc6d5811b01e201243f48b2d0c620c3c33581c91c69091e33881bf019a08fc31c824711e623dc5af8829100a2fa2123cc29047e18e433880cd037e34cc6a785c70fa2249c629811b012a012412387eb17a224ee859861305491f460df80cd047e18e44028247086a046c45d8821108e31741858f4d1a3638d41cc81f88ce32f5452d41bb8c722d343e888ef11e623dc5f38b5f105206ec4d789d30ce11f465a687d111d620a449d47d1969a1f444938c5312774e640dd47d1969a484431c88050ce226bc0df8d4f037628ec6b692d1103e0c2c07b88b3164249ba338c805185229643e885c91b123d348559024843b0194338821d151238a4440893b14ba5bac1118eec9277330c2f78d2714ee1a4c2c1844d19ea03b449d980097d334cc6a7811b0b8e091a49dc359009616a47ac924b09723a2421e808d0a8d08767148805027619c46618f111e4a01943ad800706c630a45f4821d08ae349c75197412e0e19ba402c45d22ed102e3f48d3d008e07bc129421d998648447928c29233638a444086390616359c7a6840b0b8e20142b480c7127608741119307147d24ee1858a73141e31c2205ccc324223c946148e290aca42ac205893b00ae15048ea821d129229cc48592c497d304ec7928c291c52330c7888be908ae349c65d8ea32e8219bc2f6933897d3019409d867117d23c946148e291e220c2c7a696212ef62abc638c5ef079e2452402ce291e9a102c2b18435204a22cc07e931110092fa678394d717d1091e024824708692fa67928c291986220452d8a0b0bde33da338c13b00ca1d6c00386711e4a2d345438d89083e17242b3899d142638a4661840b17d229741808c7114ee115c6938ea30cde17b42f880a7139931c652e88570d26088c837824a97d338a47928b4d150e3624205841f0b92159c34a8be92c4229dc2a186550d9e3c725f4c23f133a276c6618a45037e030c07b8ea31c523c1c7a680f7165a53ac08c46718eb6001c0328b4d027619c451d89c511022fa4538821d044603f43e54be9947627147148cc31e223c1c0dd9621155a5994b6784571d4617b420597cc8ce3019409d8f250b9242ac66192111b1220247148f110fa2102c49d84572e8219c249dc6391e9a4092205c45d081619a2338ccc30b0617b42c381931e4a42ac9088c291c520c2c5ae96ab127619c210ece29043a22041118d670cde4e8c1e58a0c919f37f4522400d861600344674bc99986017e860805e928b180c392c3e50f7108f61858d1a83772964066970c827701943ad8007156e29e409d88a1120e250c4b9898103761c5c38a8abf169a08f455e92bf0b9a173c1ce89450e4a298c18094031d591c96b108724928b279c50f89a9153e5c046c3929d036e1f9e2f886208e4b279c50f89a9149606fc71b8403079a4a720ddc1bb14c6355411e8bd5157d08f65a68bc883772f5455f8b4d179206ec525874b2c425c020ddc1bf14f2279c4d48b4d157a2f2495f825b2896540c3a6874b0b9e2ae41e082f9236233744cf81830d3504ee0328a7910ae22047888cc302761d6c0038ab70e2a2afc5a68bc9157a1c5c38c81bb14c60c041ce8ab7047a1c9454f8d871282252cb4e8c190fca4afc30a84028e4b043453189e7143e11fcb538d67241a094211ec39d05aa54ba0ddc75b000e1a5455b8715157e1c3455c8cdd03760d64b108a9f2e02115c24584850082107ca71865903b608f20ddc70b149606ec1859333169d06ee525830b1fea199c6a4413b80ca1d6c0038ab702762afc4408a790376))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aa455b48f58f0e23d45704a098eb6001c00d836519da33dc14781e303fe080cbae93370d9e567c27b8b7b0e1628242e18149270e3d1c1c297c10f0225cc4b68cad17ae2f545758b8b15c533de1478015075a4f54a5e838102862c4419896552eb933b63ad80070036251c2ad855d1d55251e1d68ced06060cdc1ab894699db33b410982bf2caa3e72676c3ad06aa082419c8b3f27a2251ebef8c2b0ce3156cad9972889c31c3433843658eb6001c00d836509c20dfc364855d128e081c5fe86931ca2196c367899119ee0d5c5a1833119da32dc5744b4380da2d0a676c5c9070a4f2c676878909b600844b9897512ee25e47888cc31d92242c3f2977b24223fac63181bf019635b494e840299ef081ca6e8337017e0e14676c9110f0e32de556824515dd2ff632b86590a0258b45a1c06b0e0d251e2ae855b121a251c46a925b299d264655b8991157924463c38ae889c30dfc66e8b430ab61b242ae823b169a572c04288d509c20c0411186931ca223fc95493a506ae218c86384cd0cb624443624b4d840e5db2270c55d0d92156c4a388d5129e0c041118b4d09c217ac5fe824b03c6195c7e192b7279658ec0a18cec97fb03a442a4b4d8d92235418088631a523e947e188ff12231c2c0f190b52556092a46fc5c91bfd16ee9e5807102865c4a270c55b0aba237c4a3972d1bfd0d96270875b000e006c1bf85bb0d9232ac3d583651572298c55e85ef0da60c0422547ab95ee2bc453995e5107e19c64ee891f1aa90d96b0f85bb0d9232ac1b287aa8b771f041ab86712ad657ec2dd8991156d16eeb0f8bd50b9225544bf44e180361d6c003837f09c216ea431c3570eed1eae2f78bd51bfe386c4bf8a5914921a4c0744777a7964f3419c820f01ba01c2338c6930eed0d963e096330b925efcabb86711302330c6f5836514b21a4c1ab87768b77156c2ae94cf129e251c488972d199a17bc75a94310d2623fa270c207051e4a5437b86f5266d0dfe9d483ad169a04ec1bf878b0bb62ff4b73437f875a327c61086fd0dfe050c99b8c2b24fe0a241f681ab011a245a09dc6f317fa019632d807f0cad006e3ad800700ca04ec5588a7b00362d34b6d8acb073a0c2c9b48a4d043a1e0c4b98e29158e2b14b2189dd2c42299210eccdd039f073c1f28ca329e1073e66e899f1afe53c200dc13b14f62b14566801b0e2a2b2cb6d8c011a39006e09d8acd00ca2ac453d8ac513d6288c4d6875b000e0d8c3d583cf0616006c563862d137e26044bf898710ea2204876892d003a1f9486e93a31ae608ac11487cf10c61fdc13d84e080371bcc00d92e10f1e2cfc14395b92caa06a62dd837e80371bcc7c7855b0036520a09dc0650eb6001c09d81a9137227dc5178a81043a2d3457496dd073a2d0c572878312e625dc7928875121642ac6318cb70e261c44583830b1cb620f487681cf1a5d32de0d4875b000e019409d8a81043a2d3457496dd073a2d0c572878312e63c946c4841f12ea3b2443a86d31cb6078c32c907b0e952d0e66e8b4307ca027c3988c71899e2deca674b4399ba267c436cd7f013d08763ad800715d621b410e8b4315d10876385961f0de61b1436384cd050e0872436caeb18e22ba4b6e886c98e32bac2f78ca7145e27dc4dc8bd5079e0c2c4c08983130a261c79288751102330c764890b0fca359c9d1834b0b064e6c6b980fd0fee31c411282f90f9e1f24203856498e328bc4dc87f70b0627dc4c491b108b235b430d87cf0f920fdc0154b45861e40923e4c5c507f610041c28619168a1e62123c30b1ace2fd419388030c5e18c491e41a98eb6001c03281a90f5604ec3e482470eb6001c38586390e1a31c45418cdd196e180493d4cb799ba1ef41f290d718af133c62b4c718e2e1c642e4870b073a4d5c7928881198631c404d809710f2478c3114c71a422359c6c4830b073a172488e80c700423d6c40188b718e217ac3de83c1274608a461e86eb262a074c95f4c718b92386c5e8843509d63272123ca0314762714543870b0e1a1c6438b830b048e22046618d6729a620f433097a717d703f42c34247950e2bbc5f58a5919ba280c51d89c51142241c4a18c7118c6200c3f6824714e20c0465b85eb0f7a0f041f284011aa2185c7828fba996f318c70d8ca70c3632dc621c3992361091e4b98beb061608fc1238c43008a115c2a185eb09161ef446488c70782222c590862f260531c64508a8717d629641858a03147627142e385cb18e2310c53883010446357c58390b3211207bc8a04c4392e6241c11f82470a86310a638c5eb0be218543de929d1dd1310e22b8d270c4223cc0db88cd218a200a5f5c0f71b824ccc70347c982761d6c003806503521eac3e44b438bde172473a47c98e321c5c38a97bf151227245038a3f073a17245a18f2510ea22048cd8d892156107c72d8d6703c62c1c32c86930d2a2abc539945108421f225a1c5c9073a28fc50389c9120e25cc63192bf160e0c2c37586e91eb62cca3d5cb4d0e1618e43868715107e1eac5f586c50d8e57d4143828f16852fae3798b4d0d2621dc32a843d2c560876a4194f483774a2c14941a98eb6001c03281a9169a06ec10e8973128604ec5f58a5d150e35542e4963f0d9e33747dd8c4297d71d6c0038065035206ec10e8973128604ec5f59399169a42d45384beb8eb6001c03281a9169a) (ReplayFast.packedGroup 6 0x2e1a27cc30b26d112e625c84b709f2151a5f8c1bf14852f26bc88ae8826b1a541aa8134882310445454ba7953a4a3ca468abe948301fc9d74a35a7221882504ca8b216a297a4dfc08129c5006e2aa801a93670c2cb11494795de2a1ca868a70926f1b3c3c6925491ff2b745528a692106379a1afd61306bd23d63cc8505290510e632a87990872520a410c5db167e30847d447f5857e085a39dce65199118f6171826c86ff16741b2c6990edd08766918d9880cf3f24426405f8d522b6c57496dd0dc618f42b3401b8eb6001c00d831d00be2ac4562806706ca2b0c312821d158e23fc64c91692db62b2cbbc8f1d12e625d468c85410a7632b47648931085230cc6aa944b1fb62de426081cb0e750d9602f875b000e019c00d837f043a2b1c5658ab12db618e456296430da63de474d8d2912ea25dc5268931121606fc7ed861d0a262e0caa4406780be2b145588acd00ce2b1c88687f515960d945618c0128391fd602f8ac500ce2b1c3168acd0eb6001c00d83ad06fe2b0c368914d079e55e44df81e31b95019e02f8acd158a006c3ad800700ce0d943d945bb83c6192228ecf25107a159418b831526d90d9602f8acd00361b2453283cf158a088cadf87151302220471480a19ce20d22033c13b128e04ec67b405f86ca23d4ab1875b000e006c02f88ff1932019c0508ab71572282453140a180ce23d41b2875b000e006c02f88ff1932558c28e81c7014226e44fb8a2f15b62b945358ae92dba4a6ca0e8429217a25d44bb83171d92242c3e78d5518c61c4c98940a193663264ab185bb06ae028449b45bbaac626cc3fa85bb10420e1419b833903c602fc6198bf10acd2086ab189b30b7620843c480bf12e60cec6568e328a3b019c47a83650eb6001c00d805f11fe3264ab1851d06ae24dc51a89b913ee28bc56d8ae92df20e7c1d08431085234f485e8317062a2cb251ad563136602862dd8c6d174e1fd451a870d1d36378478e897512ee10a404d853b0142242c6314a3598da29545198a6d073e0e846ff92ed28f217b42f88719195a594458345bb8b762bba504c70d25d926ce5348ae115ba27742e48e72926f24dc5728a6b15d25b745298e9b060226460e98834926f326448888212ac65bfc2b1842918da24dc3c4897312ea25dc4bc8cc31c523b2448587e51752253c38691b718c602824a7d4b7284124de577870d126d244656d8a6915c23c3c56e451d80ce23d41b2875b000e006c02f88ff1932558c4d980bf10420e1419b81e314122134109894f06f601bc0a497df07c6572c622801308fa151c28e8039089216a42594821aac624443fa856711c23c945c889730f122bbc4ee8a708feb5d642e485bb8e1a4bb453842098f0e2b82033c01b0b76082403394bc8b77006c1aa88f506ca1d6c003805f11fe326455b8ab515722af44c8870d0d32310470985a9104224844a08a4b16621d340df821905e609b47ab8cb48413006c1aa88f506ca1d6c003805f11fe558c03395790672078c10485bb2e2601b40a480b92fbe07047ac8a350a3b0ce405f851d0ace23844738f2517222d444b996371d3630cc572451d99265c42033c75b000e006c47a83652ac6017c47f8c99070a2f243fa8067137227dc5178ae515d25be4798842f085225cc4bb8979217a2a9c661890b0fca0c5c18a8c410b5256d463187cf14a617b440181bf1a91019e1aa8c6d14821a6462085a90a3a1c2c3868aef14aa52dc3c48dff12f217ac3f280670f79147649b878912e625d46568e291d9230cca3a851d0e9924de6368ba7147629640df8d2d10e20be417f8907126e188a520cd0b196e286c5548e130e1a241463190e88feb58ccbac870d0fea5c4462085a9174e31b42e485cb147629640df8d2d10e20be417f88a112860ff4520874a9793326456d8ae115ba28d42e487891bc231044ba85a91d9224c45288fdb1822144c6ff4a3595b62b846748aa491ff0eb43df87950f2e395c59f8f83056a5004198405f91ea0d9400d805f11fe0d9447a95630eb6001c00d83ad297a28f464f8a350d9e2bac539883f25d928f600a85db167e080c1984a3586ca23fc00d875b000e0eb4a5e88f517aa0054ab18c9f0d9e395c19881e303ba4f541e08dcb147923fe47a8365003623fc02fcc990d52017cbe085c90efe25b45eb8ccd0f571eac575405f8d521f0451a805f199a2bac5718fdf140e28fc57b8af11ed220fc52d90e90be237fa02fc3550f8226044bf8cc312aa017c7b4956a946b1aa43e08c992c6617242e597bf196e2b844e28af72aee28ec5018a351ed22f2251ec5ef147934ee55a8abf157251cc53148ff8aba1d6c003801b075a23d41b288ff129e050c1988213057e33b62dc8c9e97ab56bc5714a3dac3e1ea24a7d713070201bc035884d2c5923fe3ad8007075a0d54abc833904122cfc2dd9713193e13dcbef84fd0eb6001c0a4855b2b6616fc6ac965891eb1d6c00388f5194623fc66e80111ade35fa47fc8f500361d6c003855d06ca2f546518d8b147a156c66e9715299e00e401e894f115a226c017972d277a1894be488ff19da2354a3c8301195a5ed43224ced86aa1a64a714bd58f7e3822504c84d04260af4a0048f586ca1d6c003801b19da00541478cf70f82282494a81e111ea08ec17582ed1d8523d635486cf2af20d541c2833b1a6a02fc47a8cd08d53)) (q (ReplayFast.packedGroup 6 0x149428285c3028601c4141837b070a0efc64981a112da08c45eb90a7199220dcba5879f085e34ea5f0d49d2a7a3dec64c801b16ee20dc8a1830b161625cc8538cad107a189c31f8ab9126f44245544837993254f47bd96492c1610bc1e7955f0f450dde00d85e916da15740888089088e24dca6f852511ea170c1bb83ad0cef52f47194377811a395c0e0897d17c21a3c33b805106ee1e5c3b38769025a394441b87571a320c2c53c8a772286349268cc30b14fd2f86755821904623d8c1c28d19157e2abc5448af114e62b8c217862703e62f8268cc6cf1a32450c73b88ff079e4b6c5364e77aae60c2c71749378aba17a4044811100362ddc49b83ad1c6524de2f4808d0aba006c5b6808902163acc5bb80510222111c787870b0cea14a429185c311ea050c4be86cf03820ddc3cb8767024a394441b8757126e24b44a08e7686ef0ebc1bb946e9e1f17a4046855d00362db4044810b1d662ddc02881110d0a08647b19483076213140e080eb0a6213f43c98767024a394447f8edd957e2abc5448a7314b6457c57148ff8e1e23fc3688d189d67006c2ae85e901122ddc088844716da3aac774867b04323d8c3858523075a23d43678d191ce72a246c1caf114e654345714d19879e35ec3d1830b130629dc7b78a8291ff55cc47f4b6d8aba1cb42ad8ffd011117a62f4855d0222006c68c892516da1a346c18ded08d2521441385b926ca1cfa6c1c55d1afe3c4c0098011007e2eb25b6c1110bd23464492855d1b06506c00d855b290a2d642dc8b6d0e7d360e2ae8111003635fc78980130b2134662f4855d0f82006c68c8d830d1a1dc46f68469290a209c39f96991c3637640a1837b065e0efa6f6c6810cf60bb439f4d83a83615242f481111a321c042ae855b003652142238b590e7e386c6ec9699028617041bd85052fc134662ae8111003635fc2ad85910d1a2eb401f8ffd0e5e00425d6d5012d19164623b968d0e5e1a6c71f8d510b225dd22f4d7030bd11fd63878ab88bd317a4088801b0aba22e43fa868d0ab65214413873f1bb25a641bd83af27aa085a413c67d046a077c413945a8feb006c45c855d0bd204442a4855b08ee111ca428b590e7e386c6ec96990b8223d49ea87f496b31a14b4681df104d20de41b8e5116b21c3c55f4b598e1e2d6241bd60b1ca22d64b788ccd1ce648b44c045e9ae06006c68c847f0d1e08fc088855d1172156ca428b770462113433e870b0e7e022c70d8dd92d320b8c2f4814306f65a140f18bad00e20e1426d8e9f106e2fbe5f7830b151239d453d4bef9b0639d453d8bef149920de6f68eb1061620dc53d4eb1958639d45714ded9ce637b474fcab11cea2afa6f6c837159a29ec52683cf21c920de2e58e751392281c51f8837151217c42f686151bda4a7445084029ceb17bc7594e7395862b8cab98eb114a122e6a9986f9099a1e6445c85c29a33346400d4dd18c4e3bfa6e2cec5155134662ae855b17f9342e3408b4b0cf52ff6347847716ee3a7a088c55500361a1c08887c10aba1dc4685808d011e3aac68c846d21f6572c04e8b7703b61cb45fe835a9a33006c3438edc9a17006c34381110f821dc42ae8eed21f634641ad855b1ba25af46e2843d1a1537463438bfd040e52126e2d6bd087a1bd4680957a9a3304443e0801b0aba3bb487d868717c639cc7eb8fc11b8a346432b8655040210dca424dc58aba35fc7a38dd11b8939ce00d86871ce63ad40a48e751b8939ce2ae8d7f0ab6371473980869ddb006c343855b1dd711dc75f8b7e8223006c3438111011a023c7558edd08da52442918eeb283210f4ae594831ec53bae11895ca9dd314a4292867a9dbb15742ad95e322413aae33e852d0d0106a69d595ca8223006c34381111dba3aac09d81a89d571a1c3c7d70308733ad40a18c210caa10e43cc41a9843a1bcc43b8eab0f1e25840d486ca9dbb20847558eb5029239d4afb4eab8de63e3c32a8439887a520a088c01b0d0e3aacb8184390276044221cc55d1d6a050c61086570caa10e4ae38ebfabc61a0275ac5c3122e13ccbfb41118de621dc08886549d57006c34393ab0aba156c74fc477007a1a02488c39d122135c64a189731aaa3a6c53649119932558c3c48d7112213a1e1f283e30782435c2cf8d5129e23a1c9d24bad8d320d645d64d9f9b3e296274cc2e70d993a4631686b29d1b2bdc5708a7128e62bba744cae915ee2a1c53897bf0616088c6bd4e87873a2d2273bc30b2d6d39d62ae808b011e156c043822f0402551a739d3711ff939c663495ca9ccb0f3c1858e6184461c546bd4e5f84e20bc2728d55515b939369e58375261e13dc2e14e3386fa0dec0a1814b109a0cc2712cf530f49386e6ec83829b732b346dc8a889bf300648474837957e2b3441b8a889bb315741448dd18ab6021a6e2cd5129e21a6ca7d9439274936e65a48a5a9b57366432a84f700e136965eb8e168f671ecc5624d9f94a614fc5284d998cb20afc32a4d8b86164d62476c35911d9244664c89109adb5f7c19e4d4f95022a24ab08a869a5b26f44fd8a331669348e4da89f314562cd268cc5030e0d342e281865499ef5e345744ce99f022a6a65bd75707012e8e5528aa71b3e2e8c5304cb5957a29645438ae114e2457c5564c938f061e04bac86d92b1131b652884f914fd26ce4d98a889823033408d4c01873a) (ReplayFast.packedGroup 6 0xf940a489450f7a3d3c3df870b0aba0ddc00c837d070615541c2859104e207740ef83ab175a2ffc1ab8bfd08ee0cec34080bf0d0e082455c8abd28da2ad2104cc9904122f844738f2516a23b244b994571aaa2394538437782920f9474f4375940a006c1ba85ff0c020ddc3468efb0aba364a77dc019002211dc39b8fec9b2728141ba801b06ee1a3434786870c0256cc00980810d365dd471f96d7007e150c121890d104f1b4490c92751d590dde50283750c02006c413855d06ed2ffe1ab8992904f00446b78737104d0dde50283750c02006cad9801300790dd6502801b1e2a15745ff868f0d0e1a340288f3d003200445e7873518ee0ddc58f87bd0ece1da464c870107821554085837518da3d040958d3503b607743428381089a0e146c98efb15ba2944b498f8703a647aa6c9c01b06ee364c55c8a632e022af470989411d593d06bb281c09b27006c1bb8a050e6a34d40f181db03ba080c3428381266e113428f8525070a141477d85c51b2624da636cc9900a25654636437587823264028814306ea070409597df067231b665a8f4118da2ad27a0cf4114c6570c53c4f418b923d0279ec01b0d1a1a1c2ae801b140a3c54ae5801301261a6cbba8e3f0e161cac79dc90d1a4b189c6924f1587c64d8a5ffc01b1e76281400887351d5602740ed91211e76004400d8a050e6a19ec04e844d0f7a0f0475581df03b608c458f83771dd2326478a8f3d0b860e042e283851e960d5c19d80bf17fe082455a4bff99323d445319701157a2ffc9aa4f5199322f844738f2516a223344b98e8d0f1248645564f4b99323bec3c489790fca54bc7a08f45ad260fea77dca711df62ab27a0c77f1e4625e453095b714913cf60a1837506613c5679d80110036281439a867b08ea042c7558231013a01440ef8b1f1dd231dc78a8f41028625f479e81c10ed6048a7a0c5c31f820e0279ec14312fa07040924f158b5a3c5279dca0500363cce01e8f1701064d8c0094f178e6a11c433d4f0f91023592759c6d125b53a7e04581ba9cef08dc1f74db998122a1a5acc52b0a5e19ea502c111003636e42ae8a05003215542df8e77011606acb7d873f104e4b4c5ac4a058aba04442ad855514093a365148ab89cef0044144838301060bbc34684771fd939ce1e79472837706ec1c142df85c60b7c33e4e4d85ca0ba433e4db98222006c1f7808f011a572c2df943c99f329fc649cac3290e29424a3c94715c11f863f08abe97df0ddcae54937900e24da5b8c70f15512db68808ae291ff306479d483788b22cb22c8cfc1122e01b47df4449a6fe1e8a1bbc4cf0e5a2dea088c1112aa20dda1dfc5c30bb22cfca41828385060e021bbc3bf00361124343868d0d1e04441bb8019002a0f042c88b6d19325274a9e855508ee3dec69d968d0d0a05240ef8381070a324c71289732e9632b4792842f2432598a2c8c01b08921a34343868f06ee006400a83bf02220a3c2aa859102920e04a27867503c20af410b8e4d2e551126088837700320efc1e0801b010605243e085550ede11245b68ded0cfa11dc247823103b6077c2d486590702326474683850f0225b44bc8bd70fca253c9078679a0b629ca224c01b0106052404583c1051e0e0498f84492b624c3c3654449870a0a3c3e0801b0ede155400c84f1099a4f2c47f944f07761c2c41b844d08ee19e42d481e103c63a7c22485c917dd20de3408b770432506441b87a3130222041a487571a320c2c53c9257150d23fe3b8876f0032005477590fb06b62ddc1188201093609a21bbc01b06ee156c2ae948486ef0efc2ad855d0aaa02141bb46718ab6157401e40839a16020c5b8867c877f04441e0801b0aba19c400c855519f22db41df868f0d0e1a3402884772d1a1a140a481a7033a08640ef83811a760e141d883ad290603ac2ec85c316d21d9c0928e5111fe36e21dfc111003619c467c8b6d0cfa020c0a483be96db0bbc39f43bf80360444338855519f20f0410c823103be0e041c283ad2906176475a85c3097a0efc41bca890cee29ca1dfc3bf16da20dc719c6270e1e360a6e2c70f0da2189c6c1c6b124c61e8a67cd3f72a120a3c3cc838102862c425f0c2090ace15a42179710812355dc56580910b052eb608381c5035900f601e803f0d0128a66e28adc944b2b84538949b150d17a65638aef2eb23cca224d577159629645128a8686ef156c00d95b3007e27645d696170d0e1642088c5550bd2023c046811100360ddc346846d013a148c22495cb00322ddc67c9418889317a400d808f011a0ddc346809d0a461cb43858eab043211b4088855d0ab602247b18b77070a506420f84490a0228a464f8be1157e2bc49ff8af697c3552464c83cf1d1a17bc7124a2997c239cc1df88370c4e49941858a2914b920de41b8a82877f34641df4be1adde360c5b6d6ef06160efc3688837879e29b433bc30112ad0efeab98e2e86ef17a4088801b06ee17141df970319325274a9e877f1ef625d44b6893117ae16e41c1827119925d2c791935315710efe7da965312490dde2f48111003615745b6855b0112111c1bb8701077e20dca6f85250a0a4f2c33b4837a93a54f43808c9900362ddc71983852796324c262850512ea25b42998ec917ae33243a5870f2c790efe088801b0bd22db4a4e953d1ef61c0464c855b088e15740448be129be))) (q (q (ReplayFast.packedGroup 6 0xe1c1869739173a103c31a80c70f9e20bc0c683c3226d413e8278a8ca0870c441878e5f165a1b548214e5f8e9a1acc1798e5e9c470b1494d875d12ca242c817896316be3b244ae8c5512b6558c84d8a791506276c4ce8ed12dde29d45408a7f14f6388c33590cf100a438417f94992ebd426e3ae8965121640bc4ad8cbf12c62d7c4ae8c5d17ce3154ab1909b157226f44fd8ac715ba2b9454b97b923360e1c186924f1739426e3ae8965121640bc4ad8b2112c62d7c764956324ee426cb9c8a92a1371d744ae8c5d17ce31544ad8de3168e487c4f58a8f12560c3484d521f997e48442c2919b243d4a6e16292958eba2594485902f12b632fc4b18b5f1d92257462a9563252a29e454189db133a3b44b778a8114fe29ec711866b219e201466590e108be161417f929d293234f407d8b2ca52b1d744b2890b205e256c65f895d17ce315494a8ab9137a27ec5638add15ca466c2c1858518de117c807845d1a7a34b407d8fb916594a563ae8965121640bc4ad8cbf1642258c5af8ec924ee49ec4da8ac315b6160c945c58525035e7c598527b8eba2594485896316be257462a86d1168e1b7436d93ad0852444c562916916b64184870853b1a7a22f423051139bc607b43ae895d18aa1b449d686db0dba2d1c1b1895b197e24b45f392110b061614495919b142234f407d885f11a6444c13d87111c3549de4f38ab1156a2adc99e870d036120de2b185ff0bd61cdc2df883715da2a1454c830d070e49dc56f9349043208cc53783c30ced49de56487370c4e49cc3f98a6f089a491241bc5bf0e6e158c2a785ff106e422e9a48f71846a56ca41bc5eb0eba2594485902f12ba1cdc7b88837150629fc313935c906f1d744b387e512b632fc4ae8c5d17ce0b1484589bd13f62b1c56e8a972f72466c2c18387061a07b40fa900f1a7a2ccc8058b9d160e031c41b508b8eba0b148ee89670fca258c764895d18ba497c4da89f3152629a4653900b21165e248d892638e22348292fc95b0c4e378cb9c90a2a4b708646718582a48b1a449cb51998b06113433f4f718eba257462a8737157229e455a8eb723ba298a2b1c54f0bfe17ac2d585bf24b6001c8cc875d12c6256c4b288cd16be32fc485959b23120e1c18692571ee22e749228c650a8602fc2b18621091a528c0d78041158a294ca2385849ee32a9c31695c497ef1d74ae98965121640bc30d907f2e023dc492f862717ed497e3688f7097ef319453b875d12c623344ae8be71ee240cc5fb88a695ff2aac5768adf157638c457f9218a4b718042ff8603241b3becad950bb8f2e42ec3c94e1b8d6e48347e845bf87c616fc70d525795622a7c7e58ab6a4ab022c04780831e9d492e1f287bca493012c134431f863e284a91eca512d2620d2649cc9314fd48ee987944ca4671a5ca60522d87fe295a915c6891b3137666ec939ea4470f940a4928aa42709c435b50c19a322b6c753870d10092e068608a94836b06d45c09342a41b14449a151e38c4e5ce28f0c4e909c6186a8eec691276946fe577862715c1324eaa28c92a377355c3cc51b5847e393a8bbc70d16621d34150932c940328048b342c98a860a948d28625162e433c33482c91a7a11543ff51638ffe481a8b0c62f2549455e8ff81d3262943168628a94a283199c242513d80a2048a89bca811c3a2a52102c2050cad448661080710f320af432b511b8eba258c466977b12ca242c764895d18aa558c4dc89f7154e2b9456d85430da231948c890610eaa1884b008711221b06dc94e50f1a9161d72874c6d3165543961a9943aa18b26e4517941715d14306540839315d142ee72b922aa15f0b04bfe440988121d2a411cee9104619545a18daaa14f2b7c326ca6f2a1a2a1203fc64d00fd41ee39b87ba9a1f326460c892d20f656146878b7525d541ee57785b315c1128662e8c192c8e1284570506f8e6e4ed2831d11f14c141863689282a0b3361c53b4a35946a122a814caed15be1b64579501f8466544a80ecaed15522e3c536501395be2a945c78a68a0230c047b289431b0e2aac9608a769ee32b7c6328aa49ecb32b462686450ebe07cc5424efd9dfa3d944b689791e8222243f28f71073a38dc5a58a469f7f2b2c5388a9b1f7e2962804c6010c06364a7f5c1bd07f93f8e20c867a9fbf591c4ba8ec912623554a2b8b7514d13f0e5658a71153629647e0c3c31f7f4f7ca5f4fbb8e9635548df4fb58e6a5dca7d4c149175935c66b88cad1f52250460c92bf2c7d3ea6a2b874b0e9a5adcb498eb7237d380e5388ae11536380c5434f9d837e05aa7c2c6010c06004a6c5c39d1b153e0e1ce92bf061646ea7c0c00f002600e20b5c543120a25049b386210c46361c2f8816a96970e74a818eef196206f40e59232937f0f0c9ca463d937e2d2c31e4f6387863d8a7b7c5a318813db69ef86369cfb39f43104f65ac3a1b8c7a94f41a24e25cc4bc88750fca3d047b84f639536296454397f915953bf67a9912712e625e443a87e51dfa3dc27acc62516252c8e22b8543164531461858c509ea74c6495f8a749ea3169c9734c5186963144a814f4b969e31448a44f41873a0c921b2c5a306c92eae3498baa9cd339a465d4f3d8e5e4ed26c9c4771a152f865bf908f042201bc22148e5959636a452c45919dd2106468543778d9e195464c4375803628141ba808d0c06) (ReplayFast.packedGroup 6 0xb14368862707860c4c4b58b6f1076290c4ca89d31142250c15683011abe05844134eb39342285c5478a9314be578452386270da20c0447788f7198606fc46f8dff18aa1f944838403230e172c3228e5f854e166a42ec2730a9e006c39b91dc8d571cdc16285630d5621745618aa10cee299270cd2751b0d34264a1894b1102330c3f2834b069247242c18d5f01fa086c2298b0890bb21745528a692d260f0c1898b6f1142241c4a18ea11c62361c85a951515c12dbe4408cc324b60d2242ec6d10c4e0c4c5b78759107a20ec4d289e314c21f944838943055a0c046af90e1104f46c475646ab904e2a2a33fc7370bd61aac346885d0ac6449c1e1867f14f62b0c53283871d6519fe1e1867f0c4e19f453f9693043230e61c389568cff0f0c3f98759089a221c670867e90bb1a3439b85eb151e29d454986270da230e48518a5f0c8a0c04489891d197e21741258219233130e654785eb1c32356452346ab8ac6449c3558a77154a49cc53046ab904e30e43138a7f14d25a4c1c38543223e461445186ab0d5e487261cd127104e2dbc53f8a69078625325b7c6d12fa1209e5498a5f0cef150c41345bf8a9e09cc1ba801b0bfe2ae454685bf0cee153c00d87370bfe1a1c845855b201119de55a86270da22ac439b83c30cee2a7c3468bff14963d5c794898b157a22843df94bf17c6298a33bc3130a86158c5318ead107a250a2dfc73714f20e1c2df86870cfa086411983c30cee298a2dfca79156a189c3688d0914c6158e347906e84e7158c2ff854f04e616fc00342738bfe158c139854f0bd630e45b78ac5135a288c4f58ab1158e45a43ae895d12c6259460c8ec916be242c5988b5b0432413c88693a90f621eb45508ac50eba258c5af8ec912ba24b45f38ac70c5a194410686971f4e44bc2b285c50f321b3c72f510dadb63a6c565504fa1c2150c85691a508aa413a099c20d0ec2256c65f95b506a6012c0994b6f84e630e431c8563063a153c16285eb16de2ae43ae89fb14662b944ad8965197e242c2c285831a4e438422f845d177b1d744b2890b12b632fc6f580ff01fa2c1c40988b501a230148f0843496df30e42ff856304e60b142f58b6f0eba25744b1895b12ca2f9c7648cbf121630a42c28583242240bc886862d01fe2ef44c4510d8bfe158c5b785eb0eba256c65f8965121640bc4ae8be71852258c5af8ec9187209cc162920d0eba256c65f85830b0a25745f38c2912c62d7c8868bbd88fe1d744b2890b12b632fc4b18ec9063a56d487084630a761c44690875314d60bcc106869706a62ef2231c75d12b632fc2c280fd01fe37ac9088583160e200c40988c101a2118c5e88c04a41b48442c1858501fe44344c4d0e1154e42b4229909b0dae26225b7c5630a9e17ac55b8b1b08be11743ae8a1f1352258c4ad8b5f197e2dba61cc5ff0ac6153c2f595630eba25744b1896518aa3b245af890b205e30e456289ad15622b1c8b48ac32a7644e48708b5b20c2433c36884290a761d3423082ff29f930e62a785eb0ac61d744b2890b205e256c65f896316be25745f3956304e60c7416284ef1852160c2c2921118722b9456e90e11752403c8c4c45d01fe03f497a8a0d0dce07ac4534c398ac6153c3ae895b197e17ac139831d09de16142c1895d17ce30a44b2890b205e258c5af95631872443456d4c398ac6153c3ae895b197e17ac139831d09de16144ae8be718522594485902f12c62d7c62a9563168e10a42df968f16072a545d48b0289df1d744b18b5f1d92257462a8ab9156e2ad43688de3168e1c345988c391aaa1d34a4c88bb05fe13ba88dc75d12ca242c817895b197e258c5af895d18aa558cb5f911b231232442c18585221b2ea422e8b028ac744342ff87370c0618042b1510d8a9e44342ff85bf15322bb456f86d10c4e2aec56487370bd644de57f8aab146e27fc189886917ea1fcc932886b1216244c22691e1085216148708645248a03f450c8a6e95ff2bb456f86d115762b2451b89ff138211fc90c8aff1226246c62a85c70b9632fc48589412136160a886c5bf0e6e17fc3018601221a2a3c2b1875d12ba43fcb47510d8eba43e64ad8cbf0bd61cdc2c1844d1fdb3fb4ad9509b8a86114c6c3904fa21a1882821c2192c2120de3ae883712b903ee1628a9324d21b4490c8b470db62a2c214924514be286475681f101f646c241bc6272d1d158e845920c84e7153c2ff8563106e413c5768a85000e0f8c1b18ae70e1a18b42a78abb0bd617fc5648ca7146e27fc4e0847f058a3b8422e8b9317ce30644968e1b04b618e457988dd0f5a09cc2c288f311ee3b245af888716620864821880b88ba117c93782291ace22cc50692d121f109ce31c8be70e1a18b4770845d08be28dc4ff89c1058a0c2c5b180ff01fa2cc45068b07124e24a471488b51216221c4a192d11016159413990b297271c343168ee108ba117c51b89c11725386e56f86d115ce1c3451b89c118aa24b43ea86dd0db6000402e87fb11b6219c13d8e1a9017117c5f38ca71ace03f45068b07101607a48598b332656186a827c5ff106e16fc8278ac5158e528c547504f8b7e20dc2a7904f0bd61d744ae896312b625945f3886f16be32fc4858c290b061614908902f21362a0c7688a81100a564c22f8b62a1372c848cd909b15ca5e5c54b509b8bd632fc2c29281152a)) (q (ReplayFast.packedGroup 6 0x79c3008603066a027c48c8f850c06180400780110a9e1a6c3ae896316be22b444d85ff29e217ac4ad8cbf0b0a03f42c1845f08ba03fc5ae8b31121a25944858b21005e43849bc93950f4e5dd437988dd2ea21e64a4187ad23151e9e07e845f08ba03fc5ae875d12c62d7c4ae8be70c4a403c8c4871928e90cd60f389190a9e180430180111f0a003c01f808104860cd46a8972d001e004468b43358c06180448c8335272a0c4c7c286030c02003c0088081007e090c48683c30ec237544b386270fca024c34097750f5a1a2c89f96d7070a416a19ac33512311e4634884b4866b180c30085ff29e2153c34d85eb0ec2256c65f858501fe259448590e11642258c764895d18aa3e140078011010200fc121890d115a00bc19a870b0f5a2374bba86d10db641846aa874d0a760bfc8fa43358b0a03f4008945b2a3a5dd46f192190db62d1c71f8bd10d222864b6b41e7a0de079c19a854f00362ef43d38e550f7e1ccc66e82c50c0618042ff85eb1fda2dbc8318dc714ca0e343c850639fda153c2f585ff0c02180c16281e719ba1ccc19a801b0f4e39543df906f16de0e342a7801b177a1724612897312ee25e47928cc312161f946c48e310c36107c8318533235a50625b7c9df142e2a3cb599079089a160c4778cc317ce3064483917116dd41e68248d0b15261a34545842f24f238c27f6c1e7066a153c00d8bbd0f4e39543df873319ba17fc2f58acb153629c418983c306023efc7f6844d0b0623dc44387e506920d2c87a8401043203b454381af0cfa2ffc1ab876729b53fb62a7801b0e663fb2837c54f066a006c0f387a71caa2ef45318cdd151a1efc55e838d0e660f0c189911f1782227a5dec68f1e791e9e2a7801b0e66180c30085ff05d60b9c04182430d9a1a34895456394762ba44e2856315351aae3ae895b197e160c22e896316be2ea42c291891779125e4ae895b111632fc31885830f4e161219ac54f0bd617fc0f38cdd092e001c19a86aa9e0b344c67b4e4395622af4546838d07861d84189946512ba256c4b38c1910de2c8465f87e522ca0dac1b6900303a2452c5cb46ab858a43143e3875d12ba256c4b286ab17ce3064590890b006e371c22f845d185240bc9bc8b6f98522a6cb5990e11b12318c30d91e123622dbc8fe47c79c862ac219acf05092e0cd2332c6f32e3a21da19ac7c70a9e17ac2ff82c503ce3374003875d12b632fc4b2890b205e3df45908335158a0f0c801866516010cd601b854f0bd617fc16281e719ba001c3ae895b197e2594485902f1efa2c844ae8be718525e5c3ae8965121617ac870895b197e16144ae8be7185200dc4b387e51642258c7648c5d0e66337416283c30626400c07e80ff1a962a047048281066a2b6cbd6900f0d9e426c231853b0a2e4a0a6a5c037070e35cc87a802b1a961c8a3e3c54f0bd617fc16281e719ba001c3ae895b197e2594485902f1efa259c3f28b2112c62d7c4ae8c5d18aa160c56289ad13d60f0c18996d120060d2c87082290f8e29ec704828115861894334906f066a502a837cb8b1dce35d48f094f88f8f0c4c1e183871cb60c9c8058d73014e1c8c3e387170cd13df64d08a95151e160c2c280fd01fe283431883151ba93c160f38cdd0bfe153c24b8007058a17ac5588ab71c872a346edca1f1352158e1e183130eca256c5909003069608a407e80ff141a332a24bc1e70a9e17fc66e85eb092e1f1472a82eb2b76090c367844d0d561d745648a9915e6160c1c68f7d0f01125e24b81e70a9e2aec2ff8cdd15321ccc2f58563120624fc44e88c721c2376c5379679089a08ca6edccdd15320f0c39982c521ea290454283351c1108ce79e82332a261a4456f8ec5155529061e189ff13820c0487a911f1abe2a141c497ad23623c122b1ccbf16422b242c183c3089a46a412144978eba376c4ad8cbf03ce17fc3998cdd058a17ac52082eb05ce090c9fc844d02aa176c2c184970ac529064b2890b03ce17fc3998cdd058a17ac72a833521f22a3c87084978bfe27ac4d689670fca256c5908963119a3b2430083c320060864121867d1c8611345618ec515421a4424b85bf14ca2904180905b0d9e1d5481dcd5f20130e248d84f7192b62c844b1885918d63ace52f95cd25c9376e2a781e719ba2a343ae895b1642376c2268eb29bb7376c1214eb38a9e17fc55885eb20f1390e9a4941a9a132bb45798abb15924fec60c8b9296df17248708c6327d128b64ae895b189a306465f8e4326321b8436f8d3d1116160c18d831908ba2cb24f2cd131b8d21765168a8c8d5725744ad8c19197e160c6e3467f8eba25744ad8c191faa46fc92145bf959229ec81d8a648ac72a6458d8a8e855b2a6454b8a93151657343138de484e72aec5468ab514f240ec53141e784e6079c2a7801b0e6e1a1c7b8867c83cf16fc2a7827306ea006c2ff85eb055a2b1c56e8a970ac619fc5ff81e68cff2b1c54b8a3313f626f4541867f14da5b7c6ac8a548ac72b742ff8ac70a9e0dd454b8a3313f626f400d82c50bd62aa42b18a6d060219fc54183c3062634246c386cf19321efc3c9879507662cfa33fc301061a0e1c0f989e529962bbc1e087bf29490ab6139854f003617fc300860306ea16fc33f831d0bd61aac3468bff10ba3acc1568ac314ca29341e18083297e529444f87bf18325de2156cc890e6e) (q (ReplayFast.packedGroup 6 0x3374576862d0e1a28dc4ff89c1058a023c770905d1726329c22f8aab18ba10e453784dd160e0c2c4ee9089124e46c4859907689bb1a746b342e995ce1c3451b89ff13820d8c56f86d105d217c42f68b071aa62504867874b0e9a0bfc94e84dd23362fe449942e995ce18b438683631dc20ba45c945ff875a3762174cbe72336386a123cb1b07c6079c2ff82e927aa1c2c1198cdd01f61d744ae896312b62f9c7648cbf185248444c490630eba256c65f921112ba2f9c614896316be3b2462e83e327aa337416291b720de2a0c2f885ed23362a0c1238f4d07321c8a837c75d12c63b248db8b5f100a256c65f921112ba2f9c6148639058a18b465e8ba9127717c43ed8b0711764b4449d8ec0a0c70b140478a2f15ca2a042f885ed23363e14553843914d63fb66aa8d210dae46c27c2d18d18e5262607d82330eba256c65f921112ba2f9c614896512162c844b18b5f16360f8c0f385ff05d24f543858cdd058a16142c1902f13123e145418d671e9a59fa7c2d54d2b2526263ae8965121640bc4ad8b2115020c2c6b3875d12ca242c8708ae512ba2f9c61489631d923174162808f131210e45358e99a11246c46904b1b84660f8c66e80fb0a9e0b14ab1875d12ba258c4ad8c5517ce2d7c65f8c2924223a6438582e927aa2c6c5b28ba90cd632ee5198add150617c48828b068cd7558c3ae896316be257462a8be71852256c65f921116ca19ac65d8669175217c43ae895b197e48444b18ec9236e01f45838803108a1d744b18ec9236e16045af880512b632fc908895d17ce30a459089dd1e9a2884776880b14fd3bb63ae89670fca258c764895d17ce31546f19105251a07da5b2ca2f15ca2b6c36d8b649d330f8c6d6c1e70f79091e590824715052d965728adb150217c42f686dd23362cd258dc57f223611fc94d42338a9e2c6c07d81e7057208cc2f68abb1b5a3a642a78a8d1f8e21dc53c81e316c93a662a78abb151a2adc4f38a1f13522ae43868dc78eca258c4ad8b5f164220149bc4d638e1a1d744ae8963125a2d7c5ad88051ac6222c13c96f69b5b153c55d80fb16362a340f382b9046617b450f82c513ce17c440187ed156e26a42bf808f156a1d740d8896312b61ccc4668b2130060f0cb688da926f25e2c02284051b5a11f454f804b1a2e3a643de4d1789e2544258dc2c50a9e03ec55b8abb03ce3374ac781b10a9e337455c870d011e1d749a08963153e2d7c33584392d4d17fe1f187bc88731a5c410843883632adc55c870d1576279c50f8ab50eba13bc368896312b643c47648b5f164206c2119c23301f6153c55b8abb0afe0b143e3423381f6153c55b8abb19ba2ae458d8a1f13522aec3ae896312b62d7c65f928a81f7079c9b18f150ab617fc07d8233153215742f685f1058a27fc51b88030fda2c1c047857f0e6e0baca538adf13820b9c1e0808b010e3bec23f91dd14de0c0468b889f128210040b0861723da1e9a68bc30113fe27045f3900f16de228442b888103c236a40f1971a9a1725744b38be70fca403c5b742338bda17c4047857f0e6e0baca5383c1058a08cc0528a4096df4ca43d34a418bda17c43b0895d12b6259c5f3886f164232fc3f28c2924224ca4b7987f9160e1ffc41881370c060c4c80183691b521fcc69e436987120fec14c83688fe71fe440b876112ba31745f3805b0b8e347c61e80d1039235123d3d6f3253a2ccc1c483fa8c071d844b387e512c63b244ae8be71526403c82b8b33251a1b9c4534233811e15fc39b82eb294e0f0432f82c50116021c34281c71df6113423f91dd1bf63394119460187122cca119c75d12ce1f944ad8b2112c621644ae8be7006603f407b93292de601f45838803109e1fb40238233200608b417d90b3187908ceb798a9314be403c17d8b3281f717fc2bf81e726c60bac39b8f150a9e023c3008017294e03ec54c8adf046611341218aed2c221b4489b4233a6c63c5454c8313011e15fc39b82eb0c02005ca538adf05ce1ed4162858311e623dc6618ec9119a1f9448390e10c062bb436382330f16290453746038c4e1fca07dc7370ec225744ad896517ce32fc4858c290b0640bc22682432c221d844ad8cbf0b0611342c289651216438490889631d92257462a8b0101f62a5a300c57f26c60b9c17583c10e6e3c54045808f02161a14041844d0ab6160c04394a708ee23bc47b886b23ba126424e8c5d0fca25943ae8a9915be29bc4b58301131a295c2008a85035e04ac092833303c117fe0f3854f15764d8c78a8a8d0626279c50f857f05ce0bac1e08737058a023c342844d0eca258c4ad8859164232fc5a7834b01fe156cad9858303c211dc2f681e308fe47744018a63066b1fb4180971a83cf153c2f586010c06079c34d8f850102003c0088039007e0cd400d8243121a2464bba85ff1aa25cb474d8f231bc225dc71f841f12161a343d349198d0e342a2ffc3350f7e079c7c286030c02003c0088081007e153c00d8243121a0dd49ca869b0bfe53c42f583e712d61edc9d2870b21e638fc7768d252ee90cd6301860103ce00447c2800f0bfe53c42a785eb12320cd45b78d512e5a089e2a782270d351e9e84c84b4844f027c008800f115a226c01787611a3e25744b1895b12ca2f9c5af8cbf121636242c28d270b0645748708c6317a2478422f87a7204a10d4113909696df) (ReplayFast.packedGroup 6 0x31cc2f684530a351ad662c8aa90c4e1b4435a4c59a36e31642178ec518e6114ca9d4bf7adde5ada3c8c7350e16459c5be801300225dd47c0890d0da24cf47c59283083e5b5c29987909793459c0098e3f1b261d742a1868b12c64204b6b45ffaba600940c182e916ca1d745fb895b164217fc0d78617035a4a0c99080ed1aca5bba5b2caab085e2b7a2ffc75d12ba258c4b2896717ce233448587e52066188c6a485432362466c53b42e995762ae4b80906115690b9e34d8013002238fc79d977481f715540f3854f01f6006c9b182eb0a9e006c39b808b011e56cc33e868d1df508ce2268ec481f708cc07d909e854b26a450f8abd151a2ae41c68761062625744ad94651f4621bc59086df0dc245cc1b642338a9e0a9411980fb0aaa2792119c55505ce0a94174823301f62a3c56185ff15890eee1dd84f11a2e4af425845ff8c4a2c02173c1e705d21ccc15280fb26c6495417582e70ab61a149fc86c702aa1b3c2aa85fe937329dc7628a7e8bff0b1404789ad13d62a3c23b875d0d22258c4b38a651d921f9488f830120763ab2174c55505d1158e3b0895d18aa21bc1c78e1d14ee486453f438f9516486454942e9854a03ec0f38a8f05d22b14a518ac685d32a3c04793630e6e0bac2ad8313294e1d8487f9334854b26e42aa81e70bfe0ba407d8f150ac61d844b2890b12b62c844b18b5f1d92257462e8cdd058a023c4d68a2313d62b1c53d862d22d20c2c334865121ba231456184391542150c827918d08aa0a948fd838f1f0923163b0895d18aa1b4490c9061118a49ec309910e8ac7079c78a80fb1f990ba62a790b101f70b142a7857f01f60ba42b18ae7000e33745b24b9395e62bb431685c9146e27fc4e08adf2052507485e8973062e0c54661851d0d3a200c50688ae96cb2bcc5768abb146e27fc2bf8d092ab24fec36985ed0be225d43ed893111b64d0c7ed4a2d831a0da22b1c54f03ce03ec1748b65145a2e4c15c8bc90ac6303e3ae80e912b9158e31c82c514762714501875d12c6256c7648cbf0d3a158c2f68b07248619862f6862f0c6234bc07e8ea31bf6198449d4bc995d203a44ae957e945b15fc4d48a1f13ce2adc55e8a8d07861d841c693b31c8618b45164b9397260ba45b2854f01f62f246e1979a97931d744ad895d18322f24bd08ae09727153c17480fb157a079c28487330f752dbe3ae895d17ce30a49938d3d05560a9c4534b6581f626e60f389b8963724ecaa64b0395d24fec57249b987c653a234ec5f12675142655c8ab7143e26a43ae86d30e1a25744b18c19125a3b245af8e9b2bfa3f6c3a6874b100a17342e782a30a12375a174c0fb03ce41ea123c75d12b632fc908895d17ce30a462a8a2f15ca2b6c5408b65222503ee17480fb0467022c04787330de65a6a07dc54f0afe03ec123800705d21a743ae895d12b631745908233294626e40f197b9041a5eba4dcc1e72b665a643de82eb2b5908ce2a7857f01f608cc003875d12b632fc908895d17ce30a44b18b5f1d9218e41628a171fee2a5c23f862d0e1a2ea4402893b1606161234eca9515ca27dc51789b9058a1d742dac95b1642258c764895d07860c4c635834b111603f407f86330c6a34bc4258b07045a14ec93142e98a9e15fc07d8247000e1d744b387e512ca242c4b18ec905d2026c04b8099236e285c3aa862307865452174c2c50a9e15fc07d8233048e079c15c800705d21a9434e89270eba256c65f921112ba2f9c6148b2112ca16d42f885ed0fb6200c46d8933131317b41e1937900062902499cbe718522a4c312900f2bce0074419c3151442283421488328b6b0b142a7857f01f608cc003875d12b632fc908895d17ce30a459085b4924f1d744ad8cbf2422259c3f28b2112c63b244ae8be7145e2a5456d900f07860c4c6d48c6b0696294c10c80ff01fa29042c186ab0a76114c28b8d210ea62a9c53582f300960d4c13646ab98522dbc583469d8eba25745f38c2912ce1f944b2890b12b632fc5908c5d09ba1a7435580971426353450b46ab8bda17c4893875d12b632fc908895d17ce30a458395e7124e1aac53f49278eba259c3f2895b1642258c764895d18ba437c6a2928d0e4608a4635469da42215fc81785b58b065e5c7be44dda24e28bc54a8a81078631ac6b3838721be39145208d4b0b050ba607d95630a9e15fc1198247000e1d744ad8cbf2422258c5af88cd12ba2f9c16282e9175213745198a9715ba403c6f985b50d3a17c4583895d17ce30a4355c3c31a151a7618e8a3312b632fc908895d17ce30a44b2890b058a438435545b58afe1d744b18b5f2ac6256c65f8ba9242225745f38c2918aa0b1465d8e2289bb08cc2a7857f01f6091c003875d12c62d7cab1895b197e0ba45d4921112ba2f9c6148ec9058a1c348db84dd063a16d42f8807d0fb6211446d8d63152649a436891768b6b1d744b18ec90e1a46dc5af8b5b166225745f38c2912b632fcaa644dd8afe1d744b18ec90e1a46dc5af8fcb2ac6256c65f8ba9242225745f38c29058a388c2f887db160e236c6b18a931aa629d2174c75d12ba5a4454a4247846603ec16281e719ba091c57685ff150a0ba42ff8ae719ba2bb42bf82c5011e13742f885b514de303c5428a6f13fe27045f38c5d23360c04386830b13ba422471491b11c1916d6576823f087216d226ec5ff150a))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac76041219352287c4f38ab115725c0454f8a7914c6348429b830b1ace2e3c38990890daa2cd2033c05907ca03ec03381210e6a003c3c8412188c601641f28067077e153c07d83c105d20d8c3bd84ab063a048456f8a2b15ba26d4534875d12ba258c4b38be71d921f949948d55095b416c36a86d70b35048618e83e507820d8c3bd8121138227fc51b916715da29bc28386270da235544a1894b195a3c943f286db0c8a4ca46ba84ac82430c741e083630ef61d744ae896312ce31545f38ec90fca46dc2ff850708da04844de89fb14da433c9948f8b0dce12b2090c3ad1bc641845a381e30a66107c181833716aa047409084b2895701641f28067077e118c1e096f109562b7c4f989b514d2346453f875d0a6e25744b1895b18ba3b2459090891a424e8c6b385448957118c02c83e500ce0efc255864d15d912ae23181e700b20f9403383bf0a9e03ec1e082e92de20d743ae8cdb12ba258c4ad8c5517ce3b245908cbf0a362fdc34e92110956466c18584a514da56341a483990a8b087c8d844ad9ece166c17a83fa88c7079c02c83e500ce0efc2a780fb07820ba423189c113fe459c5768adf14de1c4c31386d1060216e41d6831d08da141c1b1877b0d0a08dc0ef81db095a0e041818531017e14cc2a28d2b0eaa1ce4218894312960a5c79287e526523d9a2dcca6f060227fc4e08a851eca4b6c450894307320e6c73f446380b20f9403383bf0a9e03ec1e082e908fe0d8c32f877b0eba258c4ad89671d9232fc3f285b9063a1a8cbba8ac3145627cc56e8a692d26141c34e871320b60584200846300fa185c44c87550dae0e9a351c5b9063a01641f28067077e153c07d83c105d21d744b387e512c621644ae8be718aa0d8c3bd85ff08da1a8c4de8a3314da4ca482d900f0b361b9c6ba8bf320861912351c46d0a0e0eb43ae89631d9225744968c5506c61c4c31386d11bc62d1c36d93ad03c6107c2148303066e02fc1b096f5023a12ccae58533038e1d5404c82a11a3e172c02e87fb11b6219cba345ff87ca0f041b18d6f001e004cb6b889b265222b4486905b201e397c6f145b983ce01641f28067077e153c07d83c105d21d744b387e512b62c844b1885912ba31745f3831f0b725dd456189f315ba26d45348d1914fe141c9948d670e264224a1983488b731d741ae89670fca256c590895d17ce31541f283c10a36141c2558ac7094a29b454193291ace0e6418591f71f2e34b2255c75d0da2157404e846d12c63b242a7810b2b961a140ef84ad095614c2256c5c1098a520c1c044ab8a6612ac2568ead2b2a299452e8dc11485146e1f28d6f001e004c86b96d71d6e24321dfc0fb0d220272174c3630ef62aec4d48a1f0d362ae455a86d11bc61d7c4b1895b12ce3b2459087e51aea0ba418e89d914c60c0482d8ead02c215042cd42e994f2524c9d1821928c5019e02c83e501f6153c033870b0e6a03d600782e680cf153c1748aff01ea146c2a780f505d22bfc02c83e5078203ec3ae896312ce3b2446687e500ce516c78b8cbb0aba3aac33d95e3089a0c0c74680bf1a3e0efcb4987c8877f3b1453086d11f15019e2a78aff075a16ac07d80670d4503d62a782e915fe03ec02c83e50bfe516c28383c101ea153c0f382e915fe0c742ff80fb00b20f94a2d8f1707821dec3ae89670fca32ec2ae808916ca3ba480983bf0b72502a5b2c75d12ba258c466903312ce1f9442c8be70a0e0d8c755867b043211347628e8d201e269453087132652389c7b34aff95762ae455a8a9f0da227645c78a6285d317fc2a780fb00b20f041f282e928b6141c66e80f5938227fc51b8ac915da2aac56f8b6515fe4864ae985f1123a172c2e3861501e933762a780fb03ce01641e083e505d2516c68481c10b561d744ae895b18aa2c8466e805106ba4f8c67c4d098286176c77485c299f3394467c86270da248648088a6099bb0f94a2d8cbbab96329e1188eaa8bff153c2d5805907ca03ec35185ff075a2764033cca70702019c1818337017e0d4c65d875d15da2b7c5b286270da234aa65dc95d12ca315462992372e6248645508db11491329e0a1814b0382552c12f826106724f8cbef49d9875a2aec5588ab9156a1d746f1896503c6314c3c7c303066e02fc1a986bb9b62292a2ffc1e70d46153c2d5805907ca0f0407d82e90ab61574049810b13b208c4342844d0a4a0efc0a1897d06f207040f081e304be049c2ff86b595922a146e08a568bff1d744b1895b119a2c847468de319f110b631386ba85d32aec4d48a1f13ce2ac434d8ab9156a2a7c53c875d0a0e1b4499e853712b63e242168b211ace4a7202cc1e70f7a1cd402c82e90d121e3a174c0590aba079c3de870b0a9e03ec3c8818302923a7c91183bf18560e0c1be8305097a09c40ee81df070a0ec47d485ff24920ba22ffc69105d35bc4b0584a5214e1d7466d895d12c6256c4b38be7125a3b2465f87e50d6e2fdc90886d70da2466c534905b1a420f2c8d840598aba156c0f387bd0e6a1c2c3dc80fb0a9e0164775807f1792052474f838306fa07743c6865a80b3079c3de87350ab61574385854f01f60b9c0a48e9f077e30ac1c184bd09aa09c426d82e900b2146e5768aab1a4a2b7a02cc2e903061d744ae8963189a31544968ec9119a40cc28d80590b9617fa28dd1b70d6a2b0c4da8aa50a86) (ReplayFast.packedGroup 6 0x220c4408ec9114205843d385410daa1d5213acaed15320f0c1898a3713fe27040c18a850ac60e1c5378f5b1c8a0c0487a894d230a228c319863504ea1abc7648b2d1c72432a156c7ff165a03f488841fb83f60c4c02c806703ce03ec7da83430a6e07ec1e1876112ce1f944ad8b2112c63b240c1865f18d60d2c10c803519ca17fc38582ad275215143d784ab08c62992255c76112b62c841a580ed18d600d44b387e52de6258c764895d10de2f9c0c19329095616d413b851b1a910ab63b089670fca060c31c865f0ac60ab496a8a7a855b1d844ad8b2118d600d44b387e52de6258c764895d10de31745f39329095616d410f82ad14b90d0e007801101263ccc3858689179107ee29b876112ce1f944ad8cbf12c6216476480670c7201640f38fb501f6277c50b9395151e165418591270a8a156c2ae8a5f1186081c0fd8c4720b6291c1c2833d017e037460283419842442a0fdc301062a0d041e5834304961614946916f108207ea2cac0fb00b2079c7da939503062a5c54789df134214dc3b089670fca256c59089631d9225745f380670b724ca41a482190b2a151452f821f0bfe1c2c7f645ff8ab6529a2cac76112b62c841a4895d17ce259c3f293290306285c4ef89a1197e317453a85631ae6297c10f821b0b2a331439145b983062a5c4ef89a112c63b241e083cb0f7a1c2c2ca854514be35546908a090d9e1b5c34486552362107c9a845458d16208493e85451d6916560c189df1342258c764895d18ba2f9c53a919b0ac63a6452f45638d16208475a813f184246ec8904545827e308229bc54f00b22a341898ab9078603ec0f38fb50d362ac44f38a1f1352019c31c865f0ec225744ad896718ba21bc59087e506960d240768219055a29e49d4855b0b6a529c13b8d490f5e146e1b881af025e06b2231c30120b6087c690816120110ab61c38d4521ea0b3c1b540678a9e01640f38fb50cbe03ec03389c113fe28dc8b38abb15922bb456f8a9903060c4c31386d110d220ec5fc8b51201e4864090c313107a24bc434886b17f21d643f2888707860d2c25280fd0d661ac413b82790b2a22bc35540678a9e01640f38fb501f6019c09082ad0306118c4fd8a33158e2a5c56e83c306261d844ae896312b6259c62a8be71d9223345908cbf0fca403c1a4964f265208642528c59155212ac025869106a6538a255c3c313f626f4536958d20b6087c80444a586260f0c7cb8cc50d55118e07d81e71f6a0ab40c18067063a197c3b0895d12b6259c5f3886f16421f94231870b09562b0c5498a2b13e626d4aa284a489571d844b18ec912ba24b43688de3267a41848db84ad0e9a355429d82a105f2200c3ed884311b607dc9a181cb0d6d118e3b089670fca256c590895d10de2f9c07d81e71f6a0ab432f87bd07825bcc2318ac3152627cc4da84a5a6520c4c1a583490b6a375407e8277044a18cc892837088c70f043b0895d0306189c25682e92d1e2a3a174c76112ce1f946f18d7512ba315436893ad0db65bcc4ad8cbf12c63b245f3932909662ccc3898cc5160d0ab6007801300224e54bba83130ec24cc44864121951a2ae441b8ab480cf153c0f38fb50cbe03ec893876112ba256c62e96a300ce0ab4385812108c6060c17484ab152e0e1c25286910a6d12ae3b089670fca258c764895d18ba315486e84ab1ae65bcc28d42e9a24e257462e96a312b62c844b18ec914f629d4b778a8313b6284c1744537a24e1d844ae8c5d2d46259c3f2895b1642258c7648c5521ba12ac6b996f30a362a5cb2797b92e9a400c02581e305e6501a28dc9670fca258c76484ad09662b0c549974d05f216d2259c6d120c2269c3a644abaa8a12b425583c3152d12b601b80331bf627aa255c6d120c21b743a682cb2361118e007801300224e54bba90d723c62432090c0670ec2257462a80f5030604841e183bf871e2a5a156c54f00ce449c3b0895d18ba5a8c4ad8b2112c62164764865f01f6079c3de83c107ce060c09081a9063e3dc4156803514f629d4b778a8305d34c6c2da42ad86ba1d844ad8b2112ba31748938f71043219f434289e9093a5e746498d5d24be2a5a0d4c6911d9e19c2090c0670ec2259c3f281a9024208fc87a82ac835329dca9a842f14fd04863b08963119a40cc4b387e512ba2f9cb798121158e2a5c5148add15525d34229900f05f21aaa090c76112ba317489390dd12ce1f94b798d7312c6233481996a310de31541c785632e9a0e1c6a282f906d60c9c8d88279018e1c8c09b8711105e41849c740678ec2256c5468ab9156a478c53c405981f6153c02c83c107ca019c46e87af0126524428381a905d20d741df81210d6a2aea1dfc0510b564f8c0e081750aba042c42442e98a9e0eb42ad95cb040e2dfc181833700fe0d84943865a824316ac1ae875f12ba258c4ad896717ce31747648b210fca0484b7982e9137a27ec5638a6d150640749948d672746503410f943285d31d7c4b387e512ba2f9c1b1877b2de60ba453b899d14ba4ca42568b8e85d31d7c4b387e512c63b2402882e90e260be43a98401035e4f8c2a181bf14910ba63af89670fca5bcc4b28c5312b62c844b188cd12ba31745f3805120660ba41808c4720b610040b08399035e06dc9f18b072bd2292459986d5171d0ba6b798a6514c226649948d6706162c1c6b990b31666)) (q (ReplayFast.packedGroup 6 0x9d6537917d0d2e2aaa09cd19b0e1a2cc49d18e29128610e2058c30b18aa2b9c51b89c115be1f5463786db01fa031c3ec81390161028639e924b22cd019e02c8067158e2b943b0895b197e0284062c45f115d02862a78ab90ec2256c590896316be2b940628f4d100a09d411583cb014109d64ad8cbf0d3a258c764896512ba2b9451989fb137a2c1c40188911a5e288413a801d092e18e433040c58a9e2ae43b0895b197e1a744ae8ae5146627ec4de81e70e161c645838803102603143de83c1060e199c3318587068a222a13acbe715ca28cc4fd89bd2ac62b74445801d201e20ca062c76112b632fc4b18ec912ba2f9c62a830b220a3754330849680cf01642a781e7018a0ae40338a8f29462b12033c275095a019c099c75d12c63b2438691b70c5a256c65f8b5f17522014598934112ba2f9c614869d04562d8c5838585108224ec3688de31aa645da033c75d12ba2f9c61489670fca256c65f8b2112c63b2443784ad145e2a542da83c306261a74801807b0e260be46a4821f2652019c76587530c2e29ac7c28a8102662a9a13ac9a9143e279c55b8a8d0e1a371c03d85ed1bb5031602c854f01f6079c06289ad144627ac5589169158a1d74316895d12c625946138c551d922d7c6298a6516b62cc410c822b03620b0c283827514f60eb4174820d06060cdc05f8353149a06fc08a80f3160e42cc68f42e996b62b0ca9d86d11bc64864214917708c222a44224275a2d22b142a78ab10eba258c76481b116be3d343168c2714ca257462e89eb144626b407d830b21ba2314391827515850b0e39e924b29e109d62a78ab10eba259c3f289651216256c59089631d9227ac51189ad03060f346af94f11aca0bcc0798193149a413c550869724920804ae541b185fe1b5c3a640c5818a016416184ad0a9e339c3b2896316be256c65f896518a60ba476481b10e1a18b465e8ba904e90bee8c3840105fe3d9a0d8c54f19ce1d944ae896316be256c65f896518a60ba44b387e51d922f9c18e83630ef603ec0f38a2f03621a7428382fb09664ca41a086d50dae166c94e83fa89670eb41e08439185605540de932702965054106954a85f71d944ad8cbf0d3a28bc4b387e51642258c42c895d17ce153c67383ad063a0d8c3bd81e70e161c4c5838803102622543f68bc30f7a0f0499483070966416c62383a705560bec5c78046896729ac116820d062a0cdc5a7835314a50c1e3b2895d17ce259c3f2932912b632fc34e8b2112c63b241a4834f062e288407b80d11a3e30142e285c717a2502c94e86130ea90ba61d68ab716625a9c106878e8587031402c84ad0a9e0c7427782e90a0e1d744ae8be71852256c65f896316be3b24161934104eb1c348db8b31100a2d6c34e89dd1e9a08acaa68b0704ea24ea161c75d12ba2f9c614895b197e0eb43bd8a2f15b61a746f182c303c60f041e5830318562c1c05f816f0296347caa590b303e229aa174c75d12ba2f9c614895b197e258c5af8ec92ac61dec07d81e70e7a06c4925870d16b62cc45d49775236e55346db8f4d04560b0c8b7827590823bb2123c7bd0a525c0c18385c283631cf4925809e818b01640f3876112c62d7c4ad8b210362091c65f81fb12ba2f9c61486391d9203ec13a850705d246dc06284b315024d045ad8805166208ac58d44b38ec225745f389670fca258c764850712b632fc62e84aba65246dc614869d06163e141a08d730daa4a7402e875308021f2445d86170aca2f4496840c5a36e30a434e84390b96466c2b38a81018a118e4028b5d166110e68db8c290d3a0f2c58383410daa41021a0d1b718521d343a5932b25390ba60f380fb00b21d844ae8be712c63b245af895b164232fc0d88639048e07ec13a85071852259c3f2896512163174385870d0e263b44517830b1ace466c583880317860ba41a087bd07824e8c6b9822d216646c4015862307ee1d521a0d089104d0c1e738814318410ba63538dd484eb30a439e924b0022003c009809f21ae22b418593410e1a18b45ad880516622ea41158340848f23742a78ab714f21c345ad880513ba0c2c92b845f2036298c1e08697087239c4610878d02860df20d8c54f0ec2258c5af80590362153c3b0895b197e07ec6738b2112c62d7c764895d17ce31543bd80fb03ce09d428382e9048e46dc1838adb1a3229fc9a08b5b100a2cc41e5834196c6202a183c76112c63b244ae8c550da248643a682f90cd64a52123c2d90e1a091a174c76112ce1f944ad8b2112c62d7cb7990c105871d844b387e52de625745f3932918aa0d8c6f186db05d235d403c85f122263d9a13ac73d24965dd404f90d70d3a1b74386919b096506c655b8ab503621c348f441fb806e00cc2c389ea80cf5bcc186838720163874ba69739173a02a417c86330c6a2c2202cc1fb15da016454c83c306262b242a78abb146e27fc4e081e701f63ed4033834304ea4ea42a2830714de0c042318341128625044a5888110de1f94635834b07f6100410c80ed070a06bc2ff87af035a04bc09f8371184209c43cc8b3f041e0b0a1a0ca6f06022a641a087530a862aac3448671040e078432b86ff05290d0653783010786086411b81db200621fc4408be711420feca5f87c9070a295c19e80bf01ba0d042b6446386020f0c0f380fb0686060c38587130e2217fc58382192006) (q (ReplayFast.packedGroup 6 0x30a44b188cd10b2113423b85830b0e3b1434885ed01ee03f452f929d1482180c8f741cf83ce01646d680fb01260f9c18384bd0306156c1e0854f1352287c4f38a8d062609cc15c847d156e1d944ae895b164231ac1a5978b045608a407e87c7141a17b46e38b630cc620e420f9151039d0c1eb6495b084e70f9c0ce901504e60bee379978700fe0b82139c54f151a0c4c3b0895b1642600c63582190d0a19f423b8499093a1a44092827301ba2c44b6497ac85d31d744ad8cbf018a25745f38c291642259415290031b8e08ac33389890b050a961e183cb160e200c448893284eb2f9c6148a2f152a0f0c56d8be7265221bc80784a504ea18a4214856510721f2422c929c84eb0c4c1a580fd0fa60284418813706d1089e25e89a9143e2adc54683c306261d944ae895b1642400cbc5834b045603f43e38a0d0bda406c3178839083e412c0e7cab50776108c54f402f937e4e5434d800f0022027c189889b005e22b43ae895d12b6259c5f38b21197e1f949948da918d60d2c062869d045603f46e387f30949024e02c80fb0126328c500409380b203ec0e7805919460ba41f283c10a9e0a940f380fb00b2024c2cf8d51001e004c008809f113600bc456972d0ec2089c4ae896312b6259c2f68be71d922d7c59087e51b124ca43dd870b262a09d2174c2a503ce53a2152c05901f6079c65182a529e20f9417d42a583ce016417482a511ba1ebc17dd65311710a9602c82e90e621c2c15281e701f6024c3ae895d12c6256c5af8cbf060e0f9417d809e860f079c07d809310da35fc17dc80517ce30a4007801300225dd4062869d115a1894bb7947485d3079c02c82e90f7a1bcc9fb86c72e4e3e3a174c1e72496016415280fb0eba25745f389670fca256c25687bd05d2315c0f393f7078230a465f877b06c603ec6228d6f001e004c312900f018a1a744568bf526520c2c94e90d707f64e742cd8799052e2cfa174d24b012631c404f42a581f6153c152873117950a960f380fb0a9e492c62b869a81273d3c39583e517de024a13cc1330cb1091e3698f1d23aa14ec2a18435170622cc35b82770ffd02c65568d2515c102863fb8d3d0f9e0ab407e925080b3153c05080b1157603ec02c8ac9054a23bc57380c515da24844828af30b9228dc4ff89c104f218e4123897312ea3c9449885651ef21b4c57c42478b925154905824684f32bb43168af30b9227fc4e08adf17265074390897312ea3c9428e89310aca235c9a18b748143079c07d854f00b202c4152887f15e62bb455d85c929d20f04174831d01422a641c68c2512e625b479288890ace2b244ff89c11b520c4c1b6836b21da0564054827920710ba602c865f0a9e02c455d8af30b9203ec152889f10fe2bb45428d1d12e625b443a80a115320c34b9c8c6b0786189c31a93b0854b2bcc2a78abb0b922f9c60c85671a3a1e0c3bf8c25017e2a141c2902915320cf415282072b96459a152c14907ca0df2127c5c9271504e69948138848f1e0c3bf8c63073e093a09ccc1917ce403c95d84290fb21fdc40b8a2106962d3c07e80d08267081c33840b18a9e01643ae895d183202c48868ac68163153c02c875d12ce1f944b2890b12b632fc590896316be3b244ae8c1917ce02c43e28139160612b4614813314665d645779663018a318c12383c126524c5413a8719100634b42128a211d4d09d640291d527a63a9a123c1e70f7104e62848abc816301643e2854f01f6079c32f87b50f721c2c1e080a1054a0f9c0c1875d12ba306405897592cbe2bba058c9e50eba25745f38c2912c63b248db89670fca256c5908c19095a19fc31c93fb1536490c2da83130c6618d403d82f91a924ca498d92510ea618647c286d501fa4094ac040a180b21f140f387b50e1631dc2a780fb128a0d0c007879101e9019e0b0926680b3079c07d805900ce153c00380a10a0e2b245738aed146e27fc4e080b110fe23bc49089410d3a27745378139150a0eb43868b5b24163d344028247141a055405283172a964c0c7e48ef482732bb4573854f15761a740f380fb0142141c51b89ff13820c2c09c88eb10f64374123c70d0362482c8d88b070e961b5459941398a0e466c185869d0e1a10e413a40b18a0e153c0038ae7159231545f380b1048e23cc47b8cc316be1f9448383630a9e2aec4ff89c10ef604e490585f1036e0f3487082fa848f2b9c34e8139950a1c342a78abb146e27fc4e0824711063b245af81b11f96482c4028803160e22dc859813925a21592161c20d06a60cda123ca8506c6153c55d8a3713fe27043bd813915be091c1e082c302aa172c6108567193e02fc59f820f06050b0e3868275062e0c5423189291c521f944a181b1068244a436a82f90b360fea13ac70d26060d240018005100a08ac8948e29128606c2123cc2b028630846764139875a1c343168a3713fe270436892ed0c8a29bc0f18303066e02fc1a9856714ae172c0df887112860d02058cbe70a0e2b9c3868ac90a9e2aec51b89ff138202c447988f71d922d7c44381b116b6482c7a68d67141a1b0c58340b19592153c55d8be72336141c573870d000e0d8c51b89ff1382079c34e80b10c7204e45378275048e0f0416188831d922d7c0d88341241646c436a87d085870c2c62e8be70e1a4c0c40289291c521f944a184aa8273088c4ee8b610271) (ReplayFast.packedGroup 6 0x3c942b28567083e02fc25d833d077a151a173c4a110fe3cba170ca2515dd0a569d18a7484eb2af455c8a8d156a0826189862721b503d6017800719320204046854f06ea006c07d81e701ea1c2c2ad855d010a11dc5fe82090b8a5acc14a8275025e170c25e8d0f055b25042e49574852b1f7455e42098e160dd464c827301d6006c1e18275044a04bc25e85c31fae0a54a1682090d020864af1828109420a9643f9002850358ec198421799320a02104c70b19321da433a81e1042e0ce405f85670412239c1c68ec92ae90a6e20c8476850335c44a3427599322cac058c0b115dd09ce55e97011e39089664c8d0f12823f7caba40f5800e0204046802f0a9e006c0f387bd0782069c2ad855d17fa11dc02886850cf6578c3b387692f3a34d463640818102001c2a7837501f60f9a075ca9315363c8c5454081800e153c00d80fb03ce1ef4385873501ea003c009801100f71a3401e402f8a9e001c00d81e70f7e2c7c3dc8c770e5602040d1807b0aaa00ba03dc687227e0a6c75a930f19ad00be040807b0a9e001c00d81e7163e1cac3df8c770f72156c2ae808516ee08942e285d901d6595c2a39419005d03ae59f83b3147900be2a780070036079c58f872b0f7e1ee4040870b0aba156c042807b16ee09cc1ba802f00a2071c0ce81a70782449c85d8b3f0bb60a5c075962506b604943b68681043209d4b498c3914fd09d6635887f110622144408be710b221ac4508c29201e159418f81fb265234f4214842f165a42ac53b427386ea2ae45468ab52e02582c53186d10e96089c4a584bd0fca56c488f83851479089e55c8ab52e0210242d9408180f6153c003801b03ce2c7c395870b0f7e31dc07d800f010224645cc82e680f7153c003801b03ce2c7c39587bf18ee1ee45be86730aaa068c3b7855b08ee123c03d922b167e3ad203dc54f000e0dd422681e70f7e1ee400d8b1f0e562df42aa86730ede31dc2ad847721e6009c24a818307821c2c32f807b02421714112c7930f2e42bcad8412188fe024c1898dbf21fe232c4458be3113e52fc53240938626293452a8a51132a274c50586270da248bc218812080f72a3c54b8a93148e1b4407b8dc10b0e29d44798be31d925eea013cab1151a3d5c013980280b30f0c03d40078aaa001a017ca9715263494545400783ce0164049807f00b2024c0f3854f005e001c39587b501f61f147a79167034606742ad83c10e562a64564854f15760c1c25e84cd04e6089c1128a84844f4a8cb6497ad1622060405f80dd245908961898ac9070e3d6c1128e45044d09ce17d8ade844f0e1c62e8325064e2f9c51b89ff1382403c4c68a6f03ea07b44958d3d2e3e2cb4978823119c620e2112c31310fe227c63590f5043229bc33e94af0d0900be0178059012656644cf41cfa3fe471c9e0413986263d3440282ad165a08ac1ea80fd06a100be02c81390a9e00bc04986a503ce279411281cf05723c146078227153504e62a7802f0126016435280fb039e04e2127c71923d104e64f28f05044a04e4113c76112ba256c4b38be710de2c8465f87e5185207ec062869d06260f0c63596f326520d2c1158229160e03f44168a2d225104e64ef8a1715365acc9ca8a930ec2060c312895d12b63b0460c8cbf08620314127813907961ffc5b79354844b2af47218a8d07860e349d941cf805e01640f3872b0f7504e64d089df142e2a6cb598a930ec225744ad89671a3e2f9c59087e502723622017c1e700b2024c017807f8e625dca03dca792326292a017c02f01262a3c02c81e7062601ec3b0895d12b631745908c6b043201fc15c828110ee425453d407f8e5617fa03dc02f1586079c02c80930eba258c764895b1642259c3f2807b158a18945808a8e80f72a3c18989eb135a3d3c39583c10ab631ac10c86850cfa11dc34885bf14ca447c180821f0712019cb6487550d9e5eb2017c05903ce024c2a780fb00fe1c2c39582b900f61bcc14088771eaa195489381e30212107c94c84370ec21b2c017895d12c6060c5f38c5d16be073c2b285c51f1e0e142ae8325010a08049c241cf956e3d34113407b80b2079c03f872b0126073c25682b90e161a943ae895d17ce30a4139831312b632fc34e89670fca2c844b18ec918ba0f0c63596f326520ba456d900f05c201ec11282a504e90b8649384dc854b30a41a084c30dce41f2139c75d12b632fc34e8b2112c62d7c4b2895d142e2a5454980c5100a51d41528b5d062e3a9a0e7c54f0eba258c5af872b0e1626a450f89e7151a2adc55a90230cd2117c6e3407f8126016407d81e71b5a156c0e7807f057211f4170854f012601640f380fb07ce1d744ae8be71852259c3f2895b197e2c844b188cd10b23b2425682b9060e12f40c183c10d4a4ca4b79827305d203ec1f3818304ea071ca674273952a2a4c0628df3201e4a7454583bb1a2e297c02095fe80ff024c02c80fb04e61bcc170807f2f0909ce02c81cf1b5a03ec04983e7060e13342ad83c10ec2256c59082730cfa21f410c93a320060d0c53a42738ec2259c3f2895b197e2c844b18ec904e60c4c635834b043203f4342844d0b0629047b98f970802185c3a942738ec2256c590818304e6090c10c93a3069e29d407b8343a546291c2ae96c92bc61e649bb833c84e71d844ae8be71526403c4b387e52de6256c65f81fb2652)))) (q (q (ReplayFast.packedGroup 6 0x180c30585eb0b864012305c7a1130225fc7838c191b4e1aec5584603879e55dcb868c2d103d16e619e9619070a217466a897f130e30643f28da70b7104be20f8af7157e0ba409745ff9bfa29322fed1e5200516fe0df8a4a8b73296488c8a9a8b2b272c08d41c1861616520ccc199038116de66483cf0b6b3c3c4c04595870e438c6a6458fa0ca464a2b5d2f10ac71b94a38434186822b62191c3851e4a32b42b48565064617146d091088a8b006c56c453799863a9228dc1f30dc649b2284c45108aa2c22277c4b70976147c230cd010a8d0a86203846084832e2c3a6949905420904a7c44dd8c6a222a26ac39d2389130e98794c889671a3c3b844ab9aaa12967358b0e89432afc9488d3a893b3ba426a44958ad22afa231c07118423b4a22fcad715a214fc56744598c16001c30844398a06178a072c00701c910861ea856688131d7457943d5a0da2b5a1dec7b315990eee1888dbc86d31a2432a435181560594594412d9b02014407183570b4e5164096434584462daa1a1c8e717ce2334482848d2722188a1a0c2fb26de006a17dcad9140a4a3c1aa8a89157e0d6452d8a9d070e2d242aa8acc8093296c0df80f7147e281c4e482fb05ce2a746d483ff12d621fc4428881017e17b42f88c5518a621ac48588a10232161c6a494bf07fa200c5838a73070a05943f683550f4e012419f84e70906078c106864b15c50c1e19c93cd01c60afc03842fb85ce4a3a174c37515b10b9e2a78a0485c308b4425884f1a5e01f42f684590b050ab63438eab294d0a961ce8301271a0fea14ac00715210a46440917a84f32a6475d8a8484eb4adc32d820f040e0a4427a807084e72c449d74247800e17f42c78dec830f06240c342278c66222a112c0410919085e0db8cb31abd079e55f97c315c5074e656921882571a2c93e40fb8dd24d1a07ac38506f903ae103806481271cdc3da40818c4e4b2a003c555000d00bebad8a74800f001c075854f00361a1c040872b20920dd40f3855b012611dc33e80fb025608dc0ed8659083e077c36386cf005e03d4694885d1f8604be2e48f2110b903d600380eb0a9e006c34380810e560dd40f38f4f0cfa03ec095823703b6196420f81df0d8e4adc36794d10b6e0f9c0ce92c904320f0401783b9030202fc09780f503a65acc1c68ebb0f0e29e20e9c56b024104be1e08a71150e0c046f789568257153c003801b01021cac075837503ce3d3c2ad80fb07ce1a1c33e82312c1903d64708f25164225cc98c829481d715542a7800706ea03ec0f3801b01023d3c395802f07ce156c1e080eb0d1a19f410c80f52b625834266855d0462077c0ed86c70d9e1c2403582c106620dd48938e0302565acc5e082a48257380c09589731ea504ae4408f2e81eb3f5c492810f0d8d03ae017854f000e079c00d80810e561ed41ba8f4f0ab60f0435280fb012640541f38477033a090c33d868f0ece1da47e98051025600540ef81db29a221743638d35099a1b3c89395650e120a5c2e48efc81031554075854f000e006c040868706ea00bc0f380930ce203d410b85c52eb23ad409796b321d2074a10bc54f000e006c01780810d0e03ac33880f506ea085c367865703c6081c0e996cd2ce64d7a10bc54f000e006c01780810d0e03ac33880f5038e18e41ba865f0242074c3bf897312f23c9443a88810fca085c1c682251a5209e44a7841f1bc1089689383c31d4229749d893a2842f362420f865904f2078c8228a7483a72a6c7e18a7106260f0c5ff8301150e0e1c4ab94cb230a086459b4121957a2a34531838d1d42074c3c240f584620804919865703c2140415a870681d7079c00380930a9e001c00d80810d0e156c2ae8eea8127153c1ba8fb5003502062aa80070102060c017854f06ea006c0f380f50f721ed41e0870b01d61a3433890f301260ba442e85c917c63f0a049cc9921e611fc385865f04ea04847e18fd512ea25e476487e52f7645240494121993209d434690f32062197c6ee8b77224e125409082e081d7153c0038375005e02040f380f50f72006c3da8c990e16023407585c52b6212f42ad855d1a1e089c5fe82ac81d7153c003801b03ce03d43da802f193202043dc870b06ea060c046827301d6156c2ae8bfd044a12f4ad88fd7285a085c14081e301623f544b9897512ee32b47928ec91262242c49b856528ae5d244f98aa50842091a0d4c68f1bb903d62ae81a90f5e1c2c07a802f000e02042a783750036079c17382e917fe217417d85c91c220d547e142e985d25acc42e85c91ec50b9e2a7800706ea00bc0408c990aba06a43d7870b003603d434681e704ea0b9c5ff82fb1c221dac9df83551f86597c4b9897512ee3c94764890b0aca107c25d85330ea2188c1808bf085cf153c0038375005e326413a80810aba06a43d7870b01ea079c89382e7025e0bec6ac84a1128e5d5444f89412cbe0e34b5b896d25ba323444483c3217a3a848ab8b4b0c4e29a217dc08d020e2eb40d6806d02f2245a174cd5917fe582c2e4894685cf1c2c64c82e71ab2251c595975485cf21741708b2b1ec50b865498a9b205a42f20d4c0070a9e006c07a868d01020234017837503ce1ef40d483c10346156c2ae867d0432578c17385c52d66245c03683bd06620b847ea91c120050b9e64c82750d1a0b9c5ff804d1a6a3efc3b5965f12e6) (ReplayFast.packedGroup 6 0x18140074651806600d43e545738d1e12fa2afc859119a38045e9848886631bcc3c98655060f13fc66b42e78e8a100a172d19d14cd09b65618c8915250906acc87b70a5e1ee206bc1530386060201dc2410ab209b456080d70f7e09b401d830684db035c3df82e68483035c3df803b075a15cc64f826d05ca090419c80e72fbe395c1c0828f11660dd42ab8672860f2b6478f8a4e8483035c172826d06ea15cc64f86cf0f7e00ec1d6831d06aa4efc3b4876b060e0cf419880bf2fbe055472b8381196e0df435f828f046e0f0433e88b30aae105c9538cef0482294c78f8ac48483401c1328981130632b47928f071e22330c76497312bd25decb4e93b9201e1c541204307875a0afc426821327aa0e0430c88a90032068c0368e5707da1b3404784d285cb035c1d6830706721dac17243078ae6327c37f86f3075a602c13683750d9e035c3df803b2fbe0e041be971304e20f0400c90d5040e077c3b48b7f0abe2e6c5688ad92c3e1e8c4bf8983125a3b247488fdc85cb00ec1d6980b009a15cc64f86f304da0dd406b87bf06720c0c3b482070ca622cc2ab841b200e1f4c25b8cab2ad2587c9128981198638a49c98d270ca109b62b98c9f01ae0eb41368c210dfa038c18383030ed6194c2be426d916215cc64f83ad117209b417288d5113601c438280e3051e4b7a44dc0d70076140427e854f1136013445687690975235606b8c9f0d9e1efc01d88d50a9a153c44d90070aa222b43b4904d2ad22f54ab18cab2c3e45345898ba291ab2c4437c80e329110b961d682e503be3e6c96f80e3162109b606b82dd00760eb43b587670b460cdc183804f03ba213437c829305ca09b245cc0d70ae6327c3df83ad27aa0e040d188b90672153c9d348c594a6374c55348b98702068c9df87690ed618641f6952d011e54142a8854d0a9e19f49ed93a7267e15f2458c573193e01ac15a854f115115ce06b87bf00760eb43c588c5261222c46c282b10ae60cf2458c28103ba0ac445988b902fa22c419c8769082e195245cc0e700e20ce496f84ff0ed2195206bc3ad0f2e22e406b8007118b175c50248b9875a1e543cb8503112a00544588f9f00e249fc05a93fc916301ac0be92de81af0eb43ca87970a06225498482b51b0a01c4140817d03ba4b7a01dc3ad06ae4ac419b833906ea037406b88a9056201c401d87950a061e5a01dc3ad06ae0ce406b833725620dd406e88a903ba22cc15880710f7e22c401d90071172022c1498b1109961b143858e4713023c941d6835706720374958837501ae22a419b81dd05621efc45c808b05262c4464f85c5118702fc45748b9829e32dc1f6837c916702240438085007100ee1ab833901ae4ac41ba85a10aae0224042860f007522a61d688a891631efc1ab83ad25620ba2457c567156522b61d683370672271c42680e31153527c9ea489b875a0d54a5e967706720c1c06d80e30df249fc0a7808b03460a4c9ea4899a00212e244ac3ad0f2a1e5c5d78c210dfe05ccb1d82072e252226826841b0d01221e575800715a121f67f991d321a121c61d9879486df3dac55a42af81f62cca03dc6f32341004e15d8304801f003c43e401198421bfc37983b11ec1003e1e780110026003c97f807a813f0abc134407b80722f748b3403f8a9255ea01ec2230f4635ec4c0875727dd00e6438803d1c7e0044007801329f601ec04f8715001e0044009803d1c7e01ec04f941329e253ec2f787a1130238a4a0994f1100a17bc01e8011001e004c456889b0f42326c4c08cc30b0a0dbc71f941329e20044009800f007e00e431297750d2612e42d48deb274900f6a0994f1007a027c4388edf29f500f6008800f0026221c46a868f0079221e008800f0026504ca7888b1000e53ec2f792ff21061e8243ec87129f513561e7830b09a921c6003897a90db01ac14393f88d3f45641e783fd08020a8c6a485430c421a7c311486990d22b5c00d8a052cce4f0c4348ad70036296455e867f15ee29c43e0910717722ab457085b9101521a62a6867e9093115c79c8c868cff19fc565466d81fa2d8c337866d0e32421a422c46f082e33ca41dcabf0b922bda409c813104d20e61e094be90670c040f983cf19920c2c71789812996086c6568875107a0e641cd91f7065218a45974827955e15842088a051545204e0038aa285fb1b5c17e480b8a86520486888d11e221f944a194bf0f3e42d23f9cab315ae0f5479147dd88de38f48d385231bd91f56a0f8ffe8fa741243e8d3e10d011f1e1068653009a12ea3d9c4ff067a58ec2bd85e28f232a3c3058881130231f23c7cacd0f0f296c4b58a9c8f0b3a4c3ae476d9a7a49bc1e5830b062a0d3c10f94f8882b4c3c0bf865b09fe1054b0a80708eb3289c0038a3e8e6f41dc4c246678602150c02181bf0c46241c48488571e223b24700848b0cce4692390d04908e64604343898f03b609545f046a3953a0c4c35146c39e622b4a35dc007149d18061c586008d6b4dcc36246b1954610bc567467f8cfe2962355c61d037e293a351c61715ee2b3452d8f4b15391a6e2ad855d007a08c4826467f95ee55dca3346759e3e2a3a339d00715b22b04a338a4e8cd7330c6f5466180324132326cd6b149d18661c0837b03464e1a30bc3cf251d182e8019639069d180e4f88ac08b732ab42178ae0825f04bc2dc80bf2fbe)) (q (ReplayFast.packedGroup 6 0x21f63b3858d0cf5209e2aa88270a9a0d6c3b8868718b1209e51e868f1d2e2dda2f2ca4f15a22acc5518a7d1846299a17dc30b05f5135e61c8a7e89470bec3168ad285f7222c4908db714cd002617d855500f61b3c3438a3d0a9a00241bf8ad115b2587c2a1874b127e2f5c6b08ad285f728f42a682fb0013435410387690011120e5fc885a85f715342aa868700f60704568837f05f6293a1bfc827153d0bee41f8a670a860c0485a894310ae3c4443e407b83821bcc17d86870a9a006c1bf8b310f7e28f42ab855900f657d48bc896115ca1b1c269874100da13d404582ef029e5becb8c407b8aae28f4379807b279e3e3467d8d571f1d0dfe2a682fb04ea1da486a8a3c85f707042a682898de6195443b8f552bea00ec8cf41c18aae070212ac1bf0a863b94633890712123c1c67584830235070612a81c10d2a21dc2ac95e284ab0704630869514021e7417d837f1e32095414483e905d65f3c0ef8c9707d90a260e08f1904aa0dfc34a8a3d03be0a246bc865685f71a542a695190bca1a54bee804f18c2128c2a6826b03c6135c17d45e58382153434a85e4940331840e0854d00361a5416e8ad90f7e1dc42f2c25516fd0a2663084a3224e153400d8695040221dc5bf8ad305ba587c66a8981107a18b456841c18d2a5f7463084a305120bec2a6801b14fa293c0df80cd03822a4226bc01b2c3e33544c088751965128e34a97dd026a0d5450042fb8a9a318400d8ab285bb0dfc3df8a2085131534630801b0d2a1564042820103c2068443b865916fe195c13882dd05120dfc78c859d08c610f4367878d04d21efc17d84d70926128c2f2961f197a003c29885eb244a25fc4968ad11d222b4a65ec13d1f420df40d38596997708c45d049c78f7e271a630ccbb16ee28f202cca79151a0e1c02c8c6111e132ee237854d275628f2659ca4f132a29f2655ce551bee06ac120845899474a4455f4c9b8a9e006a649ca67149e4aa4568458f8c2e2a3c5268a7b0b1e3322644d0ff0c4e2a5c8968a54990f0f245484c71a28e29fa636c7b703561ed2635ca9d061a2a2262ccab314fa2b3c5278aa322be299a62bd13d0b590c1e1838792988b0c0482c48a9875a0c0c1c080b502de22a261cca77243229e2616c00714cd30ae21d865a90172a4c545880b14bd309e1e283c7071253ba607c6f322f219943d947d18fa219ea3f1c7e31dc92cbe0df8b2e97fb001c3e193a897ef16742378c41009a12e221cc79708721e524f2c3b513c92fce5f98ae28e6f1cdc7e74bf3800e2b3a5f8ca7b14fa17bc0038a8896972fbc544436786ce3652598cb3116952fbe0038a7c97ab013c44cc355041a04ac13782bb041a4bba25cc8990972165c046942e8a4716743498e3d08de460429184b88c9f0064bf940098c9e0ed461080090cb52f4e1e18a9097970c045334bc9ada22b425e1d6871dd24c8a5e0c20d025630843c690a0974f06ac22c4ba38d2a37725cdc79320d21e525ccc25529fd193e3ca87971842193cb1d47b38f661e622f1c0070bc5036606c833c84eb22543799375175e00240bf8274972703640424b838dfe5df25b7c44d29fd11c6847877106b643cc3e98be108e2571a5b5ca3d0aae5fcc2ce918108de1cd425c4b658f721edca5a8b638a5e11625b0c7c1000e2aca5aecb5501b20504bea837c96ab0d5ca6a4b4b8de62ebc3c9817f00e20af420a91bc894b129485a4b378d1e5f72598c6f90f262da427f807a965f4b0c7724b2b8d26118a594c6871b552c6e99185290d8d2c0e08c811b014e0352580ceab0d024134ae38df887771d844ae8c5d019a1b9c60280cd22fe19041dd832d02d24b3a3b6c7172d761d2a157c8a112e64c54a2a82ae8c931b8c4c0897f195a22046618c19169e4444a1b945501f659343ab8315062e2ccc9678b070eda192257fc9f11e11109e697842716652be61898e1495cb1b1c29486ca94832904047828d06f60bbc54ac5570aaa29ae36386cd09ee134a520ca6b066e0ce44268a41070129ae535828f147929ae1bd838107da068c051800f0c0a1cc46ef876b0b2e14943664a4182de4fc251ec5590aae0212517c5a706ae03840944a2d959a00ec3c78a298092401a512cd8d0a89288679f856105f615845108ad9003628144c98ba6944328847b78abe94430d5478c8acd0ac22884803801b13260122510c3550ac215144c98f1900761e3a3f9c7f3159d233e7188a771ab2233a500cf19009d0d0e38a8543085e189477f86e70dca0d0c2b243ed87020dec0d183ec93d313d49b949e59cae1e524ecca7d1c1e293a4e3cc79137e0f941f1800e937f31e43dc94a50c0e003a4d3ca451dca29da4cfcd33149d266653b8d2714f526561858e34931317d48b1494d99863c94210969c928f08ecbb64945851e0e0249dd4e3011618f249bc5530aa202140fec43f2465027e0fe809f2d0911162228af2926708d47f7867c925f195c32a820f088201c2494ca5b0e1e2952493ce77001d2496047872d284923be27b937311dd2466396872f001d245e2ae890d8ab60212043cacf1bc62b4a042c085010d022665f864c810f0224043800e91ef1dfc56b48ef8d7a19ea46dcc19160e2ccc376877f11af139475648d5959a001c56048b9952a36a452948b3800e2b52458c313151d22b63858fb6821f043c366489b81e60f341a546738c0e) (q (ReplayFast.packedGroup 6 0x578c2aa816f02e2185c19e95d502ae1e42013c555000e153c082801b05be1a1c6f6844d04da28141568eb5027e003c49982070c2e009c0ab88cb2d42291a156c2b70a9e006c08282df00321a1c27e8505000e37b42268a050bd61164306819f027e55b40c082ad0c2e1e3c01380bf2bc644c43d245058032153c00d8687000e05c43c685c30cae18340ed956d055913f62a7801b020a09b434393a918190b7e343867084db153c00d8687000e19c434380192a320804653823116ee48cc3fe84930e7e0b7c13441058a9e006c15b8007140a04141368e570f3205c42e185550ab61834042956d12425772136c0070a9e281408282b72bba153c00d868f000e28142aa85b30ce2329c118873f0ff904162a7826d01ce0414262c4bd121909b60368e572d810416486854f01ce013400d8555295a01c408287970f320ce419e850109fa1da43b581db09761982082c54f01ce0adc2aa81050a9e006c00c8007140a52b40388813179e1a342aa804d038a16cc30b94c7145a0534282878d2c4a0cbc0f08219098a1e442f78af9191209b20a6c5491fce02340a648138a9e006c0038a050aaa185c51685b3102602345ac814c902737b439f844d0cfa331c10c84c48b67001c045860d0299131687f8af9151d0ade2a7801b000e28144098799104e127403684c91aae039c04284bd09e62ca415b44bd86aa2bea15bc0070a9e006c413849d098a13240428ded089a204c3cc8a051aae15542e085bd00da0e1425e83e9175a003c7268235056e28b43858cd51d6225fc4c3892d0fca16cc4a74827800e153c00d8a050d1e1a1caee882710261e4c3b4854f00361a1c347868d0f320e1400396c1076a132426280e7010a0cec2aa81db08ee1a143858a2d19aa261c3f2923d0da2253a413c8130f261da42a7801b0d0e1a3c3468799070a001c25e8a050b225b041da84c9098a039c042833b0aaa076c23b86850c2e1c2c5168cd51306261c76487e528ae38cc91e48138a9e006c00384f7093a1a3c343870505821e5c3b4909d0b23153c0038a052bb912762c88fe309391646294873f2f62022c2c847738a9e0dd234fc3590965024e3dc8c7701260f94007463d8f7e30ea2f2ca67007629f42f28acf1d6e24743f289c70f7e18f4527950d0e1620e43db45e5938e1efc01d85e48c7b299c01d8a7d21e62a8c3028acf0bcb165c2f2460586021b4470c8eb68bcb1a1c75784708b2f51ec6c286ff2775162e87d8a4e8ad7220441e862d2f5e2a5a190c5550f7e28f42ab85590a9a0c8428dca7d15b20dfc568432385d608ea190c7c106462b643438b7f2bc63b34385832114ce0f3c7de90b486431a1c5bf81e314ee29841858301079e532c0ab838506422a2a191cab315b2146c2e28acf154629f453383cf085e0c2c0f9830129960e141918799128642a228dcacf14ce29f455181f306020bec1cd842f0646270c47489430042031c4f78a270ad6361a251d1b915ed11e638a8d7c807b197c52e8a89228a0f3c01e437f8e2a0c2c1e78d7b0446299a190c68716fe578c0ee86191d990c261e78301061615fc1ce825f26fe4dec17d8957187e1e8c45081e3006a1c2c42b88751102263c90b832707c220740638ab485f70c2c1e794ca85e3554454a425f961a0e7428d897280271a54a8c40098aaa29f4009854d0aaa0dfc56c8009159e2acc21789b113de289c52781bf019a15a44758be70fca241434f40098aaa153412f81c10011097e1ea8ab315ae4d6c5274009802615342ab807b04be00245bf425f8a9a004c1bf855503c62b64569870f149e299c85a92ab1869095652d8d1119710856bb38ae88207367c52d409f897e291a009c54d013e15540518ad1147a004c10a81031ade18146ef87b50e1609543ab95630382128a12ac09f014615342aa8ad1147a004c10a81031ade377c30287b50e16097c17881c128f6171417d825485e32b4c5518d25159d097e2a68f42820715342aa801307822acc5488a4f20e629f2051c54d0aaa028c08142158f7e040c3df80a394fa3c941ea8a4f1a662aca009c09f0a9a155400986050f7253843df80a302070f544838973134e347452c8ee51559028e5688ad30c5a2b5cb9295d68027027c2a685550ab2155c51e847904be1ee43de87bf07aa004c2cb80ed0206028ca5a96fb042a5b344b989771e0e220448589a71b3a5eca10ac32114b1004e027876b0ece085439e82f11276578c0ef826f00260c14365806f09a50bc62f281e316fe316212aca5d148a199c53b42158ece1dac3df83d50e16013c04587331fde18f40f182150ece2b441ea95d70612204c17880cd04aa2442184ca631496199c54f425f947a162c303800f06121edc3b787731fde097c1ad43098a9a027c2aa8ad10c0e17ac3df87ad07aa1c0441395d706122aca413ca59150e383c55e43099026383c178cf7914a90ade17881e1056e0c22380ca3d29622a522c9c7310e66003a10aca59150e2af465a8aad019a095204fc09f0a9a15542ac855706b6316434390e716fe163475f409f904e26fc2a685550f7e17841ea92590a92013c2ab8a3d0d1e4eac5bb8231013e111c2c987fd26c63d3c3858b7d060a136438082690a0a078c10a8071016204f41c140b180b202c47a0965e904f28f441387af10fa248611887fc90fb209c3d7887d0aaa15341ad90e718b1) (ReplayFast.packedGroup 6 0x12bc088821901e913f63e08bb882232bdcabb965b0f4a38b47d940f581ea2a7441d8abf14b63a0c54440f582221724b6d85ef01e904463bf8973110204442f78a8f07b2182a088c77f12ee242c4b68bd712e603d40888f351fd112be1ae86870d02123c91986708937033475d43a988f60d74379804b0752126c00384af09af1f0487944af800e57ca24dc3a908f6001c02595f307520d74379804b0d0e001c2aa95d52b4a57bc2f781572c5e5acc54580e921ed0ea623d835d0de61bdc37a86cf27ae0ea424d8af30aaa356434d449b8de6001c257849b15e912be36786f300965cfc4b68bd7095e2a647e780072e41132679e809c895f1bcc003849b8f821a7a1d4ca87150a29e42aa8d591b4e17245f883a914ed11ee37986cf08f62a1c5828a7888f7001c379835d009611ecad28a9b15ee596c3b0895b17ae2c843d190030e160864a89447b8de61b3c0258d132e7d0d7600386f300960d742a786cf08f62adc574963317021e1223dc47b0d9e44ca23dd14f15ed0d762a780070de6012c00d8abb15e62bd454c8ae7150a1c542e4847a84b355dc574825915950bde1ed82f71eb9085ebfa8b930671049e285866e813f027c52240f5951a29e455f8ca301e9044653d8acd151e0f6407ac3931c49012e3b9804b0bd61b3c088854f01ea2aec6d3896d17ae001cba28af481eb153c08880070de6012c2f592b70d9e049c07a8e2509f903d60a18385128a001c07a81ab2b9615543084127a56e050c1e080f502221b3c7d1411189921bcc02592b715e6436451d8a03000e2bdc54389c50bd60554088876112b625944b38bd71642242c3f293ed024e0f3c1cc8e47187e42cc10b8b06824f0c2c30e861b030e310a088c5eb1476280c0038af7138a05543b089670fca256c5908bd712ba31741e7830b1cb64fb49d18c3f07fa35cc0e481b70e45012e26492b70286001c37986cf0a9e044448b96fb128a0a3c1e0838502fe05ec0bb85c30aaa1af426b8acb15e655dc58c80ed06ba135c33f8127024616ac257849b009619ec74444d789ae2bd427ec76110763a4a26bce251f465ab21aec35d0402078410c84d70ec22bcc4ff8a8515ea270451b829089af25744ad8b2112de36e457b44c9a56e050c37a93cb128a245a04ec00f0e5a0272262d51f2a3912f61ef8f970f5112862e29344893b10dc04244738aa217746c286fb2cd60a1457284d288e301440cdca2f06ae169c733819b1e05113e2a8808485230a449d144118b5233421c7c2e3075e2cf46c2879285c71e5c2ef8f9e859f273c21f878b1842037c2be42b7861607cc6e442ad8e5639546fb8cab18da0f8c49384590a4e2dea140cbb91e5a1a1c87d85a7199e11c48338b0084db006423987d2848f1a3423788ad18e908260d58082840b0f3c544402f8a9e00ba0e9c5a7020b0d649b7402f803600bc1ac899301cf006c058c55503a5016629c8b0e805f15742ad801b004e039c0038a05010a2ddc02c846f020a449c42e9667071a00ba02cc027000e006c3478ca7046219f439f82e30e16039c502949d009e54f413481e300b202c497e826d2dc5039e00d868f000e4f0c1aa855d01ce2d641238ded0b5a126c23492470109039e2ae80e70502170ca7384c481cf006c3478007093a081403680e704110a062ae97df0989082625e8084840b001c264849c84071a3c099c7c11bb9041664c810515e22a745718af710760822082c1052d8626044bf8cc318325784ac291bf14b2238c5654105aaee17bc5638a8f2db61c3c68340278a9e009c59f8203020a0ecc0994203804e2cfc2a7801b0d0e1bfc1028670820b041401385c50a9e001c50285910502449c1014281800e2afc52d8a21155e2a240f392848407164411f8105000e153c50292fd04062a5c50b8a8d148e268453a870f1a4a257c2aa89811b2a2a3a101c105000e153c50286170aaa080a136c70f1a4a1042101d2fd027e25fc4c3888b0fca189c638919314a904160138b3f020a0ecc2a781338ab61574140820301090416013826d0a9e006c32f8007140a04cc11f8b370d1e208408280070c2e0ab48938617241e260465684d7056e0e3c54642b78c2e483c4c08881274625fc4378875070e396c1b582b7059d04ce30b815702665752013c555004d0b7e8238a72856f185c3139019027d0ab64fd8a33137a2a5c56e8ab9155241fcb308ac70bde331c217898112fe40dc39b844f1e4a330c43785cb0b8e15a42c2915d0aed04165788a9d06260b7a013c0270a9e006c082826d03a71a3c34d4105800e009c136854f0036281430b82b7020a1a1c09982ad02ad04ce54b8a5f15161c3c841920e820b185c0828a97152651cc52f4105820a2db40998aa4820b128430b813f020a13f44c081d314d913f609f81051306261c76487e506021294a058d86856f001c013826d0a9e28145788a9d06260adc16fcae303ce54aa15bc007140a575400d8687055b193c338426d8a9e006c0038a0517fe356430b91270aaa5774b1781570c7229d452f89a113be2a3caea96b9027e1c3c4c18987060217bc8158ec90fca1f22013c55d004d05be33a8a46827f483cb304133894a29a2082caa5155251cc53040278a9e006c0038a05020a1a1c0138c2122421e6432b81331aad009e2a7801b020a1a1c15b8007140a09b416f8019004e2d6475585c30432)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1444082690432180c3e5403980720a3c3988ec303c20f0410c958b161505e607a8d810a9a01fc02586f30d9e2b5c6c6841d14f60f3c0bc441d95fe29f21bcca7d097e2a421aec04b15b109fe5338e6115a103d602580f500fe146a0bccb0b183e25b2085c3cf15ed03d607a817900fe1bccb1488732d961b3c025810b07aa04841ae91272f8e3a1210acffb0cb103d607a8179821601fc02586f30d9e1a4c0bc412d87aa085413f40f581ea042c03f804b256e055437986cf06f204b432c841f086e107423583d515ae3c044b98f252d4a25d4764897311023c94011865108f6159453181ef1d5a0c2c6b3931b236111ee4b98f250aca2ac2235c3d50705113e241824a883b156451e91d9128d04b602586f7256e194c1088eaf00721cc42358b7b09e212c201cc0150032476401c8d6f02590de603f86f30096042c1ea86cf06f200645bf841783c60e0e53e967d15ad0de65f08417211d09fe5748a81156e3c9c95f421587aa2acc56b856511c23c9465f8973257e26620e1c6730e4a00e207ac0f5021601fc02586f30d9e05e20d3c70b266503d6085859d0b521a4c379804b07aa01fc95b86cf06b61dc407a8eaf211e107c24f848f086e02140a081a707061afc5b087bd0bd627620d3c6cf07821ebc3d88e870a621b041c0838516c215944708f25164225cc3c48fb282f32b5c1ea8a6714fa2a8c18092bf025f3b5c6c3412d827a5bea085c07f00964adc37a810b0d2625c42d1843f06b6423c32c854d0aa2037c0ee857d261e05cc4a2821509624dcc23e852d0d99042e2a686f3256e012c03f812f01be01443678179025a02e408583b9038606044b996290b8a3d4c439410b8172154c2a880850216069cb7d41c39102299c56896d1152105e637992b7009601fc09785a701be1b3c0bc817702da15f421d8553010a2514b1488732d961e044b9897511023b2423d95a6825f04bc56040bb8176041a097cc93154504b606f85a7024903d653380f515362ba452c8ce9078658c207ac3010faa2a4203fc0f500964adc37a86f30d9e1b24096804d00fe4f2c09781c30d260de451e83a904fe17841ea87b516ba021420b841b254e12d43b58533067202fc5338ab31d5a43ac2b34379840e2d347fe95a3047509fe37a93cb1f421a4c02592b70de628f41d484590bc214ac2908b5d093a12d20e1c07f01ea1bd49e5812f025a1b2402586f30d9e070c7a387bd147a0ea42f583d515ae09fc1bc8a531bfe2b121bcc379149a199c5324379a8fe349a13fcaa11bfe29220e1c1c30dea03d403f854b279604bc364804b256e1bcc19183e507c61ec45a6800f075217845ae80850836107429841c381ea01fc37986f5279604bc09686c900964adc3db87b506460f941f185eb169a070c0078a3d0752149c2f083d50d9a0de40c080bf129a241cb2288c50bfe414c660412f8e661cc435f803907ca0dea03fc12d0d9203d403f8693218e1da437a804b04823c6c37986cf025e113c3db87b50d9a06aca58407f825a1b2402592b70de61b3c03f844f040e193ca4b854d070a586c13f929e88f7150c7568a66889f28f41d483d515ae1dfc4b9827f9102330cad393811172115c326412f80961bcc367870b0e661afc11d80d907520f5456b877f12e625d44408ec9025d036610381e080ff1b24096804d01ea012c95b86f50de61b3c10a807f2b32113c2ce85a31d5e21741ea80d90ca609fc25a444f809a1b3c9ed84bb0a9a107c1ea835d0aca2aca1aec3d511c23c94590897319ee1dfc674407f8dea03d403f82150d9204b4026804b256e1bcc367835d08f61dac800844e88f71dbc5d587b70b3a21742f083d516c63abc0d2819f01b20cbc199818081b3196420f84370aca021479280d912e60e143c0961a889f1dac3d693db0c0e1c021aec6c9025a013407a87b929c21ef43b587330d7e4f6c3e3823b03c228f203fc6c9025a013407a86f5278e1dd4bfa8653147a0ea42d68215096a106c23e8fe100fd08562a3852100fd04b607a86c900964adc37a86f30d9e218c06e83571a522d5486397650eea30dc0968c57070a0f5405d961b021627f43bf81a712e625d43de88811d921c2c097cd912b4d03d609786f52796085451e886300964adc37986cf06ba0f0407a83a98aa6113a07ac67f01ea2b621aec67f200e1824367837d06f6050409e828d0d821afc04280390aa2106c1ea85310efe14cc8d94215851e081c7a395a307d904be379804b0d9e1f045d1957d15a2299c54887150955044657b8a9b21a62b2a07ad5bf07aa312204fcae919d238b410a404b8096326c04f804b0a9e15743438555000e1bcc95b86f50d9e1f04140876f0b5a156c04282072c76196424790490e161af4097404b81ea001c02586cf0aaa044457a8a992aa64732088c0070096044454e87591392505a088c04b0d9e0444582854f15190446367876112ba30644ad8b2117ae0c4c1ec903f161e415461f8f970066153c58289a9143e262207ac0070de6012c57b8af315365cec81f409f8a9e1bcc02586cf08f60ea404f8af315322a1455d849b14ad027e36786f3000e012c1d4835d0d0e03d4ad2809f153a2afc52d849b1511027e0ab962f013e5acc53a8da7019a25cc79288750ada41c44ca40f58de6001c1ae83a909fa03d42aa85ac81eb1bcc003835d09fa012c36783a90b3a) (ReplayFast.packedGroup 6 0x3c2a178ca3d051e0bc47fe467595ee2b8c44b8a728ce3097c539403d807a2a02337c10b1d1119b6b258a668ccb1c646a14653aa16096a324c2751661191e5528a611cde29da2d5c77d0ac916560038ad28abb463c3d245599c5a337a282c15700d9137618a84dc89732bf451e432b8dc21b64691418f8e2e1d0c66c818e852b34f42b181f50c95095e34580e482df1d7460d8e4082630c2c1f040b18c7e4c02036c505065605bc3468a8b0ab22a343438a9300da02c43478a5f1342285c4ef813104ae0f3c4508943216a1c740334257865605bc3468559151a2a2c3438a93085e3c940368564842b149c5d3416f8b2a0a542ac8a8d042a291c547963902de2a6c03689a1142e277c54e86170b561924a188a9282df0854523816f0aba2a3a0b7c16f042a0cac323859d08de12e402682571741191e10a816f052a291c0368a8b1dca243c3f2890317ae241c7928559151a2a7430b920f297e2a5c52f807b06aa2a4c87e8a7482df08543b887bf153a16540b7421580da0cac10a8a751cda333c5ff8a8f1516150c32387bf153a4b1479589028c8f0a543e0457781d2241210ac5950ab22a340368a8f0aee16a454582150a862a4c2178a910aca001c5f38653153915de332877506b21dbc18e8647042b156410a8a9b1eaa15da332c559151e085454d830b151a01b419589a1142e277c8798d590f7e297c54e8ccd0bde20cc815421586160c742ac8a8d00da285c4ef821515263f14b658b0d1f063a144b9892b1e4a3622329c90525890856185831d0ab22a3403696cb0f063a144b981e31e4a0852328cee50abe2422323ca7515262a2c5478a5f00da0cac18086470f7e2a742a185ef28d2186c483890910ae3b247598a091b0e086438586cf24521a12323c25f15350b3e2d985a7059d18460e9860d97fe11c2305c3cd036610022d9c5a3206108460ed821080db01b42ac8a8c82631c6c2f9847f1fb22822036c5c50656268450b89df0ac2171c2e585c92d662a440038027153a16cc54585e5152601b4489891b18aa32b4485894102625cf2303c5f51b2d17de2a1929d18e61d5438e85f6826332fc2a185ef1862160c098862121361c740db85f78ffe158a2f2c6871ea916ce1958007153a268450b89df0b662a4c2aa8a8f0bde17945ff8d5914ea20cc52f45e5800e2a742aa816e8b670cac3468027000e2a747c786651f8e0e142d98c611ab205ba2d9ca7503c6001c54e8a5f06020bea2d5c32b1342285c4ef8e171f5a33549978b070e16262c157455f808621642af9071186903c607880c30ad2272c08b45958aaa2a422c8c5f7185d05de2b380bf06ae510c96c81772fb5163e3498c8e8aef009c548456daa0a323a2aecf1f0a09130e17184c326e915662a78a908aa75a1c03243bf8b4e1dd2195cc9b1521053628c82cd0ffd02c621786e705fe39744a08d8680db2a4454d8a8b152610bc2b0806d14ea053454c801b0162171454989a1142e172c1958562829b2a2c3ae8963119a01b453a8a93085e26844ef9351180a5a5c06383bf2192190c88492f103ea1fa40a6804521850efe54986e50dce0532036c5c515220efc54d85610aa61b3c2ad844700d9154e1df8a9b152217145458a932212078c2ad8561088e38240038a9d15162a4c217806d16221e3419e80bf01ba30145238a992af2202a195c56100362a2c549842f14ea0cac36780b1a19202c452f432b94ea2a2c549842f1342277c3cc83850aa6191c3ab92f1018e2fb419545538ac2006c05895cc829b2a2c50b89a10a862a440038a9d16661fac2e283bf15362a4c217856113be1d744b1895b180a23345eb8cbf0aa612345c686430d9e156c223806d14ea07ccba9406dad824ebc03684cd0299154e31286291a7a22f49788ec5263a029c67a84648a971b9c0f891088a8f1674620804d0d1a11bc25b854d108914e67f88531840e0ea2296c5d128a63b02290c6e7073207d4935451b8bea266c30e450b8bea503a282c295153913c637386e50e8a357c0b08b3480cf0c046af816100ce1ffc2b18eac89634adc49744af8d6e1ae43898711239512ae2ca8566893f00cc2bb449dab9e4bd224dc0ff0cd9120e00385e488f71e742c740918f3a0242239c77b1ff110862b0842088d718943b6435180420d4220ec5c90f090ee631391388027006400943058aaa1a6a100c14b08e5053e39586c48297542448b40db800e4082042c0db010905060a08084828b051404241078296021205ec0bd010902de05b8084816b02d404240a5814a021200bc017020d005600a814e82a700540a9412d825a2b920bcc99714bd04b6379804b15ad00e636786f3256e0554025807f01ea00e40bc8ab307aa04b456b877f12e625d44bb8f251d92242c10096210ace008456097490be217b44f78aa328a24a746c34201933e2fc2096c3d511ee2b5c4bb890b12e60f5431c8e31025a588410088ce825b330c79283d5154204b453b89a5154e278c64e830b217a42ac5e88631204905e602586f315ae1bcc025803907aa03d434a97dd00fe1b3c0bc8a7d04033c044b98f25135e293a0bcc04b00722aca06bc3cb100500e607a89370d2a01fc02586f7256e1bcc367854d0aa615446c080850402196420f85750ae205e401c8ae9155a2964565854308ae03dc8c1403994fa013c01c83b92d96035c3c0808b12e6)) (q (ReplayFast.packedGroup 6 0x1634051857706120b9438586530ac2268c1ad831d0b2a326433a870b15a61c4c38886a28b2b16549a446a38602173c2e68759136227bc52786030d461e041cf8d3d0ffe0f346af898b11411a8e4b989791e0e22043f280d5073e421233ac2b70aee0b94003870b08cf293c00380f7037e2b4c74d897312ee262c48584668ce3330c36c46538c0a0adc051857706120b94003906d0e16194c2f585190f7a1d644d889ef15a6293c3018ab307821c4c4c587888ca737fc527408b811e022c22c8f148c0b0adc3bd858d014615dc18482e50f8216cc3b785a905d21a8a15bc3090c0a0ada31acad90c0b001c0138af6856f1c2c172857701462b5c32986050b1a028c2bb830915e2401c5108b6d14e6189c36882b715122ffc01d87868c0b16342bb830905ca1c2c824846d15b216b658f82091639165621f83a903b619622c6c0a30b1a001c560870b05ca15dc051858d0ca6001c2ca8ad6895f1b4c3858483061625cc4ba883d1102330c49886350d5a1abc6b3867b095e11345f545958b1a001c551870b0aee163400382e50146194c2ca8ad30ce21b4c1ea860515663784791841f159e196475e84168b2b163400380a30e160b942bb865315ae2a8c18485950cea16b41ea84830eea58fc1aa86048b2b013c17285770b1a001c1848aa30cea120c53e8a4f0b2a299c1aa8317a48e0ea206ac0f70fee34f440a87ff24de06cc18b80d522d919d600386748db31614999898a8ceb30643ac89b113de2b4c52786d31f3919c656986d31546150c0e9847114ce29f47568ed70905194e58f8b1d03562d6422c46479002374c527460595462b4c1ea8a6706022b5c097c6d3025d16562a1857705ca1c2c021867b0cfa113410c85948b1b16341848785014615dc184949d09fa1f0414085ac805f00bc56c458d86123632295c52b163d0b6e6168a72814715dc172870b014619ec2c68774814715dc172870b05b6181432380070a9a28f433e91a70462076c051898f0f61191e2a682e50aee1c2c323898f0cfa076c51e4647861219d456c460585ca15dc38586050f7e2c7c58e8c790411181618487848b2b122c5dd8e0085b715dc172870b234e0d641ab85a105b60c843b742db8b420d5c1ac857706120b6c54484fd0ce10b6e3858577234e0d641ab859505ca0b6c5568a8714e21814570867d0a9a1c8216dc595000e0d5c1ac870b0aee469c16d806d2d96191c53386d30602194c1fd8ed918890b6e385857705ca2d4c16d4647878601b22cac3090b2915de18487ab000e2b4418487ab000e1e3a241c25b15a50b6e51e867b0cfa11d416d43098f3a0b9432386d906121fd42d387c10edd0c26387856109060c2456386d90aee1f1c18e87912d711f1e3ce82e51a82450a184c70f090629b42b086d9021a191c577961f0f3a0b9473683092285120e3e3855509051f1e36c870f158e15dc476802f15a515de2b086d90e1e191c57782e50b522dc4bac85431e464b142bb91008f67385c5d294368f230dd4241478986022284157860b160d1b663ce89290e1e191c577961f0f3a0b943e0878914da1dbc1e78f1f297e2b1c45291070db2242c83f8ee28f131e7432387c10e1e2bbcb0f82e50352450c27c87f5214a3c7c5634647804e120a172c647004e2b4c38782e489071c3c56942e58c8e009c1728ad10c8e009c3c742e58c8e009c3468aa30c8e1c2c3c48b1f09061efc343868f0bd6009c1728e4914ce2b3ca408a4e85cb191c385878909061efc2c3868f0d0e009c53e864700da1c2c58e83c1004e0b9487a8a6685cb01b401388a110ea0b92241c6470f121c2c3df8c6d163e1a3c22c802715a6120c120467795a62a8c5338acf0cee2aca3c4c6470f0b009c56c46478f221a1c32387850e1e191c00387910d0e2db4577878915521ecc2a796e28f673c8c2a78ab88c8f2b4c3c8868719321a3c3c487b314ce1f1c3238acf0c0a29f23e3cae1155a1814543412f825e3a6a3d9c7910d0e1e2434787b194ce326456b831d00a21ec483685cf0b9a17240cd8a2713622a8c5678a4f0a863ab40df8043128625047838c192c9a40d458147b186021ec452787e315451ec61808051033628e44ba8ec91b0e2a8a3c8d61f0f56001c3c847ab907e2baa3c8cad10f1f1c3456947898d1a587c3c485958b2a2bc23c4c68d2c3e1c3444347858a9e19d6003802f004e0dd433a806c8edb5efc574426d8d0e09b2392c6870ca91c067728aae8db316642aa906c8adb001c2b686d9151115b6003875b070a2a742b68b3f0f8621c415a8f748db3001c3688627147e281c1cd88a71422443c2e2856d800e1d6c1c295248a3f10fc34985a3097612dc28f856c8af71a1c2a68b6a876736141d98d85041e0cf46c2820f0bbe30842bd865a8d831ecc32d406180de1bf403045878f6a1edc1f1867280130d6c5228a5d0d821b642c3800914f51bfe0ab86fb86ea01b22c3ca4524121b6453b80f7008615845f78a89040a29f41ba806d1b76220c442888110b221ac4c085870f46113438586850432380236cc68d13461dd43b88a790b3a29ec78f8bf11512237c3df8a868d831b0400d8a7c8d832974540835b0d8229fcad58b4a8d832a04522897114ee4aa485f46bf8f3a08145ee403d8f3a00f2336c66d15a51af610582688ce32bdc3388ae28d371eacb0f8a6715a20c0456996c5123e) (q (ReplayFast.packedGroup 6 0xe042a783c10ebe4cf4bef896702060d4c3f2867882070d8c1c2856d157e175c3cb40bd9a061e4a05dc3350fed027600c82da80bf002401787c1013a017c883845e80bf027480383d5001200bc05d868d077a57e402f8f1f0e7602fc081838506ae0ce205dc09d200e0f54004802f01761aa41de8cc91e3e26044c281031e4a330c48585a9076902ee04e900707aa00240178ad7017602f41848c991ef6477c2f440bd95ae401c1ea802f1d5e02f43e8870b089a1e847588ef112fd02f633d867d08d202f411b8cb7051a0eac59d40bba5125e5204ec7c1001200bc00d83750d1a2ffc88383e902121c2c18489170cfa02ec0ef823529a21b1c04e84cd0b8216f438481ad00d60712084c02f01720dd4036861719aa25fc4c38c190fca5e641c68f44817329640858acb0f4626044408ad71b521bea02fd00700be39ec1ea89811e4a22ba04fc3d92bbd023e3368ad08013027c04780b90d2600bc004835b097e01b41ba8109024200e43e09440821302e4047804d021200ba04fc08f009a02e4017809f0612050400d837502da01b430b8b0f130225fc4c3888118321f94472838d1f0e0fec1808a6c82db1a4c3ee41418172023c017804d013e042618486930f820f5409f90071992260479282e8813f1a4c05c808f009a00bc04f87c10a461dbc3b880eb0bc205040368eaf0fa611a42478109017a195432c92b7065e32dc1be8181033a02720a0c67f02823ca2075c04b01d6245a0a0c3d5200e075a084c33317264adc32b409f81ea1a4c32b8655041e081c0b6843d00e210dcaa8809f279605041be409f817203d400d802f00da042404f86c70e1641b4b69416d80364c8caa0410980da006c0178271013e0e3482f8a66811f02e4349819902da2ffc07a801b0cae195421e843710c60b6cb438109011e4c8a0b6c0b909ae02e40cc869301ea006c090c6570caa258421e843705b502e609086930172119c23f8a6702da29f2233c8770de6258432a8b1b0d950ed62b2841f0c3648c42c1435d930a242c4c08cc31e4a1594614939b17a242ac5a2902a85d31e844c089851986242c2ff861d0c36160c299844d096a107c2b285be827f1a4c60a41218dfe02e6349803b01723f1c01340b98d262e0c59583b5017200ec32c8437067a2e4c0178049061201b4694804d1d5e148c5688cd513020c4c2b540b980761a4c0248d29040e00bc184803b147a185c09f8983130a261c764890b0fca02e45e587c88173401c355404990ee1bccb438655264610f421b808f02120b6a017c0b900921a4c017835d0cae0484174803b1c562b62090c04901721a4c017835d0cae078c32a8437087a048457b883b08ce2a244b08c8d00da0dd416d446781720124349835d0cae081c233435d80920d7401741218d2604843798c8e80930124174cd8d05d25752024c0b9144a01245ff85468093289405c8bff15b2012456640b9892a296c5578a730172363426940b989562a2424a8a5b155e02e45668a7309e22b8c514948089e312ac544803b0a7200bc2f28544895729cc557849514b6010c18e8d8d157e3b7406681bf09562b6441d83750036179401344a3a31e520224acd8d157e02e40868aaf159a29cc51f89c9005e1514251828915c6079c56c837500da185caea831d09fa17142e385cb09e231545f3854b092a1fdc40a80d1014e36ec44188811d92228416f940b216913c65578a73147e2724503887f113e23244a085fd1d8a0b7c85a821f08a613c227ec56511c2239c5f38b21119a24146dd8ec50b0238c2251c545157e20ec3e0828109450a26343828889a70c0457b883b0cce1f8c57586e315c612be3438650892706fc08c4467922e2b62224c06515b10bae0d1801485cb0ea41478b3b12890b6e36386cb0a52134a15bcad714ce1b8c3f7425b8e160c2435a867a83770dec30c83ed05d619f20ccc1990ac20adc01781990ac2028cb1082db17fe096c36981bb06ea494c03641bb837629f216dc01b0d350ade2d48ad700360dd45ff8d472b49096e1e78a83089229b20ddc3cf1806096a0ccc121156616a427e801a82db08fc013802f01462a8c34983cf061635ec13f82190d02091c2268cc7158100be3c2802e8173155456c402f95e22bdc36980b912ea3b24051802f1b222aba017c19914e605b4090802e82db0664539816d151202e44b98f25107600bcb1087e0833305b45448af1017225cc7928cad1d6e2b8c0908abf15ee1f044d790fb14b505b60518af1017225d4764816d14e61e1457b86d31aa905b60178ba315b2009c3e041258a621962090c7c1175502e679f86350ef61584174966e8147028c18488d50b1a15dc18482e5056e1dec05c81210f8216cc7b48ddd13662afa090c2e50aee0adc05c812106aa0c240038ad30eb226c44f784af14f9048617285770b1a02e400382b70e16268c8368d5908cd02e618482db0aee16343298bff0c0a001c15b877b05ca165405c86cf0da632649af8be9157102e60518605000e194c2ca85770b1a2ffc2d482b705ca1c2c3518acf024241249a4908d017225f4249812502da0662090c2b70c0a001c51c89731e4a41b43bd858d014615dc172870b159e41249a4908d08da107c2b281210b3e022c75781ba8d47097c5ff8a7c8b2b0adc2c6857705ca1c2c2ca8bff159e19d612f8a7c8ca7181400382b70ef6) (ReplayFast.packedGroup 6 0x28dc12a833d070a21e44518ec905bd09560818a370016095416fc0a3236d095616f8a0b017e025404b825485bf002c0818a3700aa01dc02b807500a601cc696809901360d5c4c980e11436287c0518753128632b490c8a2b0d0e4f22081c76112ce1f94b7983cf0eb103ae06e8b8308c5002e00580eb146e040c51582778132026c09d875f03c6258c32b8ec90e05040e0758a37020628ec04c809b0ebe258c764923881d7040c51d809900ee01d4039805700a6026c02a80eb1a461b8c3aa894118325e6416f8a1681d709dc0758a2686131e743ac42e9879e5bca13bc1031476026403b807500e6015c029809b00aa09dc69186e30eaa284c13b894310ae485a13bc2770016195c0258a2685bf1dcc513427783c6040c51d8a130132025c1ce84032cd2228209dc75f178e4452081c1031456002c3798655083e08fc1018a3704ee012464f85c507663b0450f404990ee04ec5c186f30caa5a1c02484f32bea3614b60413b827638aa13bc23f0016040c51582030662119c00387c284070cc43df820308ce153c004828884071bcc32a887700763f1c5e14103840628dc04c809704ee00ec50b810308020f243ac41038016026404a88a11146215c764810284ef002c31c823f0132026c509831f10aa216442b8c5d1146250c4c688790eaa46dc50b83850d9e1c2c43687990cf61b1459f89e88407002c04c80950ebe258c7648859020746dc4dd82508017040c51b868d1436015402b807300ea01dc02982031a4608fc04c80970016284c18f885510b6216442b8c5d176e242c451894322a610bc50f82df1476263450b8277071d002e0818a370d1a286c02a805700e601d403b80530406348c04c80950136002c10c825110b6216442b8bb71216228c4a19153085e287c174923914750ba604c8097098609de3df8401236e40bc3cf802e8017040c51b868d1436025404d800b10b6215c5db894309161134342870b236d002e0818a370d1a015402b807300ea01dc02982031a4608fc04c809504a2445413b81e300160cf216fc099013648e213bc3850d1a078c04c8095012e002c19d83570ed2282c13b88d110521f9408c834707f109de50d8099012a026c8a9848b085e113450f868509861c2c79b8a3a8017286c04c8095012e026c05f800b22a6122c2178641089a287c34284710e16282c3a782558fae046a005c0bf012a025c46488d117ce20a408d8a0b01c2002c50f41038ebe258c42c8203047e0c7c88a81e302060cf41c2875f189621e2081c0bf222a0254101823f063e015402b807300ea01dc0298d23012e1d8c4ae896517ce314c08d8a0b01c2287c08186410ad1040e04c809b0205080e3438689143628dc04c809501361d8c4b18ec910b2233488a848d03c6107c381865a81cf28f420d84770a4a25a4492402f9b1a039c1a0802e81cf36340178abf01ce16a4510883b04aa2a24101854481cf2b64073802e84af115c65f8d6a843b078c4784079843a21bc62e8c1907260c346da878309da2efc5ca832707220aa43ec87fb1062219c7c38257015204dc03c83c724823bba12bc393061a0db49d082d1248108de3718ab4841327fc4e08b0882bb2d6410441139832347443783c91962057458584ed1dde0c348b2821d18ba0e4c193802101521fec69e8867105604dc03c8113111508d62a78a26843b289c8aa8c190eb236d403a807300a621bc62e8393061a0f641938eef1962031c09b888b1062219408941f7800e27ba0f3c75d12ba2f9c8558ec123364b3a0ebcf13001d062ea1a8a3c82071d745e6875481cb040c0728af715ea1d744ae8c1915b21dfc2a7883a81cb062c0818af70dc62b8c3678aaf15ea039441d8ad90eba257460c80651a3a2a24103891681cb2bdc3718ae30d9e273c64780e515b1062e0818af503ae2b8c0f386cf03ee2a242248af70dd61b4c374875d12ca242c4b188591d92150c51f89c9140e078c1068a73060242d412582d715b2153c41d8c650c46063c0c58519278907de57a875d12ba317457b839d191611220f3caf502061d744ae8c1915ee2f6c0eb8ae315ea1d744b18ec908fe0b7c56c825721ca075c5718af502061d744b18ec908fe0b7c1068af715b2095c6c382f312ca242c4ad8b21147e2724503804f14b609a40df8701043232bc2e785cd28524a740c98195069d075e57a81030eba2bdc56c847f0c72150c4b18ec90dc636445c78d8705f20bfc0eb854f03cd075e371875d12c623344ae8c1918aa2d1c24286431dce192c28b862b0e522c2c0fb88471279040e0818ad883331c2c10c9348821318ac18c8bf4820704240818a9d0f862bd45fe8e0915c620dc578416d8a76048638890608213040c54487c32baa31ac79f8a9d070e2bd42b0876112ba31746a2832703c6031c0848ae302422bac0a094a315e105063798baf066245e43c984150d2e33ea090ca9d070e257462e8327018e256c590868b06622bc40b68121039217f2090cb211392281c0a0812082db259c3f28c4d05f200a41e2871304ee203a0a0d1d11a5d048632f823f109608b42fe4109953a2bd43b0895d18ba437c6a28c55147e27245038521142239742e285c71a7a4bc480b41038f86040c578821d15b1040e3e18af502062b8c46e8ad882071a9431c842d15120eb44f287950f2e140c03882bf24760ad49e688a927aa)))) (q (q (ReplayFast.packedGroup 6 0x2c148449b8016180224bc031184d0eee018800b077512560058562884f002c0188426855f002c15744898062002c4c444878062002c28444738062002c46d43518062002c1a84467801600c49e24463801600c424d445f8062002c96742e18062002c17044498062002c26a443d801600c441942c9801600c416444378016125a21ac00b29f104e6018800b02710286018800b014110b601887a6883700c40059128882f002c018909a839f002c0e744158062002c7c2416b801600c40b5441380162452206c03100162782202c00b093d0fe6005849c87a3002c01883d087af002c4af43c780621472006c031001600321dec03100164a721dac0312a410eae00593608727002c01896028723002c01883d6868f002c018917a868300c497843358016505a199c00b006247d2195c00b0b350c7e018800b14310a7e018829e8633002c018926e8613002c90342e98016283216fc00b21650b560189056853b00c4005872284ef00c40058c3c84bb00c48d842558062002c40e42518062002c8b74235806234ba105c031165907ee018800b160d07de018800b1005068e00580310ffd0636018800b0fb5056e018800b0ff101f6018800b00f9054e00587d8828b002c3fd405d8016017209ec00b0fed04ce0058b32822f002c69e411380162732073cf1f1489035e239877e818b068c0a9409b86262a6204cc6cd0a4e29aa04bc69109910256005803110de0c4c5878fcf07b2415498683e10a32207403e80ad10ce222c74a8371053a448a01bc36b06e2056c0c6403181ae00c407389fe806b1a44019c46f097100c60628031197e07ea018c81f006e278c06289eb013627dc01a80330062274c5ff89db06160d34440898103ee33345034031806200cc2494037812a03144f58031006e279c04b811313e5025e04d89f7012e274c062828113d600c401980370a860264243841f0e4a07dc50387c106ce1bcc4fd409788fe043402780c513d6279c04d89f7026627cc343809713b622644eb855f11e6484204bc0310066033408b8097103d04ce06289eb13ce00c401b8113885e026424441038f6e1ed4add867281cf00d40198c0b1941035e0fb8a068137026c4f580c58aaa27ba04dc09b13dd02de32e820b1b09026e04d89ff006600dc6fd409b8cbe326a04cc8c7012f32fc90840958a9e27ba03bc583158101d638f835f081a360a02bc3e506f60a1c1be813d00e2136c7a38145080a015c7d08f4f000e060c58886c50f2a1c2c3df807500ee17146c284fb09fe2b445598f47147a1d744ae8be706f60a1c2b28567017e02541818339012e16bc1b0820d04ba1ac204bc0bf0672078c0868d0d042618e4a22847f086a22ec3f88047176a299a04ac75d12ba2f9c2b2802512b632fc590896316be12b40058a7d15823d34855830b018a1f3c06b8ea680ef04f49a2407587ca0df409e8b110f2a1efc4594057851e0a1c0a2813d099601c202ac05500ae0d64347872b0cfa08c433d899301cd015602b868f0e560d645de867d046228f40e98055000e0f5433d899300ea3e943bb9373029e1b3c20b865908262dfa03ac00707aa2b5c560800715661cac33e82310cf6113400380750bd62b3c7a783e5001e3ba478b86cd06e602dc6868b410aca239c79288cd12e626e41ce935480eb160c661890700e738c455140578d1e1cac02a800715ae1aec347872b0cf6113433e8219046228f40038ac10c0601cc53e80570ce225ca039c1bf1efe31442f583c11e9d015e1d486c913ea28e202ac67b0a5616b2029c5d12019007e005801f00622cd2005ca270a9e002c0818235146d002e3ac879d0016283c0818a370d1e014c02a8133142501563ac92611446014c51d8103146e002c5078097079e540c628889f01ee044c5058a1703a60c62029c7590016283c0818a37013201dc03a807300ae025c029805504aa09dc50f8095142600ec50b83c90136288c0e08f191a46286c217915325e6100204dc097013609447d88c7c812b09dc04a8a1e84ef1d640058a0f020628dc0e9854d14163c7c511409584aa1d6404b809b012a288c1288621121e1f9417440958016283c0818a37012a01dc03a807300ae025c029805503823c6459b8d231436282c21780cd22a642dc08d42558eb2002c5078103146e026404a809706aa0d645098a0b079e0c2c20088a11e0e2204a138a230a9a304450f42518bde1d62126cdf503fe0ea2005c00b020628da005c00b1936289a11ac01b144d04ee76c84008017002c09d8a368017015403b805700ea014c039800b1a5a08d4691825103c6026404d80a30da21d3c4a18cad100e0b7c51d423584a2078c0058099012a026c11a8a1b027628dc34380a304aa093410c8681089a313c8db413b84a2078c09d4255a55646da11ac25103c608fc11a8255027628da12ac3090011094612a8a1305aa28dc02a807700ae01d40298073001634b404c8095013609dc18f868914361d7c4b18ec910b2233412882190916454c226841f0cb61b3c3a7870b0d0909de02a807700ae01d40298073001634b413b831f80ee01d4039805700a60154691921718f63ada16ac2d51476002c16fc027144d0b5600582551426015403b805700ea014c0398d2d05be0b5218cc375144d0b561ce82d510f10b7e03b807500e6015c02986cf23e20caa12ac00b0206) (ReplayFast.packedGroup 6 0x1cac7668777021d004e009820d0ef201ec027811f1b9d023e0478ac10a9a00e401e802f03ce293c0478ac10b4223b4533830106161efc56b839d13622acc1ea8d1d1d0a362c152897312ea25dc4bc81e303ca07bc05f80cf018e0f2c1e68f251d92242c3f2827704ba100c30d81af0a1a510c36787690cad023e0698039007a00bc3df8ad7073a08244b988751cb6078c79281a71566159420f86590cb61a5434380f5011d069e01c803d005e1efc56b839d041225cc43a8e5b03c625dc48589751d92079c5278d81239e299c55182a5216a069c71840d3841225cc43a81e7149e0c2c01c803d005e1efc56b89b10b9a0f542e485cf1b02299c84480d28413079c5278039007a00bc3df8ad7073a26c43c18483269e2c2c7cc85cd07aa17243678d810b1e299c551830101a622844a18ea107f642d403683c10e16080e7fe83a881a7054c40b830b073a21d44408cc328c2396c6b380d303ca000c05041e7861600e401e802f0f7e2b5c1ce89b1021a06fc9b48ab303ce2b043018c5107960f341018783269e2c2c7cc85cd04ba1b3c099858f04a207ec551862108a6241c6619296840700f401781bf061600e43df8ad7073a25cc4bc8f0710ea22043f281191cb60d3420584030082078c10c8a6705e61a5413441e7807a00bc01c87bf15ae0c2c9b481c38a9a2aca01ec039007a1e743e041c195a21c5453383cf044609fc081c1e70f45024e2a68ac080f7083434a8355113209aa01ec039007a00ec643807b158231f44c08e2901261a541aa820d02063e9ca1541038d2a083443b8ad306aa2b0401c8aa31f962b445e08bd4812700f401d8c8700f62b0463e89870fca01b453394bf149e34a42388aa30126129203dc03d007601b43ce81c114ce040c55184a50146024c2bc807a8127028c38a828915a100f63ce803d0126040e0e0854d0011024e01e81c1064200e201ec03d15a21a1c049870b01463e94379825a812700f4568879d200e2b0453e8093079e0c2c7238e75130211344408ce129fd024e01e8ad10f3a401c53387a113063b2485a8aa30012147c167804c807b29f41bf87150cbe1e748038ac11e3e391c52789812c42330c2784039807200bc1e7809302062b440e1803d0e2a07045d187a30c0616d453e41c3807200bc56b810315a2024c52783cf0e2a1e8c4c088811c523aa45338ba3180229f2081c093149e00e4017810302bb3c7c56041038d0e024c5278039005e0f3c09f8aa3020631841018a6715a6157c4c1920e82071a1c8528ab3027e2a8ca208093149e2b5c1ea84f914fa0d543288a668127040c0498ad0820743ec7968a67007200bc1e789b1044600f456b829114fa3924104403d8cbe299c2d68e6500da00ec01e409383862ee201cc09315a2040c0498215149e06fc0ae87b50f720bbc01c873d15a20f040518ac10482180c1978a67174629f46288dc115ae165c559432fa97e132444e421580722b4c568862d1e5a43ec533859b1545024e5dc809303871684140409382ba1ee4049806d17720f0452781c3158204fc2cc804f156641cc2bd8a7c838706fc1898b4f1f82220453388a11746353453e415d8072028c0e18bb928821a1c0ae85eb15a61d6c4d887b7137e2d8c5608281030606944f88a4f042a2e8c53e8e0715662004323890712123c1c6618ec90f9a3fd42298414842b293c3438a6706b63f04036837d065e4f2c32c85010cad070e2f5803915a62b4431680a302062d941e081c314ce13249f9889d154652fc2c541c382062b0401c8ad30eb61a547968ba30ede293c3018a7d1c0e16244008ab2820700e40518ad30c5a04fc55193f314ce1a540e090a515ae3de455940398b5e00e456884d315ae0854081813f1bbe1ccc551867303861ee42a6806d07820f541c68b2f0b7916be34385af1bed085656084d315ae2b4410a87b50f721cc422c83e500da0e347b685bda04e293c7968a66842b00e45688ac109a62b5c2f582150e1616f455184570a862c8c665830105fe240c4639091146916f65608bab21f62acc46f8a4e842b1edc10a86c48b5f057472a45ad86260f6413f45a99cfa349a269ccfd09a5167e11895128b37028c9f9457986ae15e22cac8d3022d16363858715163a00ba2c0c145126a1bc205bc6970bbe308405b45538096154a2bcc0e129ba0ea215aca4d1ba62a820ddc1bb051e0ad438240e781ce29ea22cc459001e58d43dc45778afa3614ae883a88937126c0fd456d81c20d4c678456b8ad60ea215dc2bb0d7915ae11886608ac708349e183551d7a15e419d4547a9760ea2030c68b00c11516ba18a888a63037c0c0452b88020a8c195452994fa4f5454845118c5a1c5477c87a1130225fc714892d0cd214447ed451d81461472291c9f90efd14763878aec8a2f1c646f845098efe480c37086df022d13f645996ac89f706f40db8bb1022d13ce036803b14f913c65688d27154513561cd8fea89a741ac34a864889932e445908ea8801b0d1c440800c8973082c08b44b5885e2e3432182a9086912b60d1811684132b0453387150446414c70241e793021d5c491400b80160822018c0310016079a05dc00b017512ae018800b2ed10d76018835c831f002c018818e852b002c14a40d5801600c406a449f8062002c332449d8062002c2fb414d801600c40a64067801600c403342918062)) (q (ReplayFast.packedGroup 6 0x14dc2a186e3120e250c9b38d870fce0ef2047c7bf1e3e00ba040c10d00fe29f47b7804f06aa1a3c18b407f80fe2b442a68ac1061600e45678f1f005e1efc02a8ad715a60204241407f8a9a2b040398039159e3c7c01787bf15ae17342e7839d037e2b0408689b10c0631441e583cd00fe22844a1840305fe0ef412e8717246901fe6568f07198631bc08c85b1003d01ce0398ab300fe3d445278365154603043478ad100722b3c2a68ac1109200bc772890f0fca241c7148039159e3ae4047870b01462b5c58e82e3078226aa060c073156601fc1b28aa300722b3c7a88a4f019629f411f89b1214a2b043018f1f1dca0c2c0178907195a3c1c4408cc30a6e36c4a438d6724a21f2c56880c1078239541708ad30da2526203fc073156600e4567807f15ae15343df8ac1005e3c7c527835903a603a44248ad080ff01cc55980cb14fa00e40648ad100fe25e43f28977121625d4498897310ea074c5278acf0dc61dec4d8839d037e1f0471b840300aa0be417f8ad301460e0c3138b7316ea0c2c31b83cd03da09ec7c8825d10ce3f94289807c819300e456786e3019629f40398ab30eb626c41ce92bf12e625d44bc8c19195a21d47148ec90fca31bc6198ee70a2e07b40668aa31002351c5279461249a38dc0648427079a11ac0fd40cd80722b3c4d880cd012503a63ad8aa310023c32066c6250dc605ac6d78eb9036e06f4099849e819701cc559854d1582032c0398ab31ede2a8c2a180cd15ae00ec3df806d005e401c39b40cd80722b3c371877b00e62acc0668ad103a6293c7b78aa3019626c40df87c102d6015460c86c2819b01cc5598f6f1546150c065835500722b3c4d88625109200bc3df8ad70dc647e473485f1093e03343ba80e9149e066c07082611b9d03a637181bf0fc605ac17f8c55183236bc9aa83a10265033601c8acf019601cc5598f6f1546212401787bf15ae1b8c1aa89b10b4e1d9c527804f037e1f8c0b582f318aa325413740cb80e62acc7b78aa306aa00e45678c1709662b045688625011e2b5c2618ad301461b44589408f80722b3c424802f0c4a1b8c8fc8de9162501ce0398a4f011e3564551408f811e158401c87f2811f01cc5278039159e08fc6ac8aa3085e023c3df802f01962b4459b8565200e3292065c03906862b3a047c073149e35645518039159e1a7c9748ad12f922b02039c08f14fa033456b835500722b3c03981a926de1efc01780cb154616740ae40cb885e49e47724073811e29f40668ad7007601b41aa8ad101d22b0478c8aa300e600bc38a88531dc901ce0478a7d06aa03a45608f19154601cc2f580cd15ae08fc58f870b0a8600e4567842f15a218944d881bf1dca319c77f890701961b946568e291c3e12d2074c07315a2033456b808f14fa00e4567857f2f92401c55187bf17c501ce568808f14fa033456b803b00da00e456780e9130201cc56097c915462f8c3df8fcf005d01ce56880e9120e023c53e83551e3201ca074c0cd15ae00e45678625011e29f401d806d06aa26c46568f251e2219ac5608f19154610bc5c68ef71d8a3b9c0f180bf0196115437286e7067e04cc1c28391165d03360478a7d00722b3c0668aa31882167456080e915a2237c37181bf136217c40878907128625cc311851726aa4aec1d0825c821f17b42f886250dc604344d88cad1e4a330c7148ee7171655742b384290186032c1fc864d03d6093c17440e9811e29f40668aa3188203a40df859d158200e456789b100aa2b4c291862712e625e46ff83c70fca17c42f68d4903ed03a60478a7d019a2a8c620859d200e0d544aa89051bf9033601c8f23159d023e0668039159e023c5518ef717ce2414772408fa6b62b5c0668039159e34cc47088eb17ce2c84414887b0fca2414745808f158203348b6948707e608f2047c9b105ba142c0df83cf1a92188c26a825c80ff00e49ee8ace80f740f473583da80731d6c0478a7d00fe2a8c3498d2900f6013401c8801087e13ba01cc039007a00bc03d808f14fa01fc5518d29009a1a4c3df80e90ed6043c20f80f4821f26c401c803d005e1efc56b808f14fa01fc5518d29149e01ec53383d51566159418081bf11d62f9c3f28905210a49c43058d490c460e7c12e40f59b32195425d80f51a021c1a07ac655097612dc37a91a281d300f4017807f15462acc01c87bf0d262b5c074807f15461a4c71d8ac1007a00bc0478a7d1a52293c01c87bf07aa01ec5338301037e2b5c4d8889f120a4214938862318c60e7c6a4825c80f7023c53e807f154634a43498c4106aa08347b790d500f6129c32c407f811e29f423f807f0af2013c07a813501ea2b440478a7d00fe15e45278a672552024a07ac08f14fa01fc2bc8a4f08fe013c343889914ce010c2af88250926034e2a6860280ff11fc0478a7d007200f401787bf07aa004c533807f149e199c2578ad080ff00e401e802f0f7e023c53e847f0026299c1808ad707aa04bc5698051156601fc343876715a203d406995f50cb6078c111844f02ed034e01c803d005e1efc0478a7d08fe004c533830115ae0f540978ad300fe1a1c07a876700a22acc362870b216a250c792817680ff00e401e802f0f7e023c53e847f0026299c1808ad707aa04bc5698ab31cda2b0403f8655083e57d42b2814f11ce5aa4568407f86ae01fc37b86f511de) (q (ReplayFast.packedGroup 6 0x250c72940c9870a00cc533830100e602d456b87bf17362da40a78ad1019229f401d895900d9032601c8acf00e602d456b87bf17362da40a78ad10c4a0e140198a6703e60c04185834529960f042c640b58066299c1808039159e1b8c3bd89b1016a0f5451c897512ee25e4764890b0fca355475685410196032452740cb9bfa03a493891eb073e04cc16c829e819300e456786e3016a28e44b98cad0066299c12f8a7d06ae2acc3bd83d51e462a8c4c98ad11866078c79288c3067502d60198a6700722b3c12f8a7d01921dec05a819b01c20d5c2d38051077e12a4959833b0afa21345c440b58ac200cc5338039159e097c53e830101921b8c4d88a4f016a1c2c0658ead1b0e150429d80e9070a0e341cf83a100da29040668ac11226246c48e8b2118a61f948f582d901a903a64c88780819b15442b08385073e0e8409e88b71672078c19e80e3010a0b941758f4681970c044a0894b18321f94bcc91eb00da0f0410140b58602392c6aa8edb00da252c1c287e50aa247ac1e0837d06f63d1c05a828725bd032601c8acf0dc600cc5338ad30146032453e83011aaa3b6c4a18941070a32b47838c191c26201c51c835703c61534527833d1b662b02064c0a300722b3c3bd8033056d030638e82f681271b8c18086828103173c256407380aa2acc017803314ce00e4567807315ae14fc56887c104be16cc53e8aa300a2066c2518a4e80ff1c6c0fd4073806600bc53381c100722b3c1e7947315a60c0402a8ab300e6361403f94bf07f6293c1c2860d06f221b4143861880ff22745eb8ccd012501ce019802f03820f3c02a8ab300e622745eb855c80e700cc533802f00722b3ca398ad30602015455994bf07f6293c1c285a70f324d1437c80df29120ea45ff868d03760de202ac02f0066299c01c8acf1362015403985c50b96020401d806d07b201fc06094bf223e293c1c2835729aa4d12060c301011e0f64451889d1d922f5c7e78fad187e184c0d184951d59023e7ca90651abd020601c8acf0b8a00cc53389b114fa07cc1e7830105f60e143cc86cf087a1854309970b080101fe0198a6700722b3ca398ad280e700bc02a8073007601b41ec8313006600e456785ad00fe2a8c5ff8247149e2b04803896a80ff10bc2b288e111ce2f5c59088cd046628c2039c02f00aa00e40198acf14ce26c453e830b079e0704039843d200e091c190407394fa015401c8acf005e00cc1bc8a6703e60c0418583cf29960e14a398ad30ac202f421c8173128a00cc5338a7d005e00e456789b1087a28f4803405580722b3c0198a6715ae19d456b856107aa00cc01c8acf00be3c8c551403380e600bc02a8aa31ab2293c047868f1e3e00cc5604073810201545518d59149e023c347807f019a2aca02ac081011e01fc55980730b8a00e456780c90f7e01540608ad301463742064c08f0d1e0324bee8a4f037e00bc03f8ab300e6171c2e58039159e26c41e780cb0be617d41de813b0939032e01783cf011e1a3c06497dd149e06fc03f8ab30a8600e45678621120e240c7888bd71d8a3d7c3d440c9805e01fc559854300722b3c03985c70b96023c34789b11582401c1e780c9120624fc303923f093903265eb8cbf0f523d7c2c1408f81962b44040807f1566023c5518d59149e0324066c79d0f7e0b746ee8ac10c7a29f2064c08115463564527807f156608fc01c8acf136200bc38a80c91226246c48e8bd717f2314c43d8b0f075613ca064c02f00fe2acc5518d59149e01cc01c8acf047e26c40648a7d06aa3c640ae40c98e2a171c2e583d718de26041e881170a76184c132872707a6068a047c08100fe2acc03985c70b96032c01c8acf15a218942e2823f1362150c04787bf005e212438a8ac11dfe5f7436786e7092a293c3cc83d1070a32b443a8f111c522e347628c7f0392114406440cb810200e45678ad10c4a01fc55980730b8a08fc4d88699154610bc2a185cb0b8e023c3df802f0e2a3bfc36786e7092a1e641e8813d070a32b443a8f111c521fb45c68ec5091a31fc0e48451008a032625a924d0415023e0408039159e01fc559842f0c4a01cc2e2854307722b4c9ba80bd14fa1e4c3cb806d061a1b3c1c295291dce2b0448e92e910f6346c527408180fe0f54039407f80fe293c0e98ad106b203a401c8acf010200bc4248092810301fc5278039159e074c568862506b203a47a887bf15ae1b8c0408b130125020603f8a4f00722b3c7a887bf15ae1b8c03985cf0b9a0d64074854303a62b4411f89b10e321c5c040854d1582115c04785f103460ef43f48d87008a313a047c54308ae1884a1f848b036e01143f681f6810300e456786e31362241c4848cc31d92361c1de854d2c1e2b0203fc0730b8a01fc1b28aa301022b440478355182e2b042a18f1f005e0304064870b0f6a17ac0df85a8819300e47ac8ace818300e456786cf0dc61e4c56b408f807229f4567807f06ca2a8c0408ad100e6153456081bf0a86189408689f104ae244c481889d103e31bcb0093670c4235243e681190be2007a040c07f06ca2a8c086807303521a3c53e90a51582180c78f802f00aa00e45678ad30c4e0c2c0df80a30da236444a18949195a3c1c440890b0dba58043e681191ace49449b3801e80ff024c01c8acf00fe29f41aa80e901022b4403989b1011e2b5c2e685cf037e) (ReplayFast.packedGroup 6 0x644054815900f504760198ad51a2600cc2968ad481eb00cc56a85610dc61d744ae8c191471037e4ad8cbf12c63b2466294291ab64a0a044c01b169a0ea2039c56926a20342026c43f24561a2432c8c8f126e04942a7821112c24d24385804d011215dc2be934b0a06179c395807281131a2421f8659126e049491582110d02168c2d2844d0111020e2a780828113153c56a8083a9421d84044895a80e71b3c2e2930f02e6463c0ab8381153a398c54d404d8ade24dc21f8689191e020c03986fd009a4b5a041c56f017e24dc344843f0cb204944b0854f03c6323c36780f5009a04748e1808301be2b543b08fa312ba0e1460c837b13d9037e5798bfb150d020e2b780bf126e10fc91586890cb20494108934907d6078c64786cf01060bbc23084bb009a01cc06f92b70e7e0f9409f8af3150e2a6c1c38dcc827f44cc13c4125887e049209dc6cf256e3e8c07192ae826b08ac1e58348825f259c3f2895b16420f340c383fc82231d1424f810f87f6062420141058596100a065c6e911ad02ce3a1850f0f02068c1cf8116813f0f3c5e292f719910246399867280e7308406f857680bf2594485895b17ae146a02ad40d1aea550a006c3cf0019010e774829a803708e411d832305da3ff2009c0cb0025005e02197df035a005c05940138ac2004c02f805500960dd4036801b0d0e00bc2e4877b014601cc1bb809e80e71584009805f00aa012c051837500da00bc2e480731a0a5902039c02f00e601942f585610026017c02a804b0146006c343877b10460dd403686c90c9e09b43e9844319f611d426d85c3028e003c1628b0f0bea17cc0d185c9130225fc7928c1910121dfc3c192030a120aac69640738ac2004c02f805500960dd401785c92dda5b0a025c04b0035017e009802f0ac201cc02a83750c2e31f4048805f220502462aa8aa080bf172402a950f00bd01ee09b882d03f501ce2e4897f183200cc02fc56106ea5e52009c561005e01cc3bd805f0026043a039c0730ac200bc6ac803306ea01b42aa80650b9201ec8968fe914a20c4c982897e80f72b0c7e786e32f9501ceb10877b005e17243e0813f17c6039c68e84f912da3cac526404b86ea012c2a995f50e49010e0ba81c480270dd4019400981e21f7c01983750036032c004957709ae0442004c0090fbe2af42dc8aad01962b8457b8091002629c402185a1159600cc1ba807b00d9010e06580730026010a078c5550065004e009868f060a2b5a048c091002603c40828a7081e32b5c3ef837500da032c57b8009157a16e45568ae10aaa2b2c03dd23f15962bdc2a1957719be01ec4c08985195a3c947888cc31216152c807848d0d3a464400f40b98e3a087c6bd404394b22ab4538804301962bdc00487df157a16e457089c506ea15540368acb01725f9491f87b301e21c7416a81fa8123032c434403d8ab24152009c0cb0fbe004a004c03d019619fc065812f007a55dc57b8acb00122ab41e78135150e3324048949513021134574888128921a0209ac0cb025e1f04667412f807a0024065868704b100f62aa8ad68027006c03940098196002457b85550079002606587df025e0024b108a59157a032c565810b00262a1c56b8b4906ea0e1c036412f819604bc6ac8d290cdd04be0658af70eda1f7c05c411f846a46aa087ca1d00d9035643081fa80cb01940194013841a1a3c5f288990cb2158c2538012819b031c06784b880cb01943bd80070f810196065802f00ca1a94051811900da033492940658bd6043c06a80651bee401a032c0d5021e03a408c806d019a001c01780652ae60f241c694230126293434f8a6481ab032c64d900680cb012c392806517720354a2041198ee600ca087c0e9158d035606a80070a9e5a1c00d95f50012123c5cc40d58bd60462066c6cf019a17ac36986e301d22b1c56180d50cae19540878119a00e1ed4b4387312645043e036877b000e153c0179687003656f4afa84d71cb22932074c5ef019600ba06ac5eb158e1dcc80387b90f6a0f943988458819b032c803802f019a1b8cab986871935033601785ef200e17ac066806d05721a3c3468a6515420c04a6240cd8ee6401a065c007006503263ae895b197e18944b18b5f1752257462a8c91119a115c7518543090a108c23140bb9622037c52740b58bba36142eb948302a20a0a04ec5dd1b0a175c142809c80770e7ca3e8fa28073424c019c039159e00cc5338073016a2b5c3df830101762b4c05186d12a1a1d3453e894b13ca1f9401d867708720e1441a8411149d00ee05a8ad701762b4c01c8acf0066299c051950d14fa00ec03686d106021d344a587e5128638a44ee83c315a252fc3068a4e817700cc533830100e602d456b87bf00722b3c05d84c3071e0b8c53e806d070a476a05dc03314ce0c0403980b515ae1efc0648797087205f405d8a7d00760ce403683570786293c8f58fc111422b044408f93179102ee05a8ad700e61efc064843902aa1e543678ab30066299c1808039159e26c40f980cb07320334656885710ea47dc88489950175033605a8ad700e61efc064843900722b3c0198a6706021e5436781f301960e1c036839902aa26c445089431abe3554756825d0e161c642c382ad15a103260198a67060201cc05a8ad70f7e00e4567838501921b3c37c92a314fa07cc065d26d1142))))) (q (q (q (ReplayFast.packedGroup 6 0x2c941a5820701a6299a02ac03315aa020c56889670fca257460c8081002a0f040e389b1051e35bc39886c728ca0154367877f0f02550c58585cd070a078c21a91b514f900560198ad5013a2b3c0418ad1002a2b5c3af895d18321b8c07a8780802b00548c78039002a020c4ad8bd715b239ec568401581062b440198ad5017629f42a68ac10eba256c59080c5152200540ee96d11b52056a00ac0bb14fa0314548809d159e020c568854d158200540198ad50eba256c65f896316be18944d887bd0e16164c5d48dd5100a51d40c1831b0432044c06581e0818b0a3c9ea40bb81062b4404e8acf0c4a00cc56a81c7136202a43b08a9112c6256c4b38ffd1e8e2d7c3f2854d0e16164c1c28c851582060c44782e906222fd204ec08315a2027454880a914fa081c2a68ac1017602463798090817700cc56a8ad702761d8432d8963083e10fc4668ec71545027600c803315aa3d1cb7d838502e24adc0a9844102d6196c22d8a7c8123027410396c1088245e200ac0911e8e5bec0d281710029024605d870b01062b4454881730f5a164c0488ac10272031456b4139830600cc56a89b10ec225744b1895b18322d7c5908cbf02720c220b9c52f2d02183a062c4c302e502ee00c809903ba3ff454880bb0a4e1b1406287b702ee2c443c6949702e505de3678a9100662b546cd8ad6817702ec062c54d0c1102ee7fe8a9100320264145800f062606940cf818303ba17ac33987b7158202ec36293230189056e5278df514cd03160418ad100662b543b0895d0cb6275456740bb95220c4c0418ad1038e00cc56a89b10d9e02ec56b87611f4645844ae895b072e0e5460c8b21197e1dfc2e680a081770a1410086f916221e340ad818081070064040872b01063d3c72a809903be0a2c14282430cfa0fbc339817d08ee529c248814f093205dc2be878b2b3d020e040872b003205ec04080331bee1f14040872b0a9a0f046fb80bb02fa1b341458b7b018a053c226803315aa0804588878d07ce020c0ce853082fb020439580190a4a4dcc5358477264613d40ef867d02ee12642be40bb81021cac0198ad5048608640ed81df0d8e1b3427b876512b62c841a4900306162a4453e80bb2c31020604083c100662b5456c876112b62f5c63e94a081032b640408ad7006605f45488ad50ec2256c5eb8cdf294105f63e1838e810300cc56a89b10ec205f44ae895b152230645eb8ffd1e8e23647ca870b070a17cc3d187810f060f7c37486eb010105f6189803315aa26c481f91750ec217cc4ad8bd716424c34244417b813206ac0ef83ef296105de05d8a91017e02a453e80e1149e0ffca5040bb8e5600640198ad51ffa2dec14783c11ade149404c86c718ee090c11887c514ce311c05d4175890e19a2079c1b301e604520b9c0a914f905ae9e584410a8d057e314840482bb50d41d4415b8e7205ec071894502b500160028ad682b729f40548a9082b30e74148830b2c09054eaf582da828f0b4409fc6b30d6e18cc26f85130b2a1302092c0e10c05032e0ff8a6681670f6c0d181ce800b00cc56a89b10dc604fc05980cb0ebe2d447648b5f0c4a0014114831512ba256c7738b8b1e9a320c60c8b2103d60d241e6849f116a051c9aa906d2c0204942b084810865051e1d083f10266138c3aa41258dc600cc56a813f1d923ab45338b5117160734a4c8625024a29f40f1803912b62c841a6906d01a737d4069413f80662ecc56a41258dc607b445340cb816614fc09240b380662b543718ad10ec2258c76480cb0e9a04fc91a8e7909ca02ca09fc03315aa1d844ad8b2112ba306462a877b29320c540a8930707820fc456c8d8f027e2b4a065c03315aa1d844ad8b2112c63b244ae8c1918aa1b8c065850f0eaa051c0e3815107e24d541d4906c828f032c38d8124827f1f1472a412580662b5456c876112ba3154371877b0c7239e405984db2c021394312862701b64a0c56980cb13a2141c78d40b3936200cc56a876112ba30643718b0b14fa1e041cf83851cf205a44b18ec912b62c84092931b18aa04cc425813f1716051c116834907e20f343a680b30ea9051e0198ad50ec2258c76486e31aaa3ab428780ca824b00cc56a876112ba306462a86e313621d5c1858e790f021914b008a7d02d20e141cf81e3086a46d451c40cb80662b543b0895b16422f5c4b18ec912ba24b460c8c5513620cd43718125073a0e841cf8a7d028e032c7d683cf19921dfc0a881530eae58041c9415386920f84239938903ed0546a4c83150691051e3718e9b100e3f44313871309d2045c42f88d326861ae40e5827a819739e43b08125073e0e841ce838512b62c844b18ec912ba315437180cb0eae0c543229601027f10d40f1823f1c9e41b2065c6e326361ca42338939127a0f3409988510692032ca4c822c826f4c6c44d8466824b23fc4ae40f580662b5431288a703c60e7453e839f074218940198ad5070a1d744ae896312ca31547648b5f032e314c485846b024a03d4559412593620cf405f80e1149e06fc08d811501e6097400f96010c4502a61e180a88243029c6dd40a9870e00cc56a803912ce1f941fe830d12ba3174193815f21ea0fec6b98d4510de26c41b58e1d0396061405482c7172e04dc41788311086054c0ad81f90a6a048203dc387061a228444f887510de0c9c1b58e1d05a6) (ReplayFast.packedGroup 6 0xc2c4d88a3d07522b0426e8ab3044e359c86e80a080bb017451e808a80bb0a4c037806b075e0ac43cc865b0ae2178a02ac72b029e3c4c363828f2a3a14949b9932300c23e9200ac6cf01522a44567801515a61cac0a78f130d8e0a3c05284192a39005656786cf061600cc56a89b10dae1b5401c895d12c631744458ec90d4e000c559801500320292001c0030002437488791f308190056026843b1546195485a868b14cd003e007830b006652ac56a400f80662b544d880550ebe25744b1895b12ce31747648b210fca145c00783c109aa0c2c6b293a31ae608a400a888b0c5e198c105874b0a82045a00ac75f12b603e45fa825d0cc64a0a007cad901062b5c569806915b200cc56a80a91522020c56b8ad300aa1d7c4b18ec90a2e2d7c4ae8c5d18aa26c41c2948309b6003c38585931aaa36443a5874d030614ec17f83bd03f6210445a8c0706163d340fc90dd0c4a190c88b8432801f02a454883b129062cf456c803315aa02a45488ffd09b60e143af89631d92145c4ad8cbf16be257462e8be713622cec3628271051a131c265800f014a060c5a98ac10f7a17ac00a80df0b062acc174845d23360c3c318802b03b207a41fc405581062b6402a8aa300662b540548a9113621d7c4b1895b12ce2d7c59087e500ba02641e083e307ca38dc26a83fb07fa50344bd82f90e8a06dc283830b1e9a35940fd829d173a029c866409980ba00cc56a875f15a62b5c034830b01522a4456b948309b6257462e8ad313620c9404c801515650266154895d18ba256c86e936b0b0101a604c830b01522a44034837a813302a405a8a9080bb1b3c5698ad701522a441c2805d013202d602b859281330e140198ad501522a443cc85c50ebe25745f3837b050e3614559822100d300cc56a80a915220a343af895b164226c43de85eb0ce604d421b8ac080bb0e6c1cc838500662b543af89670fca2594485895b16421b3c5698ad701522a441e0830b164a359409a8a671b460f8c1f2897b0a0e26c402e813303f6064c0db8d5f0e92187a02ec03315aa13ac3728acf1f1e02dc7608ab280ab00cc56a89b10ec2258c4ad89651d922334590890b00aa0e141cc854300ba188c1f983f7234a063c9d184eb228101763678da315ad01560198ad50ec2259c3f289651216258c4668ec900ba0154276853d09d6139c771861b091a12140db84570a2a17ec48087f1031a011417a83fb05b2348202ec03315aa1d844b387e512ca242c4b18b5f136213540de84030596150c65782e70c4606540b38b9d0eae0c3c188817480ab00cc56a89b100ba1d844ae8c5d00aa01a42c0405d80662b543b0895d18ba26c403485430ec2259c3f289651216258c5af8ec9028a0174099893511f2044437885d50592475c63240838106026404ec01515a5020e1ce808281331dec0198ad507aa34e2041c0331f5e2b5203cc0351545015621786250eba150c6f290f112ba258c0f981f5119a397424683bb05be545a00ac015075100ee2a1875d1f1225941fb8e9c8033005456981c700662b544d894a100322b5c3b0895d12b6306465f80790b9e173401d85850b0601543c0839f022e02640418ace813331544d88627111602bc10584071fa1020e0198ad50a9a006456b876112ba306400a8055161629f43c083852942256c65f89b1038e2b4c03c803b0b0a0494a1a4055802a2b4c00c86d315ad00ee3b0895d183217b42f88055007501e60198ad500322b5c3b0895d18320054291877f0f063474367838514fa50d410385750cb500ee3b089670fca257449685cf0b9a185401d811710be068c03c877d010610040a68b85027d020e16c814680f304149d94055a4060e3461293192766173437083c50266094200cc03315aa006456c918f1c41006601c896518a600cc56a94a1002a006453e8539159e021c0f18055060602fc0708db1149d0156569803315aa20dc548401980662b5401c89651216256c65f8b2112c63b244ae8c5d18aa528400a8ad30ac200640548a9100aa020c3cc83852906136c04c8acf010e1b440b68b471d6e14840f1841f14ce01e4568823103c20c2c34e8373173a0ccca3581bd02ce1364311853311e902660198ad501522a4402a803901061e641c2845b291d020e4b18b5f1d92528400a8ad301061b3c0488ad11f965bf455181fd14cd02460198ad5009a2a8c6c88b8f0e16167c533408380662b540548a9112ce1f944b2890b12b632fc59089631d9225744968c5d18aa528400a8ad30ac226c456780870da205b45a38eb70a42078c533807915a208c40f081a106161a7498d82710e0a068c0fd84db022e22441cd81bd26862e7420186b702ce02063a3862280f3258c5af895d125a1c34ac98fcb043206d490981e080ab177c05a401580662b543b089670fca256c04080550ef600540418ad100f229f40548a91051e35bc0968acf06164daa03cc055040200cc56a94a1002a0f040418ad101224dd4567862501922a8c04c8a4f188e4be4533838503fe01e43cc409980662b542d2824d01c2299c2be905b083e0e145b381e31c9d01e6588878d292d01560198ad50ec22b5c0198ad501062b4403c8acf0c4a01546ea8313152101e656b8081002a026403c8a9081330064019828f1ade1cc404c87ba80f3256c590895d00662b5400a83c101062b4403c831314fa)) (q (ReplayFast.packedGroup 6 0x1f9400f8ac10786357c6698dbb223e058410f821b01fa0e2412e8d210eaa502c29c85c5198a09dc559401f92b62c8400c8a4f0586299c00f8aa317921a24075818a803f2b642bf89670fca25944858963119a3b244ae8be700662b544d88b8f0a8642d4367870b0f3217141d986230c362acc0db81bd0bd614643de85fb078223ec48088fd085a0634460842508561c642328484803326c40df801914ce083419e8c0f017e2b4c1e1803912c6256c4b2896716be2c8462987e519a636ec08d80f31a92100410c80ef00820bcc134868b0d2e2b445518229090e2d6a00cc03315aa0f0c623401595b2000c53e8005159e225401983ad0a722acc1b18ad50ec2258c4ad8859197e005452782c314ce0c0400f81e3040e083c00c824b0432088c5688a3d011601dc226951d04861ebc1498528803f0eb419e80dd18421b0200cc03315aa1d844b387e50602357c4b2890b12c6216476489b103c6081c1258253043e088c51e8ac10bda07ec0d187e9008e2e3c2a190b50032119c16f86d50c4606f400f401985fe357c17e8d21251a1464125822308cd00560198ad5000a2b3c0018a7d075a14e4559876112ce1f941b1877b136204340df8019002a0a8c20083c106fa5f7c1818e8f067100660df810d00662b543b089670fca0ff484283c114ce0df41068d6c802b00542e585c7065500563b081bf12ca242c4ae8be70c461504992832a800b00140198ad5002a293c3b189670fca06fc0018a7d00320e141d68bd307f900663bd801100662b5400a8a4f0ec6259c3f28965121625745f381bf000626c400c86cf0dca51f43cc85c50c461d242018401092e00c4195401980222acc0198ad5002a293c3b189670fca2594629895d18aa06fc0018a7d136200640f18d69067a02fc08a802b0c8610c4214888b1a3e073405785cb063e10d2015c63f180900660088ab300662b5400a8a4f0ec6256c59089631d92257462a863915b2550c88488a7010e378c5688aa30eae036c00c8a670d22025c9fa805717a500666aa8ead0a1e04da00ac03315aa0044559800314fa005400c875d083a25744b1896715ae3b243f2802b15220eb401d835314ce26c41808d551d5a416c201810f05b20f040de852904ba09c40f8880c807700cc56a863915661d744ae8be706720cdc05f80dd03c6021c2508566805700540088ab300662b5400c875d12ce1f944ad8b2112ba21bc62a89b106260f0c6dd83fd07f60db41b58151037a02b414c8b970db613ea00ccad9000629f4367801500662b540088ab30eba257443780190eae189c06d863b15a617141ea8c9f0d8e486c5484019802200cc56a8ab30eba259c3f28965121625745f38015021a000c4d8900f1116007418a802b07961b9c00c81bd21c2172c9a88623085208d414f402ba01e0ff4a0681bd003304f422f881500e500560018011002a2b5c53e838500662b54559863915b226c43b0895d18aa00ac2e285cb0b8e1e64367803b154601541c482a700324ddc043405580662b5456b8003070a17143cc86cf00222acc2e385cb0ec2256c4d8832b022e042442f882b00662b543b0895b1642258c764895d10de31544d880550c8610a41da40558eae189c1e18dbb263609f401b403b9a6244245c7862b054e10d2015c011156600cc56a876112ba2f9c01d900f005500ee4ae8be700634c94559402b80222acc0198ad50ec2256c590895d0006005408689b11cba10bc551802b065604f440a803102420342018cab30066347c56a402b80222acc0198ad50ec225745f38c550006005456b838515b20e241558b57003329f454882970c720c0c686884d1d02299c109852912a635bc568873508da1a1200ac03315aa2acc836876112ba2f9c2b2810d00662b543b0895d18321dfc1cf89b107421bb409e881517ce1dec214801500020344210401598321dfc376930506a2347a008c0190751003e37286e7037a13ec24a837103a2082a001c03315aa26c41858003001e1d7c559895b17ea189c04e400f8ec2257462e8c550a423ee462e8be71116403c018862901620334602400395b2003c568808315ae2b3c01c89631d920054001801101223abc0158aa319764604533870b1aa900ae0198ad508fe2e3c9d58a6680230ea45678c2102aa1bcc56980a9152200e44b387e512ca242c4ad8b2112c63b244ae8c5d17ce0c2c559803b025e00ac0308d7300d60f04045801080570c2c19380c700b615042e3861b0c4617ac01593a307820fd43de870b0ea100ae4d8802b005250a420d403b80662b545598acf00722594485895b1642258c764839900c215042e3803b0c462a8c1f983f7274606643a84003801e2b445678ad901062b5c001805509b601741cc806880bb00e44ae8c5d0616396c0f1865700d21a2c8448a6680ab02a4548831d00aa0174a41879900de0ea42f1406fa5261e62001cad9063a00cc56a80a91522020c56b800f15a22b3c02a8ad3002a00e44b18ec912ba31745f3830b1362071c0488eaf1566222c319806b0006171c2b2841f08560da4551406b80662b5417f90891f1201e45334003a1ba000c25c4015801e2b445678ad901522a440418ad70072257462e830b063a26c4367801500aa2b4c36b86d500d2071c00c888b156618cc86e84b880d30c740548a9100aa2b4c030c03912b632fc590895d18ba) (q (ReplayFast.packedGroup 6 0xf0c440800f000e449c1c38875064e007c82a810d0a9e09540808ab1173e206c86e92fa801303c4013800f000e04648938881260e01b482a80ed00120e1c43a88f103da07d41e18327003e02fc00c8f1100263f3c23d8987170e0d643f2900b09aa3534014810104ba06bc6ac881b02462a842138224804f003c004811900da0e1c43a88f103da22040039127260e0064009823f01d2009a004c009001e046403683870786004c11f80f1000e449c5619573136a3c7c66f803d1c5e29444c0897f130e03fc07e8cc310de1f941b5802903a23564552922705c1002608c806d078600dc0048fcf005e2602004c0f10f3a004c0038119200e00242a7804b1ab2232a017c00f000e04648938881260e086443a803700da0e1c1e1801301e23f3c23d8987005e1f944db4037801e046403683870786004c11f8007224e1d6c0748cdf007a25fc1248e2f10de0dac0e8802799be261c3f2838700522604661803d01fa03fc1e18026805f1a5408c806d06b20874133400f800e03c453d8bf10232004c893800f14fe00dc017854501ce38bc4c08d590432330c4cc858316de2a0201bc00717dd003e3ad8041000e03c453d8bf1133a046403683c30026449c07397431c5e00f46ac898112fe260c4c280fd14ee330c4378ec91216150c42491c92322188454081d314f2331c856800f082d009e20982e0802f01ec58740138066001c02d400980ca40140138008800f001c64d8000800f015c3ad8041023201b400383c90026005c5328301135a22c404780b9006e29345ff861115422ac425280a30e3617940fd8ac3007222844a1911f0712019a01cc42f195a3c942a582df0ac900de08c806d079222c405c8301011e1e74a5f88a1113e227442b888110de2f5c2fe9055161e483c61f82190e1607ec33e882d10c21a3401b8aa1248230d200bc0070026046403689ad06aa06a434787bf005e00e4558805d17fe293445883e9037e00fc2f590050be617d40138fc7012e2b0c046803b1a92446402481fb070a15042e384310dca52f43118c67002e241c061833f195a0b542dd403b805e046403688a1113a22045eb85fd19aa28c410c870b08d200ea024c1bf1a92126c88c403f837e33244c08985130e220448587e5269a18848c38d49223214ec24d40398d1e3dbc2b54013800e04640368009002600e402b8ab100ca18441c68a4d056a24144878c190fca5e648428ac30ac6299201ccbff0d1a2fdc0048013000e2ac401c85b2800f00040088007009200bc08c806d01d215fc7e7897f183200fc00487c10026035c1408236807f03a4003802f023201b47e789831d92260466180110afe01245ff8061004e38242f289170296156c2c18585088e11340768b7700a200fc3b391af0252023406e854904e500fe48b8b77004e052c5ff8775111233fc6bb867b142a3eec39696d50d9e00fa024c007005e03a408c806d1f9e2614485897f10de260466188811e4a15fc0088007005e03a408c806d3006004c61485851bd64e6c8708009206e03f40af802714a21a1c0244061805e03a42bf811900da1d6c1aa83570c2e3f3c189803d130226144c382491eae03dc07f8f251102330c48587e50b06290c994903727364fac88f840f0712028202ec68f060a000202dc1190a09015e2aa800080ab3824000404781aa09ea020c033000900ee89d847c80731f04019c007000100c608380008023153c0084023836e0f4c1fe40198042008c196401580da2a62002c02f15e9000e3898df08003000c1e78003000a29f401c895b17ae30fc4b387e51f2a2c844ae8c5d17ce26c4185930b1ae607ec0008a4f00222acc16f8d328003000c0198ad5000a29f401c895b1642259c3f2895d18ba0c2c6b98bd7261631f456087a3187e13547ca89b1021a0954000829d038500160198ad5162a000c5eb83cf00063e5400a8a4f000a1e943d1803100322b5a018c1bf00662b5400189b10ec24ecc8ba896512ce0e7c48587e508020b341c984e71eed00660df803315aa0c743bd876112ca259c48587e508020ff40a682a311260e9c0b48080802b0c74001810d079e00543bd801100662b54002800313622acc3b0895b12ce2f5c59087e51f2a332466687a3187e006468f85cb0c2a171c295809e80330064408801f01a205947f5401f815644d200cc8190346040416b834e802b00cc56a800313622b5c0088ab307aa1d848ba811d12b61e0c5eb839f19923eb41c94005800a00cc56a800307921d844ae895b12ca259c02f8bd71642242c3f28b0f18fa00541e489b1037e4464200862307120e2c166825c802b30fc189809500020952002c03315aa000c1e48bd900662b54002838907921e744d890070bea17cc30a876112b6259c5eb87e5161e100416681fb05be070a002c3c9178a4bdc7e740038022005456b803315aa000c53e8005159e26c455983d50ec225744ad8be718322c8465f94550f061dfc1c2839f003202fca1a8339067a08341b0810d0aca13ac08b813d102a034405580a5014e155c18c9111158100660198ad50ec225745f38420802b0014567800314fa00cc56a89b1002a2a4400c83852546136c3b08313078625744ad896710de2c843f28dbb06d60db41fe83fb053202b427d401980662b543b28019149e0b0c5338301136225744b1895b12ce2f9c7648b21197e) (ReplayFast.packedGroup 6 0x154031870b002209d43af89670fca256c5eb895d17ce1bcc3c985c5175e05fc1c2801900d6008c587804729b2268453a83b723360a5c15982bd15ca05043a08081058a097499040638de61e4c5d7817f0d8e1b141598b6900e101560358ef3002201ac00c801d0ebe257462a8ca912b62f5c85c91450e2a018c56d4001817a000404794831f3d0066001803d0022006413a83310d121a2c3af815712c63b2402a870b008e282202ac6f30d8e1b144b095f522f100665e2806b19aa1d7402b8018803b000c01e8054803301ac00c801d199a2b0a00ec95d17ce30a44b2890b00d61c7438d801d0dce1b943a1860700fe028416f8622803b01ac001803d12ba31549d680551992018c5f8401980d633540088ab5002201ac00c871d0e361c2c4d4865f079e1d844ae896312b625944b38c551d922164590890b0fca01cc54f97010c0e068c04d874502a20072039c00300d6004423780dd146234fc10c8a8d01b6035a00ec71d0e36150c5c78d870c0e0bfc03f807d1082213c4a8822d260d00666668ab0800700640018013009601ac28e803d007601cc05789831d9225fc4c08e29002200a4056857f0c5a00fc032801d0c5a36442888b5b00ea3d3408f40af961e032a056c03b009600bc03780b920ea0914066806c80e7006401d8003002601ac28e804b002200a40078d250a2201cc2bf80ad130225fc6568e29125a3f445ad8fdb054222fc448934280e7003c01d80130c5a012c017806f20ea3b54039844b244225fc4c281d105fe242c057400380d6006428e80ad13063b24001804b1aaa36440218035006d000e05689851216260c7648981198601ac00c803b0a3a012c0088029005e01bc8708002819b18e4a3d88950b8a0d740134003807e06c4001874b0d3a0972065c047002902be014802f00de0d9c870888b015e0092056c01900d6147404fc0650f45006603597170032015c5e2956f00d5006602b801880c7315462e852117ce3eb47ca931d1f72466c14e4019807a0064023d47b015a00046104019807a0064000808f29061e5400c85c500c60044367804700e20afca418e0b06790066031803d00d600440658c9f0f360e143b0895b17ae034c3b0895b17ae01ac066895d18ba259c3f28cbf1642197c023809f004633d42f780191cb6302418584bd01fa07cc0f682e08197018c00886cf0196011a069cadd1b2a2b0a066d14317e2316a023c06b06c6011c11f80d30ec225744b1895b18aa2f9c62e8ec917ae2c8406a80cd201e466c29080df1b4a0cca065c3ad0195018e03580111572018c55840e58d2e31a404140dd88de1a1206bca6329264b92023c0470076003c7398042808f1d7c06b895d12c6256c62a8c5d1d922f5c0238add150629b4aab8521258207cc8fb84290eae18ac0108328808f24b438796b70e9a0bfcb498fb9008d035e06b8ab881b70eb41788a3d051e186206bc36f156a29e4313875f114e25744b1895b03ea07b44968ec917ae011e6f3920f0e1e50a40ca804681ab2b749668ae281a7450c35f40d19aaa010a023c04716f103261fd83fd03660322066d2cd158d032e01e8796819306e41de408581c604ac3458ebd088210ec038808504620aea062c0870d95030e118976c817f4f3c041407f8e3a01fa046c72d011902ee5eb8c311c2e07ea005c0ff01fa002a04ac09501632514041408d811a1b12055c09106f902a642f82c504f5029619c833d041a0122025c041014a003c36780bb017e010c06180270152005402582070cae147434484a5006d012e05280ab0076004401480bb0096003c05886cf0192031420f890306d238c401b40c98aca0314470404b8f3a1b3c2e285c9009600e2054c0c3004e0294007879d013a02a401c40c38f3a029400786cf0186005404e8039007a02b2062cbd717ea1a9c3d040c3897e02fe052800f01761e74367868b013a00e432a803d060d02ee055803b0026015c05c40ad815a51ea05cc06f20a1011e1688046816f10ec32a40b58a9a00ba058ca3d00dd02b63ca808f290502ae020809d0616009c052879d0072003c03680a9807a2252053cc2b01090296368803a8147502401340a1837a06dc256409f958e1b44561409d8da600ea04dc161092a361a04cc7570161025e80f84c48003176c000409582860002048c1490001023e2ec8000811b133c000408b89a20002043c4cd0001020e48b8000810305e400a402180420332012c02508bd01e662f803e80ef170c0004073ac3e004c01d800f1f563d2202ed127002a009c7e783870b6e38bc4bf898710de1f9402e836b09aa0fec056829903a22e5a003c00722b501be00384fc80db001c04d400b800e002a035c00701c901a6003919680cf001c2224065800e5c8a030c0072bb5017600395f080b7001cb4a4051800e57ca025c0072a9d012600383608087001c537403f800e270201ec0070f8500ee0038aec8073001c5794037800e2aaa017c007159100a60038aba804f001c542401f800e295a00bc0070d41004e0038ae6801f001c56f40098812001e3ad8041001e046403683870786004c0788007224e002444688a113020dac8ca95bf18fa2c3c1388a4d0ae61c2c0518d7706b2264c02186cc8013003c08c806d070e0f0c0788027001217cc00f8a4d1c6e2e1c00b401f81e200243ce90070bea17cc013811900da)))) (q (q (ReplayFast.packedGroup 6 0x402f86cf0dc601d40074001800e00cc00680190066017c01f8009000200a400980050e2a005c03287a313021ba44c387e51e4a0184367809d008a196cafa841f0d8a5504b4085070a5e006c00f85ab0191006e00b80012bea0184022803d004e01dc00d95a900c5009e02f8013000a1c542e284ff00aa019a00bc017000f00cc004805f002600ec386809d0002001c0258014802f005c00cc03300be004c0218223000a019438a810308f1005e03080e50d9e00cc006c00900be018400980050e2a494c00d8014800300cc02f8013000200ec030800d008624dc01b800500ca0d7c22b80b4801b002402f803b013a0062000c00900be000402d803900c1000602f800100c20114040801f126e00dc2a6802f002e0054020808b009e014c03e800d256e01c41319737004d005e02f8009002614dc95a400180be002403086cf00d6016c00080510082005c024807d016e01fa035c6cf00c20204072803300be00dc00f8013000a019438a87a3130214dc05a4001887e1b3c000406180be0182025c05f001200fc316802906c60014032809f2bbe57644bf85d10ba60c5460c892d0f021acc1c2839f04e2045c05483ec800f017c00480050096001c929404780be002401f800f24021bbc08b403f80be00fa020c00d00b9006e0418073051e006c117804100ba0fb2020c6f5018900d60418041018500260198057006a00244ad8bd7199a011a02fc05f0ebe256c5eb8033008e015c666803480a30144044808480bf023468a808d006601ac00887611a6e25744ad82ab17ce30645eb8c811f5a017c1d0807a811b00cc035801100ae0754ade40018a8e0002045c0a5000102260b58000810b057400040818ada000203fc217000101f6258800080f30364000407582560002039cb4d0001018e6e7800080bb4f2c0004055a79a0002029c0e3000101460708000809f0cdc0004045841a0002020c1ff000100f61a98000807302240004027814e0002011c07901650076000812b1d7a15b40318501009e01c404282c10149003600084410dea151a000c00d00821e740068027007e00e4000865f00ca00741858449068e18e443a88810046227c44e8c1917ae2c2c68e934f1f5a30fc1f086e902ce12b2006c00d007a2974180803315121d7c4ad8bd71f5a259c3f2895d183201544ce820528ca4c54200899b00f500f6006803315121d7c4ad8bd71f5a313402a899d007a29ec70b859103f608141579208807b00040068033003a1a2c544875f12b62f5c7d689670fca257460c8055133a08143d19465262a1c2c80f80971d9e53cc0c1807a801b003401e80350ec2256c5eb8ccd001a01d201ec00d00ea00341e7830b00020044029805d003a1d7c4ae896312b6259c62e88cd17ae2c843f290dd1ae604c43d18c090e1601fc10c918102661a1490a8044801b00cc039806a800300cc006801d0c7200040238a8915d627243b0839d061625744b1895b12ce04bc69b8c07007a30647648b5f16421f949a78b0b026a1ba4028813d02663d3442181fb03f2088c0938d20800301f4000405185ce04440b1813280030004028407d80e62a041028bde80c300cc03040038dea000a03dd31d03f6481409940798bf20f743d240758066011a028cbdf00a101ce3b08c4d00f212aa006c005004e00e401f800d00250006000810a80cf0004033406380022d0a004c00100110186000806080bb00044e24039800200e202ac001150d014e0008abc80a30004574404780022bda022c001155900d60008aca805700043844025811a075a011c3cf02b1008604586cc803b00440198021001e00a400e887f128225fc000800500721b8c013803f06160f847d68045004600944b98f250056014c099402b874607d49364025a4ba03ec099402383f601fc60e9234803b0004010800f007200a4013803f183203ec371877f1c82315462e8be7004a026400e402180422ad40008abd2a4629e2010c02114fe2fcc0008ae1136a008a010c021006600046a795230055008601980350042000401a865f138a2bdc3af895d12b6315462e8fb917ae2c842908fad02160c2c6048131187e43740d1807d022e213c8fb822c806b00045438a89133a39e43af85d10ba625744ad8c1917ae59347d681330176479a015c0010ebe25744ad8bd70eda2bdc5748b170f46189445540218ec225745f38c5d183249740158021006900ae3b0895d0eae0092010c62b0c52014c010802b065101161d285d3019e4472012cc5517ce30647dc888b24ba390418880252ee215a201ec3a522d634da01ac76312ba3ee43ae895d183249740b78dd506220094ba78b6680471d8462684aa803b15a414a80c7068100060198000803313840094003810e02fa000c03d0002011c001803d00021bcc3c98baf02fe09d400c801100a2008c1db40018032011401a89870fca25fc437898110ea0074013800f002200a400186a5007a000426a8015061a0e1c70e80a31ae60c941b580c7164d00d601a806b0f46011600c806b000600f41e48001002900d600c800f002200a4001803d00d6007401a80650032000c352803d00d6000402e4035804e1c54009871d0e3600fc03785f50f3e000403f81a3002a01443f4838720e643bc03d804507f60ff426a842d0e8e185401a8431006e39746094023857a050200cc03d0006) (ReplayFast.packedGroup 3 0x227c44e8271110230645eb9307187e0f8410c80b300f20ea4014400b8066017c004800b001e001c021800d0782024c1c2801107da0a3c041401180021cbc0008f13051a32dc01086cd0062021c016802a801b017c0008009000e010c180800f001a1c2c48c8f37070a02aa006cffd0105002e02f8009007e00440148015000a003c02b802f00da0f64005898112fe220441e8c190c5218ac07d8047041603f41a5400b801200fc02f83d9000e003c37180430182385c2c880b3001a25b4440883d021218a4005834a800f00cc000805f000a00d4004805f00ae001c00a806f23990036004803f12e6260401140078012)) (q (ReplayFast.packedGroup 2 0x56145bc8385074209c40a283ed10ce0b1413d81cb1b950036001800900be002c03480050a3a0162005c00300be00ea003c0030012017c04e4003800e002c00186f5256e017404a40038002002c00380250122000c02e80b0800f00cc004803f00be005400580070086001403683d9071a0c0475091851142) (q (ReplayFast.packedGroup 1 0x1c002851d013e260c764800b009a0074068400b80be000c004803f0016001c002851d001e01a4006801500ca027caef8dc512fe137c60c892d2c9a) (ReplayFast.packedGroup 0 0xcc001805f0012001c002851d00ca577c00085c900510006001800100be))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  intro h27 h28 h32 h44 h45 h48 h52 h56 h58 h59 h61 h64 h91 h105 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3384,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3974,Z875,Z875⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2422⟩,⟨⟨(R u71 Z302 71),Z3575,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4057,Z1034,Z1034⟩,Z1800,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z496,Z3757,Z496,Z496⟩,(R u56 (R u32 Z1181 32) 56),(R u70 Z1950 70),(R Z2800 u120 120)⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,(R (R Z1479 u89 89) u125 125),Z2188,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3994,Z905,Z905⟩,Z1695,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3616,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z4103,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1837,(R Z2698 u120 120)⟩,⟨⟨Z569,Z3786,Z569,Z569⟩,Z1277,(R u71 Z1993 71),Z2819⟩,⟨⟨(R u71 Z723 71),Z3911,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1497 32),Z2259,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3489,Z141,Z141⟩,⟨Z952,Z4014,Z952,Z952⟩,Z1736,Z2560⟩,⟨⟨Z424,Z3645,Z424,Z424⟩,⟨(R u70 Z1103 70),(R Z4123 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1874 u5 5) u45 45),Z2736⟩,⟨⟨Z612,Z3827,Z612,Z612⟩,(R u27 Z1333 27),(R u56 (R u48 Z2025 48) 56),(R Z2857 u120 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3933,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1534,(R u105 Z2320 105),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3519,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z993,Z4036,Z993,Z993⟩,Z1768,Z2606⟩,⟨⟨Z463,Z3707,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4151,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),Z2762⟩,⟨⟨(R u6 Z647 6),Z3861,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1426 u91 91) u96 96),Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3952,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u27 Z1553 27),(R Z2376 u112 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3978,Z882,Z882⟩,(R u1 Z1647 1),(R Z2429 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3589,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4062,Z1041,Z1041⟩,(R (R Z1823 u44 44) u52 52),Z2676⟩,⟨⟨(R Z525 u91 91),Z3761,(R Z525 u91 91),(R Z525 u91 91)⟩,(R (R Z1215 u96 96) u120 120),(R u7 Z1962 7),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3896,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),(R (R Z2195 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u27 Z913 27),(R Z3998 u45 45),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1701,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1841,Z2704⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z2000 71),Z2832⟩,⟨⟨(R u71 Z730 71),Z3917,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2269,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3498,Z164,Z164⟩,⟨(R Z972 u28 28),Z4020,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1744,(R Z2566 u58 58)⟩,⟨⟨Z433,Z3653,Z433,Z433⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R Z2750 u125 125)⟩,⟨⟨Z622,Z3831,Z622,Z622⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2062 u112 112) u120 120),(R u56 Z2875 56)⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),(R u48 Z2341 48),Z3318⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3528,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1000,Z4041,Z1000,Z1000⟩,Z1775,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z471,Z3713,Z471,Z471⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z653 6),Z3866,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1449,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3096⟩,⟨⟨Z850,Z3958,Z850,Z850⟩,(R (R Z1582 u91 91) u96 96),(R Z2381 u112 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3412,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3982,Z892,Z892⟩,(R Z1661 u41 41),(R Z2433 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),(R Z4081 u45 45),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1828,Z2683⟩,⟨⟨Z529,Z3773,Z529,Z529⟩,(R u57 Z1226 57),(R u7 Z1971 7),(R u56 Z2809 56)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,Z2205,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,Z4004,Z928,Z928⟩,Z1710,(R u57 Z2503 57)⟩,⟨⟨(R Z391 u41 41),Z3629,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u70 Z1089 70),Z4113,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1846,(R Z2721 u61 61)⟩,⟨⟨Z581,Z3806,Z581,Z581⟩,Z1307,Z2005,Z2846⟩,⟨⟨(R u48 Z743 48),(R Z3921 u45 45),(R u48 Z743 48),(R u48 Z743 48)⟩,Z1517,(R Z2274 u112 112),Z3247⟩⟩,⟨⟨⟨Z190,Z3506,Z190,Z190⟩,⟨(R (R Z976 u28 28) u52 52),Z4025,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1749,Z2583⟩,⟨⟨Z442,Z3660,Z442,Z442⟩,⟨(R u7 Z1124 7),(R Z4134 u45 45),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1895,(R u56 Z2754 56)⟩,⟨⟨(R Z631 u69 69),Z3837,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u121 (R u105 Z2098 105) 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),Z2346,Z3322⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3563,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1004,Z4046,Z1004,Z1004⟩,Z1784,(R Z2620 u59 59)⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨Z1158,Z4161,Z1158,Z1158⟩,(R u70 Z1935 70),Z2778⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),(R u105 Z2148 105),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z858,(R Z3962 u45 45),Z858,Z858⟩,(R u32 Z1589 32),(R u48 Z2389 48),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3422,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3988,Z898,Z898⟩,(R u65 Z1679 65),(R u48 Z2450 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3603,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1833,Z2693⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3780,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 Z1234 57),(R u7 Z1978 7),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z714 71),Z3905,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2252,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3479,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z948 u91 91),Z4010,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1725,Z2541⟩,⟨⟨(R u65 Z405 65),Z3639,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4118,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R Z2725 u61 61)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3820,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R (R Z1318 u89 89) u122 122),(R u56 Z2017 56),(R Z2853 u120 120)⟩,⟨⟨(R u32 Z751 32),Z3927,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1529 u96 96),(R u105 Z2309 105),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3512,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z4030,Z986,Z986⟩,Z1757,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z453,Z3668,Z453,Z453⟩,⟨(R u7 Z1130 7),(R Z4139 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1904 u69 69),Z2758⟩,⟨⟨(R u6 Z638 6),Z3854,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R u121 (R u105 Z2106 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z814,Z3946,Z814,Z814⟩,(R u27 Z1547 27),Z2363,Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3569,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1022,Z4052,Z1022,Z1022⟩,Z1795,Z2639⟩,⟨⟨(R u27 Z486 27),Z3749,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u56 (R u32 Z1172 32) 56),(R u70 Z1944 70),Z2787⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2158,(R Z3104 u122 122)⟩,⟨⟨Z868,Z3968,Z868,Z868⟩,(R u32 (R Z1608 u28 28) 32),Z2401,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3385,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3975,Z876,Z876⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2424⟩,⟨⟨(R u71 Z303 71),Z3577,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4058,Z1035,Z1035⟩,Z1803,(R Z2645 u123 123)⟩,⟨⟨(R Z521 u91 91),Z3758,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1210 u96 96),(R u70 Z1951 70),(R Z2801 u120 120)⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u27 Z907 27),Z3995,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1696,(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3617,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),(R Z4104 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1838,(R Z2699 u120 120)⟩,⟨⟨Z574,Z3787,Z574,Z574⟩,Z1286,(R u71 Z1994 71),Z2821⟩,⟨⟨(R u71 Z726 71),Z3912,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1499,Z2263,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3491,Z161,Z161⟩,⟨Z954,Z4015,Z954,Z954⟩,Z1741,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z425,Z3649,Z425,Z425⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,(R (R Z1876 u5 5) u45 45),Z2742⟩,⟨⟨Z616,Z3828,Z616,Z616⟩,(R u27 Z1334 27),(R u56 (R u48 Z2028 48) 56),(R u56 Z2862 56)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3934,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2326 u125 125),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3521,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z995,Z4037,Z995,Z995⟩,Z1769,Z2607⟩,⟨⟨Z466,Z3708,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4152,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),(R u56 Z2764 56)⟩,⟨⟨(R u6 Z648 6),Z3862,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2135,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z845,Z3955,Z845,Z845⟩,Z1575,(R Z2377 u112 112),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3403,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3979,Z884,Z884⟩,(R u1 Z1650 1),(R Z2430 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3591,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z4078,Z1043,Z1043⟩,(R (R Z1824 u44 44) u52 52),Z2677⟩,⟨⟨(R Z526 u91 91),Z3762,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1965 7),Z2806⟩,⟨⟨(R u7 Z695 7),Z3897,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1484 32),(R u105 Z2197 105),Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u27 Z916 27),Z4001,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1704,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z376 1),Z3623,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1842,Z2707⟩,⟨⟨Z578,Z3801,Z578,Z578⟩,(R Z1294 u58 58),(R u71 Z2002 71),Z2843⟩,⟨⟨(R u71 Z732 71),Z3918,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,(R Z2270 u112 112),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z187,Z3500,Z187,Z187⟩,⟨(R (R Z973 u28 28) u52 52),Z4021,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1745,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z434,Z3654,Z434,Z434⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z625,Z3832,Z625,Z625⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2063 u112 112) u120 120),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 (R u27 Z1539 27) 32),(R u48 Z2342 48),Z3319⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3531,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1777,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z472,Z3715,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),(R u56 Z2768 56)⟩,⟨⟨Z656,Z3868,Z656,Z656⟩,(R Z1450 u61 61),(R (R Z2142 u41 41) u58 58),Z3097⟩,⟨⟨Z852,Z3959,Z852,Z852⟩,(R (R Z1583 u91 91) u96 96),Z2382,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3413,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3983,Z894,Z894⟩,(R u65 Z1670 65),(R u48 Z2437 48)⟩,⟨⟨Z315,Z3598,Z315,Z315⟩,⟨(R Z1053 u69 69),Z4083,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1829,Z2687⟩,⟨⟨Z538,Z3775,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1973 7),(R u56 Z2810 56)⟩,⟨⟨(R u7 Z704 7),Z3902,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,(R u105 Z2207 105),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3458,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z931,Z4005,Z931,Z931⟩,Z1715,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z396 65),Z3632,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),(R Z4114 u45 45),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1847,(R Z2722 u61 61)⟩,⟨⟨Z583,Z3808,Z583,Z583⟩,Z1309,Z2011,Z2847⟩,⟨⟨(R u32 Z745 32),(R Z3922 u45 45),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1525,(R u105 Z2303 105),Z3257⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3508,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4026,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1751,Z2586⟩,⟨⟨Z443,Z3661,Z443,Z443⟩,⟨(R u7 Z1126 7),(R Z4135 u45 45),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1900 u69 69),(R u56 Z2755 56)⟩,⟨⟨(R Z632 u69 69),Z3839,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1415,(R u121 (R u105 Z2100 105) 121),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),Z2348,Z3323⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3564,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1011,Z4047,Z1011,Z1011⟩,Z1786,Z2626⟩,⟨⟨(R u27 Z480 27),Z3721,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,Z4165,Z1163,Z1163⟩,(R u70 Z1938 70),Z2784⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R u105 Z2150 105),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,(R u32 Z1590 32),(R u48 Z2390 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3424,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z900 27),Z3991,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u105 (R u65 Z1681 65) 105),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1834,(R Z2694 u120 120)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3782,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 Z1235 57),Z1979,(R u56 Z2814 56)⟩,⟨⟨(R u71 Z717 71),Z3906,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2253,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3483,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z949 u91 91),Z4011,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1727,Z2547⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3641,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u70 Z1099 70),Z4120,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,(R Z2726 u61 61)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3823,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R (R Z1319 u89 89) u122 122),(R u56 (R u48 Z2019 48) 56),(R Z2854 u120 120)⟩,⟨⟨(R u48 Z752 48),Z3928,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1530 u96 96),Z2311,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3514,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z987,Z4031,Z987,Z987⟩,Z1758,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z457,Z3670,Z457,Z457⟩,⟨Z1132,Z4147,Z1132,Z1132⟩,Z1905,Z2759⟩,⟨⟨(R u6 Z641 6),Z3858,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1422 u91 91) u96 96),(R u121 (R u105 Z2107 105) 121),Z3052⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2365,Z3328⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3570,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4053,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1796,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z487,Z3752,Z487,Z487⟩,(R u32 Z1174 32),(R u70 Z1946 70),Z2788⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2161,Z3158⟩,⟨⟨Z870,Z3969,Z870,Z870⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2408 u45 45),Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3386,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3976,Z878,Z878⟩,Z1640,Z2425⟩,⟨⟨(R u71 Z308 71),Z3578,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4060,Z1037,Z1037⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z522,Z3759,Z522,Z522⟩,(R (R Z1213 u96 96) u120 120),Z1952,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u27 Z909 27),Z3996,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1698,(R u57 Z2490 57)⟩,⟨⟨Z368,Z3618,Z368,Z368⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1839,Z2700⟩,⟨⟨Z575,Z3789,Z575,Z575⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1997 71),Z2823⟩,⟨⟨(R u71 Z727 71),Z3915,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2264,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3495,Z162,Z162⟩,⟨Z957,Z4016,Z957,Z957⟩,Z1742,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z428,Z3651,Z428,Z428⟩,⟨Z1110,Z4126,Z1110,Z1110⟩,Z1880,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z618,Z3829,Z618,Z618⟩,(R u27 Z1336 27),Z2038,(R u56 Z2863 56)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3935,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1536 32),Z2329,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3522,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z998,Z4038,Z998,Z998⟩,Z1772,Z2610⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4153,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),(R u56 Z2765 56)⟩,⟨⟨(R u6 Z650 6),Z3863,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z847,Z3956,Z847,Z847⟩,Z1576,(R Z2378 u112 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3405,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3980,Z886,Z886⟩,(R u1 Z1653 1),(R Z2431 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3593,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4079,Z1045,Z1045⟩,(R (R Z1825 u44 44) u52 52),Z2681⟩,⟨⟨Z527,Z3763,Z527,Z527⟩,(R u57 Z1223 57),(R u7 Z1967 7),(R u56 Z2807 56)⟩,⟨⟨(R u7 Z697 7),Z3898,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),(R u105 Z2198 105),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4002,Z921,Z921⟩,Z1705,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z379 1),Z3625,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1079,Z4111,Z1079,Z1079⟩,Z1844,Z2712⟩,⟨⟨Z579,Z3803,Z579,Z579⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2003 71),Z2844⟩,⟨⟨Z735,Z3919,Z735,Z735⟩,Z1514,(R Z2271 u112 112),Z3245⟩⟩,⟨⟨⟨Z188,Z3501,Z188,Z188⟩,⟨(R Z974 u52 52),Z4022,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1746,Z2579⟩,⟨⟨Z437,Z3656,Z437,Z437⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u121 (R u105 Z2093 105) 121),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z800 1),Z3940,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1540 27) 32),(R u48 Z2343 48),Z3320⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3539,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,Z1778,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4159,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),Z2770⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),(R (R Z2143 u44 44) u58 58),Z3098⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,(R (R Z1585 u91 91) u96 96),(R u48 Z2387 48),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z3984,Z896,Z896⟩,(R u65 Z1673 65),(R u48 Z2439 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3599,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4084,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1830,Z2688⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3776,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1976 7),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z706 7),Z3903,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R u105 Z2211 105),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3460,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z4006,Z937,Z937⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z399 65),Z3633,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1848,Z2723⟩,⟨⟨Z586,Z3816,Z586,Z586⟩,Z1312,(R u56 Z2014 56),Z2849⟩,⟨⟨(R u48 Z746 48),Z3925,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1526,Z2304,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3509,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z979,Z4027,Z979,Z979⟩,Z1752,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z446,Z3663,Z446,Z446⟩,⟨(R u7 Z1127 7),(R Z4137 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1901 u69 69),(R u56 Z2756 56)⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,Z1416,(R u121 (R u105 Z2102 105) 121),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3944,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1545 27),(R Z2354 u45 45),Z3325⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3566,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z4049,Z1013,Z1013⟩,Z1789,Z2627⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,⟨(R u32 Z1168 32),Z4166,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1940 70),Z2785⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R u105 Z2152 105),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z863,Z3966,Z863,Z863⟩,(R u32 Z1595 32),(R u48 Z2392 48),Z3373⟩⟩⟩,⟨⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨Z902,Z3992,Z902,Z902⟩,(R u105 (R u65 Z1684 65) 105),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3614,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1835,(R Z2695 u120 120)⟩,⟨⟨Z567,Z3783,Z567,Z567⟩,Z1269,(R u71 Z1988 71),(R u56 Z2815 56)⟩,⟨⟨(R u71 Z720 71),Z3907,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),Z2257,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3486,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z950 u91 91),Z4012,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1731,Z2548⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3642,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,Z2729⟩,⟨⟨Z609,Z3825,Z609,Z609⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2022 48),(R Z2855 u120 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3929,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1531 u96 96),(R u105 Z2313 105),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3515,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z991,Z4032,Z991,Z991⟩,Z1760,(R Z2593 u122 122)⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4148,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1912 6),Z2760⟩,⟨⟨(R u6 Z642 6),Z3859,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1423 u91 91) u96 96),(R u121 (R u105 Z2109 105) 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1550,Z2372,Z3331⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3572,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),(R Z4054 u45 45),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1798,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u27 Z490 27),Z3753,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u56 Z1176 56),(R u70 Z1947 70),Z2796⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),(R Z2169 u122 122),Z3178⟩,⟨⟨Z872,Z3970,Z872,Z872⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2419,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3388,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3977,Z880,Z880⟩,(R u1 Z1644 1),Z2427⟩,⟨⟨(R u71 Z309 71),Z3579,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4061,Z1039,Z1039⟩,(R Z1821 u44 44),Z2675⟩,⟨⟨(R Z524 u91 91),Z3760,(R Z524 u91 91),(R Z524 u91 91)⟩,(R (R Z1214 u96 96) u120 120),Z1958,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3886,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,(R Z3997 u45 45),Z911,Z911⟩,Z1699,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z4107,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1840,Z2701⟩,⟨⟨Z576,Z3791,Z576,Z576⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1999 71),Z2824⟩,⟨⟨(R u71 Z729 71),Z3916,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1506,Z2265,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z163,Z3496,Z163,Z163⟩,⟨Z963,Z4018,Z963,Z963⟩,Z1743,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z431,Z3652,Z431,Z431⟩,⟨(R u7 Z1113 7),Z4127,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z619,Z3830,Z619,Z619⟩,(R u27 Z1339 27),(R (R Z2061 u112 112) u120 120),(R u56 Z2869 56)⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,(R u32 Z1537 32),(R u48 Z2340 48),Z3317⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z999,(R Z4039 u45 45),Z999,Z999⟩,Z1774,Z2613⟩,⟨⟨Z469,Z3712,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),(R u56 Z2766 56)⟩,⟨⟨(R u6 Z651 6),Z3864,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1433,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3095⟩,⟨⟨Z849,Z3957,Z849,Z849⟩,(R (R Z1581 u91 91) u96 96),(R Z2379 u112 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3410,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3981,Z889,Z889⟩,(R u1 Z1656 1),(R Z2432 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3594,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z4080,Z1048,Z1048⟩,Z1827,Z2682⟩,⟨⟨Z528,Z3764,Z528,Z528⟩,(R u57 Z1225 57),(R u7 Z1968 7),(R u56 Z2808 56)⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,Z2201,Z3200⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z925,Z4003,Z925,Z925⟩,Z1707,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z382 1),Z3627,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z4112,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1845,Z2713⟩,⟨⟨Z580,Z3805,Z580,Z580⟩,Z1306,(R u71 Z2004 71),Z2845⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,Z1516,(R Z2272 u112 112),Z3246⟩⟩,⟨⟨⟨Z189,Z3505,Z189,Z189⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4023 u45 45),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1748,Z2580⟩,⟨⟨Z440,Z3658,Z440,Z440⟩,⟨(R u7 Z1122 7),(R Z4133 u45 45),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1892,Z2753⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u121 (R u105 Z2096 105) 121),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u1 Z802 1),Z3941,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u48 Z2345 48),Z3321⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3543,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z4045,Z1003,Z1003⟩,Z1780,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u27 Z477 27),Z3718,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1156 71),Z4160,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1926,Z2771⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R u105 Z2147 105),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z856,(R Z3961 u45 45),Z856,Z856⟩,(R Z1586 u91 91),(R u48 Z2388 48),Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,Z3987,Z897,Z897⟩,(R u105 (R u65 Z1675 65) 105),(R u48 Z2444 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3602,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,Z1831,Z2689⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3778,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1977 7),(R u56 Z2812 56)⟩,⟨⟨Z709,Z3904,Z709,Z709⟩,Z1491,(R Z2221 u123 123),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3465,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z945 u91 91),Z4009,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1722,Z2511⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3635,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u70 Z1095 70),Z4117,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R Z2724 u61 61)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3817,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R (R Z1317 u89 89) u122 122),(R u48 Z2016 48),Z2850⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3926,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1528 u96 96),(R u105 Z2307 105),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3510,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z985,Z4029,Z985,Z985⟩,Z1754,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,⟨(R u7 Z1129 7),(R Z4138 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1903 u69 69),(R u56 Z2757 56)⟩,⟨⟨(R u6 Z635 6),Z3841,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,(R u121 (R u105 Z2104 105) 121),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z811 1),Z3945,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1546 27),Z2361,Z3326⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3568,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z4051,Z1019,Z1019⟩,Z1794,Z2630⟩,⟨⟨(R u27 Z484 27),Z3724,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u56 Z1170 56),Z4167,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u70 Z1941 70),Z2786⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2154,(R Z3103 u123 123)⟩,⟨⟨Z866,Z3967,Z866,Z866⟩,(R u32 Z1601 32),Z2399,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z903 27),Z3993,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1693,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3615,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z4102,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1836,(R Z2696 u120 120)⟩,⟨⟨Z568,Z3784,Z568,Z568⟩,Z1275,(R u71 Z1991 71),Z2817⟩,⟨⟨(R u71 Z721 71),Z3908,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1496 32),Z2258,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3488,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z4013,Z951,Z951⟩,Z1733,Z2551⟩,⟨⟨Z421,Z3644,Z421,Z421⟩,⟨(R u70 Z1102 70),Z4122,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1853,Z2730⟩,⟨⟨Z610,Z3826,Z610,Z610⟩,(R Z1321 u122 122),(R u56 Z2023 56),(R Z2856 u120 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3930,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1533 u96 96),(R u105 Z2315 105),Z3291⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3517,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z992,Z4034,Z992,Z992⟩,Z1763,Z2594⟩,⟨⟨Z460,Z3683,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4150,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1914 6),Z2761⟩,⟨⟨(R u6 Z644 6),Z3860,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1424 u91 91) u96 96),(R u105 Z2112 105),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1552 27),Z2374,Z3333⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3574,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4056,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1799,(R Z2643 u113 113)⟩,⟨⟨(R u27 Z493 27),Z3756,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u56 (R u32 Z1178 32) 56),(R u70 Z1949 70),Z2797⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2170,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z873,Z3973,Z873,Z873⟩,(R (R u32 Z1611 32) u64 64),Z2420,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
