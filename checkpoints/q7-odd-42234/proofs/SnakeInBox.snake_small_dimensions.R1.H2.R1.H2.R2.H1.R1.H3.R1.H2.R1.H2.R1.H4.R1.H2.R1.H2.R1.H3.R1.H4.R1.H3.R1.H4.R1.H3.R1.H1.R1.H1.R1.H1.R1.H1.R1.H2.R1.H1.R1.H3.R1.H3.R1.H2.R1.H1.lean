import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2447209 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (lf 3020251173) (lf 46734412161093) (lf 131407411962027)) (node (node (lf 954848893111279762) (lf 109961363914776) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282388643) (lf 6241787981) (lf 132507191877809)) (node (node (lf 4093911069) (lf 138552693194836) (lf 4093911069) (lf 4093911069)) (lf 16711622837) (lf 981901281160872082) (lf 25636626542)) (node (lf 94569275629730) (lf 69823216672815) (lf 121510733455565) (lf 3162395))) (node (node (node (lf 1679517) (lf 3424615) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 581699) (lf 132507057873101)) (node (node (lf 100066162565266) (lf 128654135607336) (lf 100066162565266) (lf 100066162565266)) (lf 846777897163571364) (lf 1695823) (lf 203416228479026)) (node (node (lf 1302559) (lf 136355548954736) (lf 1302559) (lf 1302559)) (lf 105016045559987) (lf 990910679573102740) (lf 1153061708849987774)) (node (lf 100617059360931) (lf 140200551866527) (lf 139652943790238) (lf 3211569))) (node (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 119310502109321) (lf 7584211023)) (node (node (lf 119307817394313) (lf 102266795671606) (lf 119307817394313) (lf 119307817394313)) (lf 105015642742935) (lf 16040845519) (lf 25233924152)) (node (lf 14966841503) (lf 1548349) (lf 1558296054712647754) (lf 3195139)) (node (lf 128104984289447) (lf 12685025441) (lf 128658095751330) (lf 3391803))) (node (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 16174686377) (lf 129206509478091) (lf 140203773485231)) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 131955422757064) (lf 1153058409375531192)) (node (lf 11476967587) (lf 139100906021037) (lf 1810525) (lf 3244301)) (node (lf 58827831894059) (lf 5033746499) (lf 136355079848104) (lf 3457353)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 117111478853827) (lf 1071986469458690218)) (node (node (lf 2080579607) (lf 128653061865496) (lf 2080579607) (lf 2080579607)) (lf 6863008549520194945170) (lf 7315628109) (lf 141303419314385)) (node (node (lf 6241624093) (lf 136354072559706) (lf 6241624093) (lf 6241624093)) (lf 12416524441) (lf 1531274456545771540) (lf 210015244632126)) (node (lf 1368103) (lf 12819325103) (lf 139103053766813) (lf 3211553))) (node (node (node (lf 647199) (lf 3391851) (lf 647199) (lf 647199)) (lf 4228259887) (lf 13826064583) (lf 139104396091597)) (node (node (lf 31338296188951) (lf 139649252048936) (lf 31338296188951) (lf 31338296188951)) (lf 846777897163456660) (lf 5302214727) (lf 1859795)) (node (node (lf 2080595991) (lf 139654620758136) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 188021991850006) (lf 141304359002353)) (node (lf 100067236438178) (lf 12819341497) (lf 23623073824) (lf 3424565))) (node (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 8560262142083443769540) (lf 7449960527)) (node (node (lf 7969822190145161576596) (lf 1490998) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651925142) (lf 7583965263) (lf 141303956299961)) (node (lf 1297054836638056472) (lf 68723570860077) (lf 1558295504352788506) (lf 3293443)) (node (lf 128104984289445) (lf 17248493729) (lf 196819964149830) (lf 3277117))) (node (node (node (lf 10182836931263069331474) (lf 3539325) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3959857203) (lf 120410416439491) (lf 1144046262788145326)) (node (node (lf 120407194820755) (lf 119860189937736) (lf 120407194820755) (lf 120407194820755)) (lf 12416639157) (lf 5704933443) (lf 208915598770236)) (node (lf 15235080355) (lf 16980091061) (lf 6241869853) (lf 3162383)) (node (lf 129204361732267) (lf 13356277955) (lf 59930565173323) (lf 3293515)))) (node (node (node (node (lf 145140366901257) (lf 3375457) (lf 145140366901257) (lf 145140366901257)) (lf 11611234469) (lf 112163609419970) (lf 1941613)) (node (node (lf 10256632915856673923090) (lf 139648178307096) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363464596172608782356) (lf 15906480331) (lf 9445818464107210014896)) (node (node (lf 14832345243) (lf 1966192) (lf 14832345243) (lf 14832345243)) (lf 9150418326558640242840) (lf 121510599237829) (lf 141304358887615)) (node (lf 3154452519) (lf 12819292319) (lf 995415378645057692) (lf 3227941))) (node (node (node (lf 1695919) (lf 3342701) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 1477224663142154308) (lf 1080994218401956012)) (node (node (lf 119307280507029) (lf 116560312827956) (lf 119307280507029) (lf 119307280507029)) (lf 34638307581975) (lf 14027448519) (lf 17114800375)) (node (lf 10805829783) (lf 105015911211163) (lf 119311307448473) (lf 17249067249)) (node (lf 31338833158153) (lf 12819308721) (lf 1859683) (lf 3359031))) (node (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (lf 11879702701) (lf 8560262142083443769480) (lf 8523735119)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 12396716465226540220488) (lf 141303956185305)) (node (lf 88521290514584) (lf 11658617006051033448476) (lf 121510733373595) (lf 3449251)) (node (lf 8560118009301034123428) (lf 1153025970829459616) (lf 1612349146315407398) (lf 3547567))) (node (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 981897982156300482) (lf 1657386792662171696)) (node (node (lf 981871590655615122) (lf 136352864600136) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639145) (lf 679955) (lf 141304224522429)) (node (lf 1351717) (lf 139100905971869) (lf 68725718605853) (lf 3326223)) (node (lf 102816082649251) (lf 13624729795) (lf 13355929156955920744490) (lf 3342673)))) (node (node (node (node (lf 13423149193) (lf 3490145) (lf 13423149193) (lf 13423149193)) (lf 12685025453) (lf 1630279) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 109962437656616) (lf 100615985488019) (lf 100615985488019)) (lf 103915996995733) (lf 14832738501) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 131957099724906) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 990910679573217476) (lf 140204310257855)) (node (lf 3691372583) (lf 105015911309487) (lf 140202699612367) (lf 3162411))) (node (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 128107668906183) (lf 7584211051)) (node (node (lf 101715631349909) (lf 131953475846196) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835849238) (lf 14966972619) (lf 2039929)) (node (lf 12819095707) (lf 855787295844221082) (lf 136354006204568) (lf 17249018097)) (node (lf 97318121824421) (lf 17248542881) (lf 7181459523) (lf 3522871))) (node (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686383) (lf 12175256455500821782594) (lf 132507192090799)) (node (node (lf 10404224882845128286226) (lf 119859250413626) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772715033) (lf 132505178579145) (lf 1153058410315186392)) (node (lf 3422871587) (lf 16980091067) (lf 999920078253867162) (lf 3383707)) (node (lf 8560118009301034107016) (lf 4765294659) (lf 136904835670185) (lf 3342661))) (node (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 12550840499) (lf 5436448843) (lf 141303419363565)) (node (node (lf 1946378261) (lf 1736788) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 14295916739) (lf 140754468700348)) (node (lf 95119098552483) (lf 34638576148511) (lf 8389369933) (lf 3162391)) (node (lf 837765199746654370) (lf 8338874188302428700867) (lf 130307900334283) (lf 3490133))))) (node (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (lf 4094009387) (lf 1459208065542299714) (lf 131407411765419)) (node (node (lf 954862087519248530) (lf 116558433779736) (lf 954862087519248530) (lf 954862087519248530)) (lf 12282388627) (lf 7315529805) (lf 141303419347177)) (node (node (lf 6241394717) (lf 139652204838996) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 1744981) (lf 210015244632126)) (node (lf 98967322140834) (lf 69823216672799) (lf 139103053766869) (lf 3195163))) (node (node (node (lf 1679533) (lf 3457383) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 647239) (lf 132507057873069)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (lf 846777897163571348) (lf 5436465227) (lf 2023651)) (node (node (lf 2214846491) (lf 138554572243056) (lf 2214846491) (lf 2214846491)) (lf 105016045559979) (lf 5570617367) (lf 1153061708313116862)) (node (lf 95668787273890) (lf 140200551833775) (lf 139652943691934) (lf 3309873))) (node (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 128106595131529) (lf 7584210991)) (node (node (lf 119309428072601) (lf 109963377180726) (lf 119309428072601) (lf 119309428072601)) (lf 135801968320663) (lf 8781650092566125297862) (lf 25233924152)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 1558296054712647706) (lf 3219847)) (node (lf 101716168335497) (lf 17248526513) (lf 7449894983) (lf 3440955))) (node (node (node (lf 29139004497941) (lf 3441021) (lf 29139004497941) (lf 29139004497941)) (lf 1080961229026328744) (lf 120410282221763) (lf 1144046262788374734)) (node (node (lf 120407060603027) (lf 138550948364346) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 1728595) (lf 2072701)) (node (lf 15235063971) (lf 139100906021021) (lf 6241869909) (lf 3260685)) (node (lf 10994736874783114616866) (lf 5570617411) (lf 1117024664621220008) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 117111747289283) (lf 1071986469458493610)) (node (node (lf 3691192343) (lf 131951596797976) (lf 3691192343) (lf 3691192343)) (lf 1482805) (lf 14027432139) (lf 141303419314353)) (node (node (lf 10805813403) (lf 138553095848026) (lf 10805813403) (lf 10805813403)) (lf 16711622825) (lf 1531270608053633044) (lf 141304358953199)) (node (lf 30239321546787) (lf 12819325087) (lf 139103053717709) (lf 3277089))) (node (node (node (lf 148439304618014) (lf 3457387) (lf 148439304618014) (lf 148439304618014)) (lf 4228243499) (lf 13826056386) (lf 139104396091565)) (node (node (lf 10330428900450345598984) (lf 100067638165556) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1499191) (lf 7449731147) (lf 1859763)) (node (node (lf 4228112411) (lf 139654889193596) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 22951804950) (lf 17249067261)) (node (lf 1384489) (lf 12819341489) (lf 193520221159456) (lf 3473717))) (node (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 62125695688745) (lf 7969930299079227113608) (lf 7449960495)) (node (node (lf 7969822186296669536392) (lf 128655075131446) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076626847213796245654) (lf 5436448841) (lf 136905775456473)) (node (lf 10805829789) (lf 68723570860061) (lf 122610379350227) (lf 3326211)) (node (lf 128105521160357) (lf 17248428193) (lf 196819964149798) (lf 3162431))) (node (node (node (lf 10182981046451145187346) (lf 3359103) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3557187619) (lf 129206509461699) (lf 1144045712696787118)) (node (node (lf 120409073901723) (lf 1638472) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 5704933395) (lf 208915598639164)) (node (lf 12013887651) (lf 16980091053) (lf 68725718605909) (lf 3211535)) (node (lf 102815948431523) (lf 13624713411) (lf 59930565173291) (lf 3342667)))) (node (node (node (node (lf 110512261243017) (lf 3408225) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 116561655931074) (lf 68727060930667)) (node (node (lf 87421443301523) (lf 98967321215016) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 2031736) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 121510599237781) (lf 141304358756543)) (node (lf 3691323431) (lf 17114325175) (lf 1135028616763703452) (lf 3309861))) (node (node (node (lf 13825851550) (lf 3285391) (lf 13825851550) (lf 13825851550)) (lf 11879702699) (lf 1477224663142154248) (lf 1135037413930401964)) (node (node (lf 101715631349911) (lf 119858847760436) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579666835947558) (lf 14966989007) (lf 16712130743)) (node (lf 12819112095) (lf 102816351084699) (lf 136903762026649) (lf 141304224751857)) (node (lf 10920724719606218145828) (lf 17248542905) (lf 876643) (lf 3408183))) (node (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (lf 132503030849709) (lf 8560262142083443753096) (lf 8523735087)) (node (node (lf 50031738724379) (lf 139650191573046) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 114912858317001) (lf 141303956185273)) (node (lf 1335331) (lf 12685107381) (lf 122610245066907) (lf 3482023)) (node (lf 8560081976655523119240) (lf 1153025970829394080) (lf 136905372803273) (lf 3178821))) (node (node (node (lf 117108525670547) (lf 3473791) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 1053955576194228418) (lf 1657386792661942320)) (node (node (lf 981886983818403986) (lf 138551887888456) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416639129) (lf 6107586627) (lf 139104127525053)) (node (lf 29139809902627) (lf 9298010295745849426076) (lf 6241820749) (lf 3178773)) (node (lf 129204361715875) (lf 14161600707) (lf 13355938164155175485482) (lf 3375445)))) (node (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 15906250925) (lf 4899528771) (lf 68727060930605)) (node (node (lf 86871620378770) (lf 116559507521576) (lf 86871620378770) (lf 86871620378770)) (lf 99517816152213) (lf 15906480325) (lf 811091)) (node (node (lf 14832345237) (lf 136355146301546) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 990910679573217428) (lf 140203773386943)) (node (lf 96218610196643) (lf 105015911309471) (lf 140202699612319) (lf 3195179))) (node (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 119311039013061) (lf 69826572574827)) (node (node (lf 119307817394325) (lf 136351522422836) (lf 119307817394325) (lf 119307817394325)) (lf 11437260579116744491030) (lf 16040714443) (lf 3080313)) (node (lf 14966579355) (lf 855787295844155546) (lf 136354006106264) (lf 1157564759124410608)) (node (lf 101716168335525) (lf 12685090993) (lf 7181459491) (lf 3178809))) (node (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 12175328513094859710530) (lf 140203907735759)) (node (node (lf 10404368998033204142098) (lf 1523770) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136297) (lf 114912791199944) (lf 1153058410315186360)) (node (lf 6644129827) (lf 103916399665325) (lf 999920078253801626) (lf 3178761)) (node (lf 1400875) (lf 5033730115) (lf 136355549880520) (lf 3375433))) (node (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (lf 12148170915) (lf 5167996997) (lf 132507192107185)) (node (node (lf 4093878299) (lf 128657088397396) (lf 4093878299) (lf 4093878299)) (lf 136901614297241) (lf 14295916691) (lf 139104060407996)) (node (lf 99517145063587) (lf 69823216705591) (lf 8389369885) (lf 3211543)) (node (lf 1053937981860438178) (lf 1613893) (lf 130307900334251) (lf 3359063))))) (node (node (node (node (node (lf 141841429446674) (lf 3539287) (lf 141841429446674) (lf 141841429446674)) (lf 7315234859) (lf 1459212463857246274) (lf 129207851638955)) (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (lf 12550824099) (lf 6241755205) (lf 132507057856689)) (node (node (lf 4093878293) (lf 1785946) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 51132995624981) (lf 25636626494)) (node (lf 98967590576290) (lf 11732412989545260630046) (lf 121510733455517) (lf 3277083))) (node (node (node (lf 13691617436) (lf 3539303) (lf 13691617436) (lf 13691617436)) (lf 1433647) (lf 113812943986883) (lf 139104127639757)) (node (node (lf 18143619768341) (lf 136350717116456) (lf 18143619768341) (lf 18143619768341)) (lf 828761849185206420) (lf 5436465223) (lf 2023635)) (node (node (lf 2214846487) (lf 139654083887216) (lf 2214846487) (lf 2214846487)) (lf 105016045559963) (lf 22951903302) (lf 1148553160883421374)) (node (lf 100066833784994) (lf 140200551833759) (lf 23623073872) (lf 3375413))) (node (node (node (lf 5570256915) (lf 3473779) (lf 5570256915) (lf 5570256915)) (lf 16040583343) (lf 128107668971721) (lf 69826572574799)) (node (node (lf 6789122479188201341064) (lf 116560447045686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 1712209) (lf 141303956300009)) (node (lf 1318945) (lf 33539064504349) (lf 1558296054712582170) (lf 3227907)) (node (lf 128105521160359) (lf 17248526497) (lf 7449894951) (lf 3506491))) (node (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 129206375243971) (lf 1144046262788374702)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 66524279021593) (lf 696403) (lf 68726792364093)) (node (lf 11476983971) (lf 12685058221) (lf 6241869901) (lf 3293453)) (node (lf 96218878664867) (lf 6644359235) (lf 1925227) (lf 3195211)))) (node (node (node (node (lf 13020446866) (lf 3490139) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 117111747322053) (lf 1062978719843958954)) (node (node (lf 3691175955) (lf 136349643374616) (lf 3691175955) (lf 3691175955)) (lf 33538661834773) (lf 13758980293) (lf 132506789224625)) (node (node (lf 10537361557) (lf 139652607492186) (lf 10537361557) (lf 10537361557)) (lf 16711622809) (lf 12544200348022960848916) (lf 141304358953183)) (node (lf 2751782947) (lf 17114325179) (lf 139103053717661) (lf 3293473))) (node (node (node (lf 1433759) (lf 3195245) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 1646665) (lf 1135039063399416012)) (node (node (lf 88520954929301) (lf 102266661453876) (lf 88520954929301) (lf 88520954929301)) (lf 34638441930775) (lf 7449731143) (lf 1728691)) (node (lf 4228112407) (lf 105015911276715) (lf 188021991850006) (lf 141304358969585)) (node (lf 31338833174565) (lf 12819341473) (lf 23622975520) (lf 3506485))) (node (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (lf 1369121227842879528) (lf 8560226109437932765320) (lf 69826438324303)) (node (node (lf 7969822190145161576584) (lf 131953610063926) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651826838) (lf 7583965261) (lf 136905775456441)) (node (lf 10805829785) (lf 68723570810925) (lf 122610379350219) (lf 3350935)) (node (lf 128105521225897) (lf 855787295642878112) (lf 196819158614054) (lf 3277119))) (node (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (lf 3959873587) (lf 129207314800843) (lf 1974385)) (node (node (lf 120409073868947) (lf 128656283091016) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 745555) (lf 1711436585126035516)) (node (lf 15235113123) (lf 16980091037) (lf 51133398294557) (lf 3244303)) (node (lf 129204227498147) (lf 14161584323) (lf 13355938164705535475786) (lf 3178833)))) (node (node (node (node (lf 11275534473) (lf 3440993) (lf 11275534473) (lf 11275534473)) (lf 15906218155) (lf 116561924366530) (lf 68726792478797)) (node (node (lf 100615582834835) (lf 100066832859176) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 14832771277) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 2064508) (lf 12684894365) (lf 12684894365)) (lf 34638710399027) (lf 119311307415701) (lf 140204310388959)) (node (lf 3154436131) (lf 17114325167) (lf 1135028616763637916) (lf 3408169))) (node (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 128106595147973) (lf 1135039063399170220)) (node (node (lf 119307817394327) (lf 1474612) (lf 119307817394327) (lf 119307817394327)) (lf 11437260579666835947542) (lf 16040730831) (lf 17114783927)) (node (lf 14966595743) (lf 7010609527555859234970) (lf 136903761928345) (lf 17249050873)) (node (lf 10920724719606218145800) (lf 12819243169) (lf 811075) (lf 3424567))) (node (node (node (lf 12013756563) (lf 3473785) (lf 12013756563) (lf 12013756563)) (lf 11879702697) (lf 1663051) (lf 140203907735787)) (node (node (lf 50031738740763) (lf 109963645616186) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 132505178595533) (lf 141303956054201)) (node (lf 2885984291) (lf 12685107373) (lf 122610245001371) (lf 3514795)) (node (lf 8560118005452542083208) (lf 1153025970560958624) (lf 136905372803241) (lf 3195205))) (node (node (node (lf 117110136283283) (lf 3506559) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 1053962173263995074) (lf 1657386792527724592)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 16711622839) (lf 6107586579) (lf 140754468831452)) (node (lf 29140078370853) (lf 1564735) (lf 8389369941) (lf 3227925)) (node (lf 129205167055019) (lf 15235342531) (lf 131407546245323) (lf 3391829)))) (node (node (node (node (lf 147339658756124) (lf 3359079) (lf 147339658756124) (lf 147339658756124)) (lf 12684992677) (lf 5302198343) (lf 13429734148749316948012)) (node (node (lf 100065759912082) (lf 119858042454056) (lf 100065759912082) (lf 100065759912082)) (lf 103916265447573) (lf 15906611405) (lf 811059)) (node (node (lf 14832607389) (lf 138554169589866) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 972894631594852500) (lf 1153061708850118878)) (node (lf 100616656707747) (lf 140200551866551) (lf 139652943790286) (lf 3244331))) (node (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 128107132035269) (lf 62129856929839)) (node (node (lf 119307280490633) (lf 138550545711156) (lf 119307280490633) (lf 119307280490633)) (lf 105015777091735) (lf 14966972615) (lf 25233924152)) (node (lf 12819095703) (lf 846779546229620890) (lf 1794139) (lf 3162371)) (node (lf 128104447402149) (lf 12685090977) (lf 15772442819) (lf 3309881))) (node (node (node (lf 29138736029715) (lf 3375485) (lf 29138736029715) (lf 29138736029715)) (lf 132503030833321) (lf 113813212455107) (lf 140203907735727)) (node (node (lf 102815008792731) (lf 128655343566906) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 131955422773452) (lf 1153058410315055288)) (node (lf 87650737709102135901454371) (lf 103916399665309) (lf 990912328639266970) (lf 3178765)) (node (lf 32438747488291) (lf 5570601027) (lf 136355549880488) (lf 3408201))) (node (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (lf 12148170899) (lf 7315497035) (lf 141303419363561)) (node (node (lf 6241361947) (lf 131955623329876) (lf 6241361947) (lf 6241361947)) (lf 12416622761) (lf 14698569923) (lf 1153060608667254972)) (node (lf 99517413499043) (lf 69823216705583) (lf 68725718556749) (lf 3227927)) (node (lf 1053944578930204834) (lf 46734143692867) (lf 130307900137643) (lf 3408215))))) (node (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 112713432342723) (lf 1071986469458690250)) (node (node (lf 1677910035) (lf 1245208) (lf 1677910035) (lf 1677910035)) (lf 12550824083) (lf 7315497029) (lf 132507057660081)) (node (node (lf 6241361941) (lf 131956025983066) (lf 6241361941) (lf 6241361941)) (lf 136901614280857) (lf 1531274456545771588) (lf 210015244632126)) (node (lf 98967590600869) (lf 12819325111) (lf 139103053766861) (lf 3178785))) (node (node (node (lf 385055) (lf 3359083) (lf 385055) (lf 385055)) (lf 3288719399) (lf 13423403202) (lf 139104127639725)) (node (node (lf 18143619768329) (lf 138549740404776) (lf 18143619768329) (lf 18143619768329)) (lf 846776247694688404) (lf 7449747535) (lf 2023603)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 103916399648939) (lf 22951903254) (lf 141304359002361)) (node (lf 100067236446375) (lf 9371806279240076607646) (lf 193520221159456) (lf 3391797))) (node (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 128107668906121) (lf 8523735147)) (node (node (lf 7969714099905612644488) (lf 119858981978166) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651925158) (lf 5436465225) (lf 141303956299993)) (node (lf 2214846489) (lf 68723570860085) (lf 12765561280206010400794) (lf 3260675)) (node (lf 128104447402121) (lf 12416589985) (lf 6644359207) (lf 3522875))) (node (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 129207314784459) (lf 1080995317913600174)) (node (node (lf 102815008776339) (lf 116561655005256) (lf 102815008776339) (lf 102815008776339)) (lf 11511025036863824265240) (lf 6107603027) (lf 208915598770268)) (node (lf 12013854883) (lf 12685058205) (lf 8389369947) (lf 3326221)) (node (lf 102816082665643) (lf 6644392003) (lf 61030211084363) (lf 3244363)))) (node (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 954875284611965122) (lf 1071985919098699946)) (node (node (lf 3691241495) (lf 138548666662936) (lf 3691241495) (lf 3691241495)) (lf 11363464596172608782372) (lf 14832738507) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 1917034) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 1531274456545656852) (lf 141304358887647)) (node (lf 30239724216359) (lf 12819292335) (lf 1135028616763703500) (lf 3457315))) (node (node (node (lf 1695903) (lf 3309933) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 44535120453701) (lf 1135039063399415980)) (node (node (lf 101715094462613) (lf 109963242962996) (lf 101715094462613) (lf 101715094462613)) (lf 34638307680279) (lf 14027448523) (lf 135255098540210)) (node (lf 10805829787) (lf 105015911276699) (lf 136903762026697) (lf 17249067257)) (node (lf 26940786663433) (lf 17248542909) (lf 193520221159456) (lf 3522869))) (node (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 8560262138234951729288) (lf 69826438324271)) (node (node (lf 7969822190145161560200) (lf 136351656640566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653868811560468630) (lf 7583965257) (lf 136905775325369)) (node (lf 10805813401) (lf 68723570810909) (lf 122610379350171) (lf 3416479)) (node (lf 6789194545579406164104) (lf 1153025970829459632) (lf 196819963920422) (lf 3350935))) (node (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 129207314768067) (lf 1657386792662171728)) (node (node (lf 837756402579759250) (lf 131954818023496) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 680003) (lf 141304224653533)) (node (lf 8338730055520019054755) (lf 139100905971885) (lf 68725718605901) (lf 3260687)) (node (lf 129205167038635) (lf 15235326147) (lf 13355938164705535475754) (lf 3211601)))) (node (node (node (node (lf 13423018121) (lf 3473761) (lf 13423018121) (lf 13423018121)) (lf 11879686309) (lf 116561924391109) (lf 68726792478765)) (node (node (lf 100615985504407) (lf 102265856147496) (lf 100615985504407) (lf 100615985504407)) (lf 101716973740181) (lf 15906513101) (lf 9445818464106941382832)) (node (node (lf 14832378013) (lf 2080894) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 121510330671253) (lf 140204310388927)) (node (lf 3691307043) (lf 17114325151) (lf 1135028616360984732) (lf 3457321))) (node (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 128107132035271) (lf 1957999)) (node (node (lf 119309428007063) (lf 128654940913716) (lf 119309428007063) (lf 119309428007063)) (lf 11437233557518980268054) (lf 13893198023) (lf 139654621749430)) (node (lf 10671579287) (lf 855787295844221098) (lf 119311240331416) (lf 17249050865)) (node (lf 10920724719606218129416) (lf 17248542897) (lf 811043) (lf 3506487))) (node (node (node (lf 14161240211) (lf 3506553) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 58829979607107) (lf 132507192090831)) (node (node (lf 50031738707987) (lf 116560715481146) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136309) (lf 132505178595529) (lf 136904835801273)) (node (lf 6644080675) (lf 12685107357) (lf 999920078253867210) (lf 3547567)) (node (lf 8560118009301034123400) (lf 1153024871049330848) (lf 132506789159081) (lf 3227973))) (node (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (lf 12282405043) (lf 1679437) (lf 132507192107241)) (node (node (lf 2214830107) (lf 119860995244116) (lf 2214830107) (lf 2214830107)) (lf 101717107875993) (lf 14698586323) (lf 140754468831420)) (node (lf 1315075283132653602) (lf 34638576148527) (lf 6241820701) (lf 3277077)) (node (lf 129205167022243) (lf 15235375299) (lf 131407546245291) (lf 3424597)))) (node (node (node (node (lf 1417373) (lf 3408231) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 598087) (lf 139104396091627)) (node (node (lf 100066162573463) (lf 1376296) (lf 100066162573463) (lf 100066162573463)) (lf 103915996881045) (lf 8707854109071898132676) (lf 679987)) (node (node (lf 8117414157133615939732) (lf 139653681234026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 990909030104334484) (lf 1153061708850118846)) (node (lf 100617059377319) (lf 140200551866543) (lf 122610177917086) (lf 3309867))) (node (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 128107668906181) (lf 8523751535)) (node (node (lf 119309428007061) (lf 139650057355316) (lf 119309428007061) (lf 119309428007061)) (lf 101717107859607) (lf 16040714439) (lf 25233924152)) (node (lf 14966579351) (lf 855786745484361882) (lf 51133398278171) (lf 3187075)) (node (lf 101716705222823) (lf 17248526521) (lf 15772442787) (lf 3359035))) (node (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (lf 16174686381) (lf 120410416455883) (lf 140203773485263)) (node (node (lf 120407194837147) (lf 131953878499386) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 131955422773448) (lf 1121531562716496056)) (node (lf 11208532131) (lf 139100906021045) (lf 999919527894007962) (lf 3195149)) (node (lf 58827026554915) (lf 6644342851) (lf 131957033337000) (lf 3424585))) (node (node (node (lf 810733705035423890) (lf 102264782405656) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550856883) (lf 5436448837) (lf 132507192074417)) (node (node (lf 2214830101) (lf 136353669906516) (lf 2214830101) (lf 2214830101)) (lf 12416622745) (lf 14698569875) (lf 2089087)) (node (lf 99517413531813) (lf 69823216705567) (lf 68725718556701) (lf 3424537)) (node (lf 1417261) (lf 46734412128323) (lf 131407411962059) (lf 3424599))))))
set_option maxRecDepth 524288 in
private def p2447209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a43758b1f93be204a58ec6390b661722428c85115bd2c6e1ba82b2931f16fc4c74b1984fe0cda58bc6110ded2c5603a82a696272bc43574b1187f6112a587c601067d2c3651387009617289c56448218c6e1c023a8c8210ea221c438049ff95be27fc408485190a21aea584c1930b952c1e0c98b058d42172c4ecc9d910812c0e1598b0190e21ed642987b495ff172c57ec87115f7214c4104a97952e1b0257cc0ff0b512bde20f84cf0a4a1fec3ac88110b492bd6401881b0f6d2bce3ac883f0d412bc600380090b812bbe3fe886110812bb61fa83ef08992bae35f8a218b522146510885095d30d043754a4f949e2b5a573c7fb0eb220442d44ae5949a2132571c08b0a4d1d563aa880295bb2b741484ae189ca141a56fc4cf0b492b7652687a48ea7208c3a988010a492b6e43187510fee2b5a56cc3050db52b5e27285088ebb007422c87e30eb92b56272893295a711cc2af4ad18e521bda567c7290de92b362e086ae9597191c2e4496f84da25ba564c63b0e012b1e1778277054119d62678674958b191c2e54ac385d20f5a560c4ef0e792afe2ba86e6957b064c2e64abb883e14a255cc6b10d5d2ade13686a08e83216c3a0495992b200aa55ac08b0a512ace04582b69293107c267866f129220d2558c26705692abe323870093db01944f6494b8b96252c40e4aad87261c7a555c41f0b992aa628982a6954f06242e54aa58eba0072551ca710dd52a864f086be926f24dc4284a9f89ca1cfe03285088e7b1cfc39e4a9d883e149254dc6bb00ca2a5e54b88569533219c54bc9c90a112a5603282909527184c548c6e714e329c442f47e390b21f8a547c3eb091a105215fc15f057e0a92546c4f70ab1279639b8a8b139e18a44f24a8b8df21bdc2c68a2e90d71bac42e875910d6250a4e7c36d139d2a2617882c6950f1c7439083971321103e24c840e950b126420a4a8394fe18ac314895f004a2a061b686f894ff1bd437b836b12bd04c6098813d07a5257e2c4895e94fb12ec257869694f7196c26b869694f30e4c39047a786d20a8a3cac7950f4d285608b849d142929de13083ce94eb138c539c50b0feb1fd4538c74f14df213c35d4a6d941e1aea3f0c83d0fc129ae1bd870494d327044274a67860e1b72532c3070db5298e3f98a6189ca107c52fc7590ff6149252ec6e714b726ec42e4a598caa262a52bc8630dcd1e56430879494ab1c14529c9ad0a49294642987fe949f25b42924a4d90da1fea525c21d05491f3601583850ede20cc3e64a498b66291e20f85c893ab0bf44ea4a4584f20d4c150477185fa09841e6474d80561d343b84a4386ea1c12520c347063928fe40e886d0fb528f6276854294771aac3044a3981da157a51bc0ed067d28d61b486f8946719443804a318c521a624fcc9f90d7528be3148a14945b1ad41c989d6926b24d43d44a2b926a1fda4f8c38713e128a613f839d067126be35989ae944f252c4354a2593762042511c241006528863a8881492c3258443547558eaa215c35f4a1f8b5a2876253870094370c0436e4a1990c21e9a50bc9cd0e01285631580249427174c36c4a11881a1462507c75110a11e0642c8780941b1d4442886bc941717644df4a098ac20d0437c4a0784f20ce23c1c85b0f05280613f8a00940b11741fc4a03877e0ce2500c359067127fe3ac886b13fb18fc38049fb8d7e27e64de870493ef1494256870093eb1d64435870493e70d7c19c49f184fe0b224f7c85512f6172a4f6c4e50a1527ae359827705de0b223cbc7530f2d27a6236855e93cf102c28c49e58b161bd24f1c6c10dd6278642789df90c2217a4eec3010db5276e1c6894493b31d3c40f49d784ee0ba416449d584c20f5a3d7c75910d61c0a3abc7570f5d274e185826103ad274642786be939f0dac01249cd937a1afa4e5c27705d60b2a4e4c7550ff1271e39a86dc938b0a4c3fc87ad90361eb24e1c7dd138321843fa49bf860a1b7a4dec84d137721b443549b98ace1baa4dbc735136b0bd436d49b386361efe3ac87be93631cac37a49af85ea1b724d6c7ff1357214c43849a98602269e39c86da934b16cc35049a389da2686211852492ff1b044bf87a6933f09dc35982ef05952676395899b86d21bda4ccc269068e0a3a4cbc86d1039265608e8595091e1274306499386ca00924c3c48f130d264625f898c931f07dc307482790ba21b4413498d848a00ca4c5c6b10e5a1c724c4c4910ab9261e24886f4930b1ab419485589307079c19d49818cb61ca438e497f90c2213a4bec08f011a24f24bdc83d104525e602d850892ef0ce40a0855892eb03b42ac497387160ce24b8c08b056925be0c982b292db25843fd496b8bee1c3c37b496986721a9c38f49678b3625962cc803292c71a8c30349618eb21fca4a4c7591291257e2c3802492bb0d8c312495b8c12183c1108491004925663b58957803a1d0e3a1875e92ab18e42e5473d8e7a00124a9c5bd08de18324a8c005003a1cf442c875c929f1b04159884d0f6321b43d8494d8ff6252e3ac884d0d75252640e85c88c4b189c3128024928f11b42cc8556928b09e41a9833892870dec3814941884a24fe23483f8927b065c0cc893b800a00ac3a0885b0ed524e63b5802a926f1b9c49ac75110c524ce35086bd107e21b4426493187de0fac303492f85ee0332496c07b0a39) (ReplayFast.packedGroup 6 0x18e42f64c51827603ba61ecc3d1221313e0168668989b13043348c4b805a168a2d0c5bf04f61aba2cec5a1005e1672624c67d0d06181a623c4f90b7a1aba622c13f0135310e57a82b6988309ec3578163054130fe15182a904f6060261ec613121d30ee42c8c2b8ace2412430c5bd0b7e003240dc86110352ade50085950a31280628e811b0a3121b613e84fb0d5d211e2c0884690c3216437483470ace22ca42dc3eb08162122422c00704fa211242ccb371169214e01080ee909720242e685238a460ada424c607105a18d2423c54d0b0a20b4012484580ea210e15282a3043a060241ec1250ed1206e40d86e6906711bc1fc482d8c0e0854307481b8ace2362407c73718551f3e1c38a00803b1f3c00e40058f9e00123a4c80f0e911fa640787e88f1b203c3c6402b906600aa3a5c8330e951d1e41987468e8b212c3a2479190961e423bec84b0ef91dd64258774901b216c41647e590b61f923cdc85b0f351f2e42c87ca8f3321643cc477990b21de23b3c8530ecd20264308ab6900f218440447c190c21f023e8c86d100d1f1e3e887c69007206c406478f9036200a0aec83d02b91a8642486a08edf211c350476790861a823b1c8450d4105763c7815c80571dbc015401d8ece00723b0c76100391d2e3b1801c800b1d2c00247498e9200123a3c74700091d163a28004962701545894ad389fe2b4a59dc4ff16752a0e39b8a82857f0a0415f4c398c7229225f2c30f17c92f661878bd8972f0bcc5cb49f384f227ca5eec21117b930de39a8be6986b0c045224b89891a2e22619c17b02fe07ea618c013019930be2368556934b11b4306484190c221044d24c2d8c3e1bda615c359142a0f5a614c46d0c0d309e26084b30d2d309634884b50d31308e1ba89f8984321c43824c1f88da130a60ec2d512e120ae41e882a90bf217c35f4c1b8026033a60cc5fd0ab91ea642987a8905321844144c0582160f423b5c6b10e3d1d7e604864d00561dac42d875f180a185c30a801c90bf217c4274c1782220ce260ac13b0671285637b8a150df1304e31086230049304631286f6981f07bc19b47698ed200aa606c21503f52ec620f8bb0981705142d74c098af6301e1a786ea980b1ba4373834f069a15e400e422f846208bc159406380c60d3c1484c03820e0a423b2c01d101e1d92600c4ed0a492ffe20f8bc1978217225fec6130dd12fee2b388f697f31a4424b869697ef04d41ea4bf584ce022c16a82b715ea14aa5f9c3590dee1be45f8c3cf07a2086c24e8bef822e009241bc8370cdd2fb65648a5b16792fae2bc86e697d318fc47e47418e8200123d0c56716791d0e126801d0e861e8251dca3b066d1f5e42587d6844f08a411382b28fab216c3ea4be786b21bda5f2c5d917c714d437047ff90a61ffc2934be18bb21b6a5efc049021a020a5eec16103092f6e00980c482cf059c0b2833697b3004c29a80cc97af159c3734bd58116220a5e9ca5b0dd1217e430885f0dd12f4629a86de979f084419b4bcd832e16dc2e54bcb83de0cea5e4c1f7066d2f1e13c8336978b0d4c1e84bbd88322ef25e1c12f021605425e0c69b0a492ec65d885c8977f0fec5dec4c508952eee2ea86da906b19bc40ec835103907060e083d49773176436f4bb78b6623ea5dac527176713b447b4bb18d3614a241bc6e913be20da5d7c085058918be19f8337021e256a316c62d004618ba589c05716252eb6136837b06392eae010801f0c612ea627b85830df22a34166c5570442043c4c38024858b0b3435382c4974f107c35d8ae50a552e9643188150af62dac3754ba387061c124c8c39b13212e862c6858b00492e7e2d684a50a492e761df83af058d2e6e26786390c2619ba5ccc2a5054204640404b978722025c1644b95892e136a56cc5d515b12ade42086a0907f21b441f8ab6972719741cf871e972309a413388c0971f125434a4b8d86b21be25c5c10f0ab92bbe55b8aef15c5276620f86a113b217223b4c8590ed12e261f58472970f242429788e8970b04645174b838d422bbc2924b81871a1c9252fca5f10992dfe134828e96fb029456b4b778e4e2dda5bdc6b10e5a1b625bcc6110dcd2b6e0328ada96ef1ac438e4b7584fe0b3a5b9c6e71456141a3fbc8530fed1dfe429877e96e31cbc3904b6f8e5e1b725b6c73914351f7e42987de96d704042d44b698b66191c58447b98fa21ee25b3c8710e052d9639b869495a700240278ad296c7181419f4b6180aa03ba5afc27f0d5d2d7618483cc96b725ec4004b59937a1c025abc2890d5d2d5618585de93571a8438089ab108520ee41e883a96a7107c267843094d31aec53485068ff313b457b47ad8ff21eb41484b518c7e107c52987008a03001c005850085630ac42e74b4f856a25f4159476d8eda00aa5a6c6d707a92d2e20f88238a4a200441e88230b912d26015876f10661e2c0a44b4784ee1aba5a2ca250b512d0e3238b0c96830dec136870516020ad259fc6b50e5629e240cc81b10312cf630986e6967700240768ad2904f209c2f746ed93c21bb259cc4090bb51fee2768ae28eb31fec3ac885d0dd52cde1a386ea966b1c543034b338c0e1aac19c49378d76184449b4b31949a20423a7c74f10be1b9a597c99710b920d64368834965b1c14595ca5b0dd52ca63738b2794b61c02592c9370d792c8e31f8b0c9643)) (q (ReplayFast.packedGroup 6 0x5cc662837d06fe1e9442e88670f7e26ec40c87010f3633dc552831f0f3233fc3b4479b8e020df41bf8269068e15e467889390c8e1e6a3d2c34704d21ea4148805d00c633145bf837d06fe2cdc374857919ee2a943b28cf90ed220bc3d2831f0f8e21dc38087c58ebe191430e47a58f52018c2bc8aa50f3205cc2f584ef0ecd00ae3d4834704d20a4429e87a510ce206457c87a510ce206442e89bb0f7e1ea4662837d06fe00ac3e1ccf1143a15e464985ac80570d1c3d48b7f02e609a41488cc5005624e43bb879b00d600f42d987668f4b0d1c3d48b7f02e609a41488cc506fa0dfc59b8c090dd215e467b8aa512ae1d2c3cc87890eee0524035803d0ed21d9c2f5831f0f8a1f1c40c8877143d17ae2f581e2836714f43e1886310e234043d587a50f2e1c0429e8a330365340e23384da83670df41bf802b12721e1459b8579068e1ba4604837f04d2255c0ba820504120c7c06d804503662bca680c86319f533fe32681e295f315ec57c4cfd807a00dc2934cfb90e21f0c59b857918120df41bf8269068e2dfc6628cf702e61d9418f879f03c61d7c3804cf996fe33140b989508b8b13c401f8526836717140d94cf784d23314148874b00721e1406d49b3998a08144d987a499eb15d4676cb3713eb27d442e44eb89d601842844ce199c20572671c97b0ec5294e5298a3299c315d459b885d10ce20644318a510fee09a427285a50a4a327c5794cd58aea29c459b40f58b521c042d28145094e0f441ea876904321e1c1b980f502910ffe2ba8b3710ce206442e89bb10c61ea43fb837d06fe09a41a38b7f19c23314148817300c233c43b483ff127105760ae88b499a7160c37a86f909ee334a1ffcaa507fe1d020aec15d122913a627484eb0e81092e0b281f882bb33540ae891719da092c4528ce31619092e1258ced19b533ce1ef880887ff13a41ff850699e328742d24ced8496227c67682d305be29fc38088731076184446489af1506221c488853519df19bc26788ea8497092c676ca7f06da2a0c3128ce9922218ec4874cab861a0bd443e436d8b122a02125c89f04d21c0443887a9198a092c6558b7f06820db437c4cab86fe1c0401388710f523314670826910ea206443787c102e633a437c834105220c7418d8061024616a42b98505154a32ac3b34ce984d21c041b6c561031d092e44f870119d20dac1b688710f523384439883b0496257c37a4ce9913e1c0443887a919c21be437b858919d133ae64985a899d321cc41d824b8c2228bc48886710cde092c63a4ce78b7e07b43044ce39506228c31d8ce299cb13942934ce387ca2282670c269068a019c1484cd582ba335448a4cdf826a0f4a66ec29101f20c722f9c5ef08fa17ca3cdc7830f36078c18f803901b5335666a88f899b70b844894cd9921e2b244884cd790e228344894cd58b061be437a84f70626334e166836d139e261c24d855d19a6147a166c6f90dea0b342ac43e59942161c2c483e4975312e45c44b8b8b061be437a822109ee2ea45c58119004a261c2ae8cd3809231425c5c22109ee160c28d851f0a5e126c208802507d62e2a668c5b315e5333e1708cc584d23312666c3df0805271603289c50e7d332e323870289eb13d43a249bd8d7a26f45354cc989e620222b2c5650997132c2d24cc7828a0f4a662c34302ea0a3a661c919099e23b20c7c4e510e221d43fb8a51031e1d9a660c5c30e0132fe56488fc997b04742c84cbb935a1c0265cc0650ac614224d5c26d135532de2d98b4a996b0c3437049b58d6626d2659c37b056926ae2d98647135532c64378700995f2b8c4664cab8f321cf42dc81e282bb0c4c0ae8915116a245c482826909da32ac4388767085e32b62d9890e99571c042178ca98c8e243a652c37f06fa2562408c0a50b511f9e359853305f61b7206bc0d712a11de62998ca4885f32842c6858b07cb18940efc9cf0ded05760ae88da831f20642928c9f0b49057647c889f116a24142b1826909ca05744e0880710121424283854107ce018423d818f0a4a293440885a509461f9a002c403000a1f620c7c5630a0e11ec284806107ce12a43f3415d89ca09a42b187fd1026149429385a50b52129409283e515e61dbc3b187f310061424283854100ca01841ec842f08fe100c3e987790fc61da439e809108b6063c0b981df02b90f962b185a5094a0f9464f87f30fa2150c2a080d708f21f9e2db85b30fcd327e1f285090a0e0184217847f193d329e1348808994b0c3436e4ca38d621c82646cc8d01b103de092803f01ee0362650c6f50df20db43124c9f88061f4c64ec5b70e79326e14081a2993329ac64bc80910dd32564c383f90936126437a4c93829232463a5878a8fcf116c3a287e6991f1e1c0a44c8d8f0624e2645c9390fca116a644c4ed0a4d321e35e8c85990a0b6c17088aa990b224c16b8894990729ac4644c8184da0aca63fc1e90c1531f62b3890898f712cc25e845098f307dc3174c77828e31d626684c912b131ce03e8367054531c6045852a98df31bc44a82e510f931be16e82db10f131b6352851707d61572635c13502a131a611f824302dd319e0fb8c130c113196609860698c700c425c8c618c1e20b40fc4c5f897a12e41fc4c5d827e027a62dc87f14d621f262cc4b309bd315e25e842a958b16cc5624c5594d6233456488ca98a7) (ReplayFast.packedGroup 6 0x19143c5870110ea20643ab4063868e09a416f806310c621743d489bb05221c040328be880c709a416f806306fa0d1c59b86e90af215d42b388fd0c26186c65287650c8a1e7c380887110de1ea43e08999036e02aa3bdc4ef0a490176601805d19c221bc4ef8c3a87c72cdc58f85a4835b159c59b405d8f4a00ac39c8c03068e13dc02e8cdd10e221bc43a87a914a22bec4ef87c110322cdc60486e90ac215e40d683470dd2186c59b8579181214f428182690ef60f8c18e477b868e1ba430d8b370af230241be837b06fe255c3bd41ad84d2222c299851b00b606cc14882950eca06b44178ac50c3902ae18f817303c5017629e850318060d1c13482df00c63384438886f0f52277c3e089990522331459b80ab0dd205cc02e857906fe0df467b8aa5063e1e642f5880909de33e2670c7a50056337639c8cb38e02324631f8910991f13942924c7d899e19ca0a3c14712b131b625884dc868731442ae41b384d20d0c0d94c0380561e9439a891492df25bc2ab47a592261e9443bc2e1113d1e964e688770f4a1c12114c5750451287627f82830d5d15a62b48a1c97f716a42d28125029213346484103899e2b7c08185ac90ef21dc5cfca2712252e1e1408aa18b7e1aba50ec0d30a85283622d854890ef21dc48a496f8276157243bc8770055253e2d48cf1169121de4fe8876911b068416348778e6e24423cdc10d009201fa1a2c70506fa0dfc13483450f3625fc148481b821a147a3cdc2690f351eae4fe88fc8f370d146014757829231d42d644ad8d7a21343d8896e88f30d24374820506350ffe1bf837d1271082650e84ad086505761368cb2805700ac45a41298e0a0df41bf86eb0dce169467883490906256207ac193129d02a624584da8057245c015831302ba1b8c0948209113a159c3ca8b3706ea0dfc1bd837d10c6217443388950fee29444dd881907fe226c07a88a50fce21e42d480a9191103d616882e301e90ffe16884e70e7e03d2104c1290056057416982e105be08243ca890908f221da104c12905be0b4c168802b02ba0ffc10484790ace2cdc433881910ba26ec1be837f06ea1b8c18980f488f3231c3f38884841304a416882e105be0574015837d06fe0dd418986e318fa08221ffc37d06fe0dd418986e302ea082659b885d10ce26ec40c80f482eb15d45fd4129805609a40ae834702ea22742b38795166e0dfc1bd837d10c6217443388950f52294450787d1137620645bf82910e021afc452812911361f9c43c85a9014a3222094c4e700c21d9c2a08157025105d6015815d02ea0ffc4fa87950a0602aa0bac3ff06260dfc1bd837d111a1ae423c87ab0eae1f84434881b166e30242448567118e1acc3f382f5110a1b745c3800f02ea255c104447987fe22341be837f04d20d1c5bf8cc5052205cc3cd8567166e217443387d11376206423c8b3710ce206442e89bb12ff33c42d480ff8ed203fc647479b86f6231c68087e70f362212446c37d06f60dfc1ba8269068e1b8c189897f0ace2cdc431885d10ce1ea450787d1137620645bf8cc5052205cc35e888d08f3018c02e8cf10b4a24e44ab874108f213cc2a0488d919e223417980f492ff2424550897f141a33ea1ffc3ff10ef1e5467a88f68f2b159c67643ff87fe23e21f3c45b003a1faa094c4ab07ce24ea01fc129007e036a114caa1166d00ae0158916836b08b411481b4841324e4263841d086506de0958cf682eb05d466282090f2a06da3bfc97f052100ae670853d04d205741a3802b10ee226c3bf82d10e0a21c443787a914a2283c4ef87c1166e3024374831d063615842bc80d103b608143a587850d7622945cf887905aa225435986dd0a5e22642e280db02521e225cfc4f70a661b7428d85190d461a9c3598c6d173d1dfe13483470efe1c14438886f0f52277c3e08b7f166e0c6c10081550af2336e3b089b38f2205da43bc269068e21dc16f870510e221bc3d48a510f820c7418d89df04d20d1c59b8c090dd215e410289b2973f016c0378a8d0aba0a5400684b902e2168c0b7802d034d26ce29e83e290ef14f44fa80ab81561dfe1348347136502ae1348347166e1ba42bc88770e0a21c443788750efe1ea43e0881916fe0a4418e831b12ae2a943a58173007233dc3f787990eee009c0148129024601ac0f186130b5a02ac00784d087c72a943a587610f021ddc2e2806b01b60a5409481730a56149c1f1874493673024431885d0f521efc66e487784d226ca015c02b113d1f1643388190b511e2620f852a899715e4265406380c61ea45d2477b8ef61e2449c814910ed02462958525008602423d2c37d06fe0d1c35f884f109a277c50c89bb166e30243748b7f0af2082c4ab87650e0224e441787c4805733840ae802b0f4a23e427b837b05be0b441be837f06ea09a41a386e306262e7c43e85330ef21b843518cdb10c6217443387a91376206451980f5127215842bc857b12ae146c0ba805b0529336e1bd82df10fa14cc27b837d06fe09a41a38b3718121ba42b085790c22146428d805b19b61c0443887a915f60a540ba81ad12ae173c211893899b718dc3af863f1196233430389310ba6119c2084b9f935e14cc4434af992ae1f0c49c48778b5a2e7c25284f1012214aa3d2c15d19c2336c01541b382ea0a52015c53d036600ac3cdc34704d21ea4148806316fe))) (q (q (ReplayFast.packedGroup 6 0xfb43574e318b6617ba717c2a5008e2e62716c737146938ae1fa842a9c531bd41d786fa9c4f0b3c0e282c89c4b03b419e47f58fea1422711c6ab0d460bc41644e218d762154426897b149a2ffa70fc06f0a751fbe3f784d09c3b15d45b9c61316e520e65cd883915f630e270dc7350de938662b586e6969713945a54e178aea2cf270ac97b10e627f2709c3ef08293846076855c9c1f0fbc2084e0d87de3742705c26d19c538263fe8ae2992f13b464b870480a7014c02886ae9c0f0c240664e05819e033402380a09c0701ec28d4e0188a233ec2294dff84c21a426fec6b30baa37ee17c86da978f0d7c5e345238d3e148a20dc931083537e646088e516d223726d8cdb10595103e08d840f001202026fbc1f70c1937ce15282a1023237ca6fac27905420d761ad835d004937ce11080249be30a146f7c287001937b60fa8337048a18226f5c6e70dd618641a58aa497831a9c19c833f023a084c0124997932e29345e04de98a6e379e00a844c99570c046558a9f11553796401887489eb127408e802489e713cc27a4de3821603c2646c5490a8204ac07e8c8c9bc318941b886f88f971ce43e583d1029600923e5c73904be0f3a1c2c347069a0e143e58aa4898f132c2d285a9098e04044ac4ddf8e6e098434c4ddd803a20c430e4d2189ee34845464ddb80a63112266c4cd0ae616926d1c6ad0d4a368a6ecc11900fd375e31c88b69bab0a940268b988ef70f643bd4dd3823a044419d4dd1893610426e7c6bb10aa25ec61c4dcd80f214ea6e5c53100fd372629880c6806f00dc39e4d478426351a6e3c10f01dd371610881f89b8726ec5354dc1893a18c26dfc369022e1be26dec62b0ded36ee08983d29b73045c0a84db7822203c26dac2a3054e0c140c040898112149a6d9c2f1058936c66c282c89b5f17543704dad8e521c7a6d5c1370135302e2628c0a9b531bfc0ad4da784861c7a6d2c3d1079a1a2c39d4da3858e0b2c1c8809a9b4310ac2264d9f83460b1a6cec39d0e3d366e394872094f31ad453c4d99897e1c8a6cbc72f0db536562da8d938b6e1d126c8c5571b1f13043034d8d8cbe16643924d8b824e1c126c4c7250cfa1c826c3c2cf05e6026a6c2c24103452ab63988aac9b07022c6724d818ad61baa6bfc4e70ad614226bec39f066d35ee0fa833e96cf1ed45b34d7983ea0e7c19f441d883a14926bbc78f0b661dba3d6c0650f5a2a7a694c4e71a5135d637583411ac935ce0c9841f17e935c62ba8ae09adf1ce42e986e09adb19343b44d6b8e6e1bda3eac34d0fa935a657285289acf13dc28f4d658e0a150c1ba80d10671358e4be8ce494ef1cdc53b4d61819605340504d5f90121ecc4b84d5d8afa1b9a6adc2a507520a9a22cc3db08b135663dc82b69aaf1a9438e47c9811e149a1a8c74b0f920d426aac59b0aad354e0c982db13df27bc35e4d51871a353e1ac83369a9b0d4c19b4b078c7216cc5834d4b8472098a339c37f0e09089e1138672890311fc2408ae09a9304240828ad68e0f18dc3834d47864e07e26a2c255048d350e1a3885e9a83067c1c782c49a7f29c43744d3d811a149a69dc381045e1c0a69cc4ed126534de0a0813b067534d618786dc95bb13940328add15c534ce5be8a9e95ef139457b4d318c3e181a636c44f18da114a5b8c38d16e134be3d28ade9a5b2bcc42e4d2b89ca34a6571896d0e7d349e2b18d25828a16a2691c5b31045348625c855c9a3f08e41ea4d1d832616d415b808d0e89346e1838d1980f60a8a68bc021003e18ca68ac5291a272d6c2e64d11947e10ca687c421084624ea686c36f06e20092685c81f0b9934261b083631742009424d86f49a0f2e2c2c186f90dea0d841b1849b004934162948d0190121ff265cc4e7197133fe072855c99f70fa42154cf78672084c19f4c0d940e0cf411e8c0c851f1a741474cf585de0b1a676c81d0ce1338617f8a44845b0ad411682b699bb31cc4c949558b662552630c6ab18c133462768a9c93a321044e84ccd84be0f4a662c4e70a851dfe02d877e9877097c34a420182aa08040f14c0382ae05da3d7c7af10b92fa642e87d10a81297e35e84e514bd2df64e4876e963f10d41f484108eb729445ff40118eb600424ccc34107a125fe032850a926b1f7c4468aa50af21864373488d8af60d2c3754811850222320a3c4cf15be132c2d6857b028d1f7e1a487d58c361ba23e1ca510fee2df467247ab90e221d43fb8a5110322b5c4088ce48f4b2c7c373415b82b622d22f5cb23117116ae2db818d0b9514361f5841b891a10421a2c5590f36147a104c8190b5506de20f84308367139454e41b184d233420b9c41b0ef5056e00d891680bb13dc2c1851a8057056c2f5401b913e300c3d2802b00ba006c382886f13be2cdc055c57511f1006e39c801a80c724d4148401b80c60d140558867103221744dd870110c61ea41be837f003606cc4bf857517d1006e0558867103221744dd870104d20d1c43187a90fbe1fdc0db87ab0f86006c0338295036205cc104850d19e20ffa286c7f70faa13a43b38ccd0a190826104850909d20ffa3e1c37d06fe1f0c3abcb490b5106de2bd81b6868b02ac433881910ba26ec43187a9198a0d1c13487a905220d14380837d06fe25fc0dbc5790aea329432288fc81570df41bf8347166e302437485790aea23f430d8ca50e96) (ReplayFast.packedGroup 6 0x246a549c57515253ed62ab84f7082a104c249843509853ece072811906793ec624e86069f5f00942338c649f5b09e4304862118263be61ae8ef89f5704f409b833e9f5304dc02780a09c67008401183728c9713f471941918322192c2e54ec98b663b227d3c38f07a93e964af836b0b121f3c1c380eb079e0f4c17981509b7b0dbc6de4fa38ffa1ecc7414fa189ee34845c4855c8eff1dfc28f4f9f880e113424583f89f3b00944c98f589f3700b401786669f3312644c94f978d560a9206bc17f0551034e06980d69f2b2a3c2264f93827609fc19f8c15042607ea7c8c78101b136b632e8dac9f1f005c0e74f8d833e0b3a7c5c3a31f130e940194f878a3a280403f4f858a3e02c428c4f8384aa073a7c0c38706713dfe12f8f7d98d60f4a7bdc2370d292636260814113193de625a844a9eef0e447bac38f00651e463c887609ee711bc7874f7186ce05427b7c27705d63b1a7b6cb990102007c0c04f6b93be2f5a7b4c21704c53d9e1ce87249ecb13945c14d23921e244448288f9122e139c31f8d229ec7127439a8f6307a60f3c08b830d004a08545e1833a9ec7127410d80250222374c19c8233050a098c30f81fa97df0c2c1e783d104b62fba7b0c60b0c0e05b40fc4d6d8c9e35b27afc2f313e13d761cb871e996f191c65b4d6989ca35a435d4f5b97261c7c32d80329eb301dc15145478ad6151a7abc68b0d06088a4c9c36713253d562738563152d3d467a885589ea713dc5468f518aae039423380249cff1ed43b385b5169d29965328e7f14cd3d3e2ec852f05f21b7a7a6cda3033a00325bdc52f0ba62dea7a5c6f70dea162c6864dc186d21a9c15086f7146a087c6e04ac58c8e1d445624f498e6a10ba7a3c17b05413d1637c86f50c5234324e8c26d13a107ce0f980329e870e240194f4186ae3cfe1aa80249e7b0d8c79dc36100493ce61c683369e6f0e1c1634f3583d60cda799c6570cb200ca798c06f1ce53cbe2b189089e5b08341a84db7867a0cdc09c8db69e57187c3054f298b0a16040124f278d5a13e427d82a51e4b05ec0064f239a1a1bdc790c21f054d3c7e66e8d189e3b088410f82a89e3701dc17f8c3e9e331aec42b8819109a26ec42789df09ca15d43808c090b522a6c67887051b1608c45a44f178c4a182278ac4fd004a257c23185569e27044476a4c15828230520c2c009000e105401181849e2316042ae4f0f8c1a181c11f81f89e13181c784860a9e1b1a8c38b86069e171954632860b0e3e3c262df8f07847a07e2782c5870b1234346084de19bc21bd2781c73507c93c0643888150e0215d45d18a330ca616945d286eb0dce24e4240820d12ad2dbe3588b6e9b5f0c2c39c8dae96b7107c61c8b5b0a553bfe005846b03f53bf6142800c9df7002404d4ed5826e3b5277cc0e506793ac62eb8eb09def0b744554ef5802614e2779c65b0e393bc61cb8eef872a00ca776c13d00b11e9634b8691098a18443d285a49dd70c3c60d40a9895e02a2774c37b04da0aea544c19f15113b9e404886f0e113b9610e83369dc70bd41634ee1915a09b44554edf891e11ca76ec4e51a5a1b9a76dc55f0aae04440774ed987e210aa76bc01f0b2d3b5602780ee9baf375c45c4ed383e20cda768cecd0abe155c0888ecf892a165a766c4af09161372765ca8f0abe155c08884990b2d3b266718b1c9d8f067c1634ec585f20cfc0b281a28d4313945c186a1084610843dc8b4e9d8704fc7574ec187463af275fc65f0e393af6330871e9d7709143334eb988563ade22784510926105275ac6110c0e30f2759c01303b13ac600981d69d5f090c0194da982ea1b9a64fc69b193d2b760d58da880370a2c00d466584ce2b72331c10d0049164e33180310cc9163e2c780210b250e161a783849d5b06ac0ad401b8dfe006a56ec2d515b9216e1f7885a98c713046314acb8b662b2a6fbc5bf1bed35061788d409d571ac448b402b840a00aa125c23b0495351e0b58d469b8b05846e24ea9889e12c42294dab809e36aa753c06f00b13a9667289009d47218c3754ea18b6a10842e44e7d85d239f274fc3411d3b016c1514d6b86d235aa74dc88d19493a666c584c69d2f159c2d24835899e18e441a8c389d2b0a6c3574e938d6a09fc1ce82c69d2314ac4d687049d1f001c03f4b1b8f722c6c38f4e2f84ee2e6471780071b613a362ba8b249d1701ec18182a49d13158454849f586f627d2743c3470dd13a1617e82a09d07148c57148259ab2209265ac73919693a06358872f0ef139fe29a85de9cfb0e4c1634e7b810a322273cc161030139de1af86fa9ceb14c42254e738a62146a738c1f70c1139be0ce82c69cdb21345268ce495cb1aec5728c889cd70c0c298807b183539a63b4842318e1399e32a87311ccb0e3438f4e5f800e397a731c3690e561be2730c5390895397e0af8b989cbb099c15b4e5b87262a2272cc3590df530761338c1c9caf1de450d807e9cab002403f4e5396561c0a728c7a50b51393e24484830b5d393613b8cf49c97158c2d44e4982be0602723c87114a23392722c61f0de9390e4b88af518e139063828e3f825a149a3a7c74f0ff938f62bf86ea880315f4200850699370b2464d82c49c7713945344e398a821b9c22a86110c0d38de27e86ae93ef29344dd89f692eb13fc4ba4e358ca61c0a515ca2b1afd38ce237855687db)) (q (ReplayFast.packedGroup 6 0x102400650678a1a15740778021003e383c7875065928e00ca82ccc3b0049106e20d90590821418e27b85570ab214347ff8ff6a0c32c2c429905b202a13dc018824520ae106c21f851b1ffe2a341ca85a2a0bf283c35e905d91920b744434dc38d76213446d88c91b86245a82dca8f16e6415c019901d0aae318c2608e1320b3008c7845057848a31fc784505592ea3fac2ab5053806612e4708c4ff1c2140ee494903b0d7940864c98b1584fa2c5266ec27705d233741504fb79f6e4082828c91d11a22da4453504f8dd615d447d8bfd11f94086472891f1206249445488bf11a609a48104fb7a0462e4400d88dd1f6e230444b8b0711bd408e45c88ad115622dc458902311254016802815b172222b26fccdf9112d41367f382e9091a40fc825cfff0ab541264c982a6a08f16cc5becb7d15c1411646e861311bd410e7db8ae310fd30862d98ad490a72c2c1ba885309ee40546108fa101da03941978feb0aae0e347ee900d8b46003426084b30812102c1f780251f8230ec7ec4feb87d60032610c853201a30847f550418062168a7f5cfeb087e3f6281fc277054940ee46982d7117d1efe13487bf148140e6174884298434034429901518420e9c01885a320713fae80a84f7207530868068853202a0dd47f5903f087e14542d184c109663f947ee85d50e721a5412f83ab187e308281fcfdd207b1ce44d7503b8a363ffc7d0503990a613dc0188b890aad40de21f85daa06b013c04d500d90a63e8409c900d20671664777503191d623244878b5b110d40b618182a2a04f10f424984daa01b214c7f5cfa102723ffc27b8557091a0fac806485390a639648168b0b06ea409c7f5901a96bf1acc5af4feb961640b481890271fd540c68138fdea05f064c4aa502d8712214a66bc91719ae1c127e0c6c50d5d214e5858fc110a540a613b87a6a04f2a3c5b9902690a72a3c5b9837520520e9c81688531ffe3f7417a85d9200609dc421502d951e40ae80e855ca0532a3c813c033204b166480e8556a03f107c7b250099b8e1bea7e0c02d151e2c2c80e855d10a6155c1ba901f072a0e3c80483751f813ffe0248ffe9f83244c4fc8fc11249408e136902189ca2c1a80cce1d0d7640644274e1d91fe249c2728e1ca03f00b411b824500623d0c34a87130b45407627e84ff0019406e48b870510de40664ef8915187a38a2807cc3d0dd1214e20984170012214a7a1c43d0926105a5cfc43507d2104a585d00f16162e7c80a8f42a02f05f4111500f96162e7c80a900f00652d6e0458b5aa02b050409c8a8ca02730f448a50118dd2236c1a388b4a01f403c2df9006a01f00b45cf84f70016001c7d080ef1ffe0084806cff70821402e0f8816e9ff30e7c1d08032973f3fe4585800b151e104c5cf81411e852e7e6fb83750ab603ac019839f07322e7c804c5d91f92245a803c245047a1822802d0050e0a21c45078c87114a2b744705005915224a445f82e1115224a407a88d29ff32c2c0058415151e2dcc010800701de156c77785a2973f2e7c48b4b73828204e42ad4b0b96e62c2c7fc843f005e13dc0038d211ffe146a801c15b11b540061408fe700fa05f40124fff821a03ba7fec8bf117238547fa4ffb89761a527fcc02f16e62c2c0058007082200840778d2095572aac47a4c2182b630844724ff7887e146a5cdc2691481207640e8b9a9feb22dc61c88ae9fe71abc0b786b5034d3fc627288fc9fdf18e42d98d529fdb273c37d4fe793263f1e17482a09f6f139446b4b0b96e600c4017800b000e0dd41fd8415151e104c0108023087e03bc7f383a71616174c2ad84c11e1226bc39a8915187a3edc7e3870510de3f4e4ef8e2981561b9a585cb73005e2a3c003800b082a00840778fe700460dd41fd8fd30ab6157426084e31e1238a45854fe78b32156a7e9ca8f06ea0fec7da855d09c62a0c7e98fc296e72dcc0058fe70ba610442468fb51bee3fae2e98375122e30866108fe995f62b2e48788eb083e2b2a7f3c375071a3f727f2c3b307621a527f1c2ff1a313f866548702973f32a45cf4fc3925224ac7e18902973f2e7c3814fb58b32196c7da4fdf86ea3f7648b8fd3973e1c127e8c6bb12253f2e1538ce101012dce1428b731f9613dc690832501ca0cc41c680071fa612e46fb8fd9087e110c2ec840d0a3600947e881630d5e1acc48b890f113e23240c98ac49fb70c147a34fcf91e63f3c4914fd99222245c4fe887115f63f5e4878c3911d53f5618282a09fa73f2c27b8d21064a1bec1c6855708aa11b448a8911195a30f448b89fd10de20a4487863b0bd93f46017822307620ed41c38c351c0a01fa7e7c92b123a385461c4fcd924a2b1448c4fcb96e60e3400583fb151e104c6fb85d91f9630dc48a4fcb86ea3edc1c38fc71f931c144388afb121e227c5b488c89f8b24ac562891c9c3b38744904b0b9f8a248c4958927161624727e2cfc51c3a1aec427884d138226ec3828fc79ae2240a70ec91b1c3a23fa7e2c8fd12423f0e2ba8a688b2737dc2c984c296e72dcc690832501ca0cc42ed840d004a17740bc825b04453f0635d884d1f7f26ec7ddc9fd122d2dce1c683fb151e37dc7dd84e31cb2245447c89110aea2dca7ddc55d064a1bec48a8fbb11f13ef635b86ae9f770dd47db8d709f730a84153830301013ede3f989bb0e0a245a5b9ca6916e6) (q (ReplayFast.packedGroup 6 0x106e15e841b0d4a36244b3865d0e621c7a20dc41b159e1a2e2c18a848837106c21e868b057a1cc46e489670cba3f7e12c86949b931cc42eb84431d963624391840d0d4e197432d867f1eae2e2428b855f1f523f7c019812f07aa37241884fdf93263f8c5e183d29eaf155c8318b2d805e2e22345c2bd0d6a36242cd8599165a17040b6803302d2197438f868b048d2cb635a90850d5d28e648988f9015638ea20dc50d0822104c2f08021092612647888fb51aaa155c07780330cba095c34a83218e1a2c4a15ec2bd1472401c27e8b5707de0fac7ef841b0ac20dd47f0858308120c848098b2d210d0c8615e8fdf1472106c7f08f290a2e002c2ea8355064242dc0c1898b86020a8a190c41b1fc23ca415e8fdf147213f48038b5707d60fa44c5825f0b0a002c0048321201a3d5a4c5c39f215e25944c584b500653f8615e8a39200e13f45ab83ef07d63f7c20d8499082e174c2ec84fd165a15841ba8b5f186e245c8098fe120fe207c8284b2d89fa259435890c49473432c20d84991fbe432415e856106ea105420884f70b063ca40f7838d21621aac2df8a390aa20cf41a08b2c87370e6c1cc8032965b245459689169473182c122906d098228e400650cb883612647ef90c9057a158420a8583071a432a432ccad10ca20ac866c90f18a62442865d01306ea41fc43787051fc224aa85bc279216d43262e98410a0df08f411b82229eaf13f42af8331064a088c3468f56a00f0fbc1f584fd0c1a401c49883310abe050483750c78ac20fec8344965873e2592862c55f065e1aba861c8c905ae22d2860c1ef0c193d5e7ab82231ef619fc85fc4c3006542be1cf83a10066166432d84c29fbf42bc7ef50bd8bae10425abc14116ad42ee19e90b981da003285bc285030542d635585bf211942ce45e88d1183a223a60fc5990cbe307a429c27910a542c680381ef0c1218342368668a15f0e3415e4321865a0c8411150ad82b6230444b88ad11aa35cc43f50ab8a9a181c2608668a1531adc85050a78d621cbc50d50a585420aa413e8080a14727a40194fdd89fa3f7207ac2db01e9428635785a1213f09f40064b478d6a2d1a7eec00908de3f7284bc6bb109e21544ef897b1fce411684b90450dcd426e2728900a1331aec4945097966e22e459e88b6a0c31fdc5079060a1170a9c15082ed010141ee35d8703125141d671d8900a0af046c08e82a6a06700bc83d500585d640fa7facff511713f9e48e88f31872248a6c2c2771fcd26960b7800c8e270bb481f42bd88361c4c6c281410a9a415c15e906f12610af6389841b1b0a153482b8141200a3ca44d285170a9e152c24c8411088640cc2d183a7001a1304842860b00b2371410782bd058240840e79002a06705044b2500589322a14709800b18c600ca6c2c7130836126458f9033087e110c21e907509ee161428b8f290812422c8028d851fbe176484b802f005a04f409c906d19ce003402c827d2005425e79484f7074e09148038ce70d46425c18687790772381284ac84f13be3dd642c88da9b0b42547ef85d90d663dd4122906d134a11b484282f51b0a157c76a82ca9eeb307c7ba5095805e00b484c866919cd26960f680330b7e2692802cf2909ee0dd42e985d721361adc84f8659074e04e42af85ff212a401284fcf2919ce3f9400688452005425e84b83a6a137426c32c8657072200ca84ec2772071426e60f8ce71eea426609e8139001a0a0c02c508b88361c4c819843d09322c7c1cb83952116197c0195097a00e415c006809f0d56154402c509590da1684006508d80b20032845cc1f006542263988c3a895b238c4688927095a229a819c4992112105a389c41b0e26145c2888f292066422c0a0908d0b4600c425984c1074e41f417a89af075e3f6420485d9210a0a8c801509393260a8a7bdc2451ef5422e819841b0e263ca428b8499211a422c20485d920060c044c9884521230aa4847c17d001942368198fdea117106c24c8713211313dc286841100123f72843cfe11f9d41f639c8c3aa0f700c41d35033a0661c4c27b841b20f600241f58fdca0f71c4c27b8b5708363ca42c185850932104421e839520f641f4358872f0e3a12ec2af8b1301dd42161408283001941f62b0907d2107244c840ca6f20ff404c829507d8e62196c61d507b96ae00ca7eecb0b0abd2d5e01781391712157a389c41b09322a3c5428e13082e002427e843f16163f742af81410e262d5c2d18031074e41e639a89ae96af3f7c389c4fd0016002438987190b323e2c37b8d0d16ad41a647c8e3b1225418635d8ae111fd3f7620d8499082e2a14547856106ea41847ee85d320d2245283aca8f150a0024585907389fa157a834d0131fc31b9c42e89bb1fc2245a830c009161613f42af9033828240ca829c9df202b1b9c48a4b0b822204e4077485386ba0a9a20dd061202a106c839907520a6214c58590690a1a263483550778e1221c457d8a46a0eb0e2420d50738836214c58590718c96419e4ba800ca0c3106c4298b0b151e2dcc708906120ce41ac837c4c1006541b62e98668a0d7181c30586a906621572833c24512620032830c5570ab61aa4198860c985f13fc6178032a0b704e400684ff0ab1106e8308b0b10a6416c80a84f720c6419c00480331a4213047ff8ff70835419e585885320b6405427b906720d3) (ReplayFast.packedGroup 6 0x42d654e88c2836f06dc461505f8d5a1a940d082cea087023c6874fed84da2e0a7f0ca9d11cd3d5e3568c69203936ee08c8dba9cdb39b435d4f4d80e241226e1c0e300192cd659a855682d70f3c1e983091785031e5c490390b321c8a02ec0c700ba13dc34584ff082a0084209843f0dea1bec7ab8369077e0f140b5808318363d346e14f57818e1a2c4d84ee184da202202ec0c70d160174017896f1712119c7f64ed5811a343a4bfc90311a6360c4484131a086230202ec05d018e1a2c09885db12fe10347f64aff808e00324bfc68b151e155c4d8903480bb031c3458fe102620af42ed85dd087e017420a8a8f004215740778ed512fe32b458986b7122e36cc0c48ce915fe1c024bfc0ef06421bd20b5c6fb06d2400a063c13107f63d5c0b586a909ee13fc542841508262a3c0108023087e110c303860d1c4e3c3c770802f1b8a13fc27b86ad09c6177433489130b36156c0978137018e020c04082fd0199031e35d884f1382031c84a905f120222f44bf888ea12b0bf41524ee181de07cc260855a9c4f181c11f860c83830b5c171887c830b236c4a188c882d73d5c09882bd1dc2176c0e08185122640d42069095005e00b409f8135027619a40b5800d216a43cc35186ab0d76389c87f50f38e761824109820f07a542d6016802503f201cc85a860882d716fc6738609049605ac3578db30d6d42560988f570bb610fc0e08185206a31342d1803108da181c30586ab0b7e37140fc8213212a145c8445095922643cc28d82a70ac2425287fc84d21fe26ec48b91018c7e233453588dea1ff213487ec9bb21f31c0448b50e183d243e40065035950a10545478021004615744b78c51000e31348704ea38c1600c40fc41859eae3b8409885db087e10d40e0859b087a307c22182bd030a244c81a86ab1d463ca4877d0ed00653a8e0988f571dc2176c21f81c1086a10f460f82bd08860614489840d0b36146c75190eea06b04c47ab8ee10bb60af421f8443038210d421e8c1f030a166c81a8f2921f7153401990f78cc231fa81ac1311eae3b842ed843f086a10f460f81c10b360af42218185081a40d428d90ef80b643bc01290f714dd43e60cd816ea1ef0af450c80330cc2093c0f48247037a067c1118b91068243d646488b505ae0a42877c0730066198486bd0e5001940d6751851721de3ca2751c51b00ea01f401280330cc2435a0c2c59b07f62a1420a8a8f0042008c2ae90891daa31445b08033000e1984787860b0d46092c119903512261aec42789c11d4606140e7830920be240445e89ed111d417e05590949d470bf415180cb0682245482f80ab1d4507060988f571dc207042ed8ecb081a10fc62785610a2e3ca487a90ef213f09ec84f50f592264254879c923164624aa86cc17902dd428618480ca989f155c236851b20c6313c86c41c182623d5c77085db1d96103421e8435057a07042b085171e52428435390ef21e324544899095a12a1aea877c17f209143b633081e90c11428660f87250cc242842df85ff0abe00cc074800ca143244c85090eb8d76213c4ef8e079eea24520e0cf570ab2155c77081310bb610fc765840d08860af428d906321b2198c024812f0c0617fc00681791c0e1a9c385816f038a0702703c137025e4284703879a9eaf04c41fd8f5709ee406281ad0350065404680986bb109e277c8088914a06b067c16382cf05ee40d281bc7252072155a7abc13121b642f481b8f56a1d305fc15050e384aa0f3a86dc561210542f684190a9815624527abcf571f42434428d503989762e2280bc213054d3b8609885dc88373d5c7d0851b0b363ffa098ca8308360af41fd81310d52138c35684f709fe10542098a8f0046175c303860d18923c3c32a867f0cae05840f990031f863b841ea814d17313b861688637142e244a098c41b057a3b8480b8499150a145c79490bd04be400c4c990db207219f41e98131079e04bc85a82e9215140e68018ce7001a09f481c8dc2a1b712644c98a851e52097c85e841b057a436c33e83d3079e0bfc6dc50db8932264c5428f290a2e339c86d846d0aa2438c30486ab20723f8c04f908ca1c707a401950db98fe182c6308dc52091405e770841b21c625bc2338a8f0a1a42f421f90db0cfe180c801851b00fa01d44c98025202e003286dc41b21c625bc286843f08ce42f45478ee10a36400c03e807521b5438e770841b21c642f42eb8021004612346e4855d18a2001c79990e1a1c2182a873c347063d370e6e18912a1c7106c799841b0bc210fc77090e320c6146c844846d0b4543962df81f30c11438e20a8a8f0046155c303860b0b7e438682081f8a1bf16fc0f6860ca1bb037c07490dba1ae0092844c55721a21572770c41b0caa3b8424c8a851e52104421e90889dc3106c32a82bd128e3b8421e87310e461a542cd8259006543662ac86630092435e673800ca1ab3ffc1534ee18836195428684110c0e008401186a30e623c2a5c8cb911dc1434e1bd88c480bb3e8402e90d182763ffa862c4210a49335e8368cd68837106c8628916a19f245c48990cf18de1af2867c84d1376432e8368704a18b244c85bc6bb216321344dd90af99521c02843c8e306f62342836c8c906f6236a6b0c0cf108a3582806c8e3123a2344803c64712853f862ab8f57151d372628684110932155a567ced51c4d))))) (q (q (q (ReplayFast.packedGroup 6 0x8d26a8c05d0106446c0758f43050a0af42ed8e1b0b3200cc0f88d51050a446c0758e1b0b3200cc0f8833701ca42f42068f3e90cb21948074f4380ba020c82a8f2597523966708800c9c370a14634cf25173d08d602e8083050a1abc8858c690b321c34813823498d30a142ab8b9f171207ac0188ff2973f155c2ac848d0b270394012455386c21bea041c05d09ee13fc5478e1b1cb2017461b84f71cb2164c656841500462f1420985d9030e174c21f8b9f151e3d0c27f86ad09c6017415e83fb2026003448a808318d20ce4075855298d30d0437489af10c61fdc634876681070fec27b8e590826174c2c9891509fe00348098bc5082a008c2ec81870042020c221843f173e2a3c7a186ad00ba0af4369910d01d60ce41a0915b922e1ba48abcce9164d443665684ff09ee1ab435284e30aa60d041e286e9019e218c04d87f70ece0b24634c8c904ce44322c9ce5909ee104c2ec85d3082a008c5e282bd030e13fc35686a50d5231a400645538d5a1aa419c81670aa6164c7df4c698e5e31a2413c613104e2ff251fcb53147e3f9a634c7210ed6166463486669cb3017472c9156a2b306f4123494b995a252a8abc4f707f628e2883d14511f9424672c805ca09b0d5c0124fc9804a3c961aa8f34979f07dc19f4bc580ba0af413c8fc9178a126428b8f2906ba2f3c4294bc59f9213dc02e82791e4a2f1421f85150dae1b2c28682a50d5e38440b1800c978b3f2427b851b00ea0034792805d1f9213dc70182bd0a3641346e4807d18d62f140b18c34978b09e43578fc10d9a2f12818d0311221413603a807d04f24242792c05d1f92413421f85150a1a3844792509584f20d4c7f14f2584f2178479290950bc1413602e8fc909ee0af4701851b00fa01d4826848d1e222f0c20685e1220e0d4c3b8504d84f241328aac1eb0019441e13c85db21231034826c00d06ba3cd40124fc9950a3f2281ac2a7017e0a827e4c05d057a2a3c708841500423f24006835304f20cdc0b09142a01715d447d4fcb93be403a7e4c05d08260af45478fcb0bae384420a802300423f24751423580663efc63482350d2928e651c89149f971054010805d151e38442ee8fcb001935160cd8d449f9705ec7088ea29f9309e40c081611a993efe80580329d4709e41a98fca9c8719547d74e1b9bee0032627c6071c4e19a2066d107119d017602e80cd0d16386a4a1d12d0135033602e80cd09ee451c4a185d321921434010802309322e6436585570aba25bc62885a3000e2c4c0188657189d312e0188c4a9bf309b4721494380ba03348a389430a1a10440108023093213dc5cc86cb0aae15744b78c4d18a2168c0038ea31625313e0fc860a973313dc844851a9287451c02e85d920060334206805d0bb20c044c988451286145c8488f2895571a9c3669155043a0a8a4a1c43f019a13dc28d9153019a103421f84f70a3601f40128075228e313c0068c4d19cd03368a3805d08261764801805d082617642e98443087e10540108a8f150a451c15e80cd0d461aa42ab855d206a2c4c62840cd804600845478fbf0602245c8a080cd054206040b0860d11b623241bd8fc8819b0d040669013155633a4374886310ba2bec4dd88c9128637e2066c3012242389c30686a509fe37140668b989f7f0c0454789eb0d6609dc67a912d0312392482682a1189a0d0430389151f9a403c7df885c965f2cbc59e51558d4e1b34152515389ee42247d08b89229700bc7ff4e4385b2390a066c30114ce0f14702912d0199451e8a3805d0e4e2e2c54286f4a28f0af402e86b1228e454c8aa843f0bb22dbc397830105ea1c8438f859b0b32452c2b0891511b6244442c886315f623248a4890f205e227a8a5c7210b32166c8a5871ea2ab13dc358850d0822372401084991e22166c2cc908918a200cc28d8b130cc21b4438f51538d621cb46c491518e3e166c2cc914f8cba00ca8a6c27705de40fc357816310852d6e46a8b5b11bd452e27b851b2112031c8a4c66100652d6e43f88c116b623728a3c2bd00ba1ac420a84130042008c21f85d30bb21cbc50d87210e3e38cc2cd8d4b079e0f4c18681509387235447188d71386237a8a2c5751245450e15382a1060e02028a0c6ad0aba25bc5b0513f8c861da289ec8f31492247289dc73118761c8c2599026a01b0bcc6358a7896a7248c5a988f29557414457e900c82bb022c0ae476391ca247c45488d3225609b40c985b315561d8a89cc2c7015e0b3a89ac55b226a03ba89bc91d1ae223ea89ac4ff0aad289e5138c54a2530a941dd82a69d0b264c7424c5598aa44a446e505f89fe417a899c04f00192aae4bd8aaaa2631a944b7512f91c615d446b4fc3a2563f0a896c13f026e156a895c4e5120544068808700a2532b2446f41cd9b4a07341e94d9188da3642893c251044526960f989a49b1f11b46c7512584ee0bac150512384320dca890c607223f31342ab49a58c123abc4d2511d9d5e0b1288dc5590aba16645c451198636445e09580daa22b2b8c4445113960e21e282fc03320be0032888c31f063a08ac0f1510f81be00924e1c4cf083e35c44e18430a21b35c4458510b8b3600bc15e8d890d4a35542ac848d1712195486e51098066038c8768024a20f230c4668dcf1195441632a8722836f230c26781b6980b043c60251038e1e0f4a879c41f1579) (ReplayFast.packedGroup 6 0x105c2cb800b0bb2007c85581fb1ba6367a369c3d30da60f326c7c0831e52363c2048bc5189a36447ec4d8f8106153c15e8d8e9b23020c2a689310c1607bc02e4d8f830601725e2c1cd057a363c3968bc49b1f020c0e684990ba6105c79485170b0a14442ea854f057a363c8018aab16d9363e5e087391e821de47bf41cd81060734863498386c2260a536c27721150c5670e907514da1aec42789c113be2cf489b41cd839a102418a85da9a97079c20dcf4106750c5618a859912ce409c7724315839a102479f81cd07de002c041854d09320fec49889531b1e389c31b80330b360c5420d8f0f003e084c2cb8c4f18921bda20dc59b0ac207bc4af8fc30e0241844384315839a020c2a683ef1c4e363c019859b189e0734041854d07de389c6c7803312a63ca41078213026a0af462483d2839b020c15e805d093210542a78f290307060c6f78cf683070a140f5833e8107020c00484fd07d60fbc0e683150306155a209c8e311e62344480841f04da3d921a1c5331c050c5637d86f50aba25bc7e083291b8d060e1a1808307d60fbc20981cd09fa002415e8183062a446c2cd8c511b8e007c085841b13871764358872f07a6352c38f441ba2363144010841708361b4436b8d90862b060c1a1808307d60fbc20981cd057a312c1fd8f251b3e176465690371386406c18a843c9b3f002c79d86b3034639348014cd78d6639323b5c17f1d09060e04183eb09fa1574072896f06860fbc20981cd057a367c2cc872f0ed600cc7698637195a335c0c185d911f240262728f8f90463cd620f88ea8307002c0c14cd78e5e1dac11f840908163a042ef8f411786335a6cfc08307d613f44b7834307de104c0e682bd1e6a41046cf4f438aea23126cfcd9f0bb23f626cfc00b1e7609fc35982f51b3d3cee48b8cd910e221bc57d89df20a2404c7144f3581060fac1a183ef08263c962048fd88307060c43284070bbd3b4e13c83530602395e19b8233079d21967a088650049369612c83d2978b1ac48a8434381060fac5e281cd09fa002415e85d30e72369420b8021068536965cc86d70aba36466028c50978b07342e9808307d60fbc20984fd12de386c2cc8b930065178e6dd8e56887b23ac80f88f8839b020c1f584fd039a155a0fecdc721a9073604183eb09fa002421e81cd0aba25bc80441cd887a020c1f783eb057a104c0e68bc509fa0fac4b785990066002c004855d18a2007c0fe810b1b8e335c85e84090bc5335e59c825522052ace4628ab311052f160e68599204e020c27e83eb12de3b9401941cd81060fac27e855d087a25bc15e8bc5001231440858dc70bba1cec0e64bc5857a020c21e84fd07d625bc2ae80091b8e31440858da5178a175c80182e905fe433a5e2c5e104c20f3416882f119ae245a59cc255079a071412349858df6102c79d443d887a0d6437d843d81060fac1f78413087a2ce485e443d810613f41f5855d01ca10f44b785990066409c15e89849573022c72e498587f628e432e83ef0812102c2f08025049e1a544c2870d06521aba536c8fd220e38ea432c1e7224d10f6432808307d60fbc209891314da21c421e486581060fac1f784131e8621924c2c1e722b2088a432c3fb0bc2102451c448d8966130434a441389fa25bc6c88e27006508d645c88fd220e2334695888a810708d4041805d130a3b4c1a084130aae2e7c22a848d06c2432480988651229104e11a805d186e01747698083130a2ea42ae832b065203944b78e11046a2f1415e8f251e6a16640198ab902c605a46568b9306823e3c209843f0bb21cbc4d7904d0ed53e3e65686b106823e3c21f85d9081a146c0128dd9043244e4123904d922a18dc807886315f62c264648b09113d3e3e2ef8e8104aa0c2c7c74b938d621cb45c94f359da626141a08f35206f245c674870110de277c80789149e6b26147da82349da7261411a808300ba0af437d8ed320aa2e7c1428f349da72ea4708896f206e166400682851da600ca81bcba90aba03947da8f25050a0cdc0f5802520263f642068fdf922a35447144fb58ba6386e48b89a59fd221c485749858106017470d8fb512ea155c2ac8f51130a03ac10e846d001a16fc4d24fb59c360af4826805c9c37017415e8bc920ce0af402e8bc9206e396211ac2350106017415e8e1b1fbe3ed415e805d046a386c7ef8e59046a0af402e8e1b1fbe40da826cfdf01063ed27efcdf70aaa2f3a7dacfb51cb22d8e355855516c53ed67ef848d1f692f261428bc8a06f15546f783389f6b37bc7ef85551f693f7e2ae832b0c192f3e1428bce9f6b0cfc0f7904c9c3708d4041805d057a3d440f783551be20cda634c19b048d08d68488e1b046a31a47a1c5d71e7f245c48986bb10aa25ec5654c6980ba020c6348ba90aba03947a18285057a0fec2f08fb5066e07ac79f4fb59752157407283fb06aa3cfe012840d147131a602e8f43050a020c15e8c689c37176c11a805d1e86020c15e8e1b175215740728f3f0df6017404182bd1e8608d470d8ba90aba03942ed83591e7f0a141fd89151aa2403c1a0833703d6009420690189aa321744dd843d99b2245a11acf430106017415e911b01d6354411a85d70a1a3ed4019865d03e2066c12b8246846b35447a185e1087a08d44b38ee58cba1cc47ef423580ba0a1404182bd206e2e7c35181eb1dca)) (q (ReplayFast.packedGroup 6 0xcac48b517f8e6e1bf41eb814f145d45f62988e02a2f7188479d5179a2c200cc00681f51c4945de142833c99bf050466f51759ea60ce28b9c23d067145c61348af29cdf079c19b4a8b8b062a2c72286f5145e2e140878fa11acd367e315836b0df933fe7a0838907a529860038080934b0bf40bf81ce8fe32bc414386ae86572a0c3f885d7134a0cac48943ff850239ba195ca6109ee1fc42eb853d11d6245435d884f109a215c50789df0f8226ec5268819174a1c1451984cb1b3e0cac46d83ff194a1e0c1a486e90c22081402e8d4b153a2e9c45a869f007e439a195c9150fe2175c4758a610d7621344dd870506ea1c0431b884f13be215c40c8d9f09ee33fc27b85d704c20cac8b3853b06123d041e680bb1acd0cae31084671e22127c305832b0d1205aa8b7c41f18e133fe02e850d19fe304a8b6c27f070e45ae7a0911a94c3244c3f885d711d623e435d8a61109945a6011876aa2ab188c8aa516789ee14628b2c02302fe09e474251618b7e39348b080328397046c82b81cb05453dce00585bd1ee5458e13d817b1f71458632c90e4a2bf05e40f68222a2bb16f4237882ca26f09f489b4f3b88ce37da776c2871e763bb4019515981ca157a77cc2791df200928aac35b04ba07bc0bf82228fe31fc44895147806603ac67b903698f316fc1428c78a0cf0a1c79d4f53871233761c580328fe3178485b87f122a2227c66e86110c3e188c60989151e523fdc45a82e10d7a213c4ef8e8720ce236a66ec5e1216e1fc48a88cdd0b0644e48a3900299bb227c3f890b70bc2337445a815b05c2236c35e884d1376455274dcf291ea5337685b87f1122a01742f091510d76213c4268857141e277c4dd8819174a28cc3828375224e236c0948a6b0ac215e44648d671d36337480081ff0301419e07290669fef3ca427b8f7f00fa3fda8aac7010e0a18dc1ba91511e82446c5e486ab050e181c237800ca2a3188423384d9081a160424f47f195061fc28a3cf3d0c3e1bea89dc46709b2127a89ccd0d0df51fc62f0842d0cda23e448a80ab0d76213c4268857141e2e944ef89bb10322afc375870114661694106865309061fc23f6c76909a316b43f684d0a26f0124153505998264162893c35d04f2446e19c833701ca446a419c5bd1065446e0f78024a21b119c24f4e3d869e38f23f8c01d12ae1fc449c84d11b1616b2885c2111cf1440e6b385310f3543567bb82c8a19f191c46e50c980ea359a661c919198619ba863c3690df542fe4e68c54905720ac43950af8afe15f455250ab8a6224b2848c0950019422e03b82a8925b13dc4964bb18d7621344dd91008563107c1588bb0a107235446f8dcf11b93dfe27b807d1efd0c6e1a38269063534763b685f38b6e347218bc34906960c5c2f98ca4a0fb22dc4558b69112541d67a08f80a0cf3d0483385fd08de0cf47128efca0cf38442ae86ad09fa0cf40fb800ca0c333a4381505186aa085419b504d85ae285a7c0c27f1f0141061e783d3029e0c4281bcf291519409e32e8259048d3bce2cc8ef2a037107c4794e25850e38927e1c4fd08de0fe430384bf189d297652e87029eff3ca428f4f3f89fa15642ab80e508c6009279dc0ed12ea33dc19c855f1e520474792c48f0b2d3b5e27b8f290a3e372c28c49419282003274cc2ff1f392aee2728aba9c9b11b432b86069b4b0e246d24def869a1baa6cfc7050e0208c42b08f290dd616a40ff8e989a97146428f807b0a75333667b8f28989308747944bc588d200ca503c0231dad1056503833d047a07ea0e6c3011085020e27e803301d6157a02ec1cd1b2201748638082839b01740418499082a13f40e68eca963f04442af49c39a1a422a15ecccd00490a2644d8193118901760e682bd138601743978ca2830705fc152405d839a020c58f858509ee060c02e800907d60fbc204855f01de00bc6278fd88307020c58f85830ac20af40c1891720fe0a220c1cf29030607bc4a94b1f938607340418499219200242e9850d1e52161427b82bd0abe2c7c5e280ef005e00b4813866b20f92f1639c825f1e820f4c1e7830d17852c7e4e185d30a1a13dc0e6855f0106126470790c91e520af449889531c4e195c33f8213006604bc36949c38106160c24c8561057a270c2ed840900ba420c7948d4b1b3d270e5e280830b063ca42c284f7039a158415e89c300120fac204855f163e03bc0978c490bc20974398913b07a618dc1a08cad12261aec427885513be25ec3758a4711e5312632a8930963f0af40e68bc50106126458f89c307d63ca420485e11b1213dc2af86a71891367e79481ef2182154420d4bc58106160c2b082bd178a176c204805d0306420a6c7c19b21b1060e79481831a971aac2df90b919ed060e860855103053126075825d1e8205ac19b86890cfa079c85f4bc581063ca427b81cd057a270c1f583ef0812157c2f08f3f04be254c624821302d5270e0418f2909320af402e8f411be20ce419b80ed22a9152e45188cd03263f32144c86f19b107360e68d911b1e0af40e68bc5010612641448597003e045c08e89c3082d0a265e28d8f01063ca428881cd0b36166415e86b10a9e152c24c8d4b228e002400583ef08121abc2ef8289060a2dba144c28905f22dba6a5cd4b0065363e0e68d8f1b231cd453f4d8f978a07340418499057a312c6c784151c26) (ReplayFast.packedGroup 6 0x11b47b38f7f1f2e212431a86a91ef93e5e010849d22693dfe0858f6708da0cac32f80310c0e182c35485bf03f23df650389469ecf11b4195865f006200bc2ed85dd09ee251c2af85851e522d847ff80ef105a001c12d86a30e4a0e4c1d983af03520a8c7b3821f039e111c221851c9ecf13dc02e860b0a3a2f7422381ce9a17064c2d988411a153d6e3948a8a9e4b19741ca87229b9b28046e68d669e1b0e840068f0b89fe419a777c12f006539361e983cf05fe2f0c2ac855f022e3c92721c48f0abd2c7e5468d6702723ffa524c353212a3df2434c46d0c922c7c4a347c788da4612085c10b122519266098e4c8a4704e468141918f8e21a4375410b8656042c656890f0e621aec4278855109a25ec3d88a4d1dde236c1c6864911d6175c44f8a490b36064466688c88323064416d81930a45292653c87230c6e2c22324c6bb109a293442a897b1492107c31b86490b9a2ab472188c89ddf1aec42a897b109e1cc477788eb0bae227c78585990b36212c46480330cba2ab2425c84d0f6221544bd884f05b6064c136884a9e17227c42687b110aa25ec53c88c916120b6c0c9863719020dd43914eef9492107c31b86490b9a3bbc4648aad8d6a2ab2777c26d101213bc4be8ba69c872e9c0b9897c956329e439188d106ea2ac26e1c555093d148e2e685231082149c1378271208533361ce86b51eb530ee25688ea9833153c666493d927a1732341d00b123917f635a8f66895b06cc47c428987461c7a085c32b0caa12b414486830d0a187c609832b1cc2184460c8599187600cc1ca871f0d4a1ad435d884f13be042c1a086e91229042e1e783d32082042c0e2855d0bfa091a6c4c30907a930ee08b811d1de20f4a60cce611aae1c8c1ca90650222428a59ac39f18f20032344c6b51d8117868318d0285131a2419586550e62398414484f700ba30ec59a89470bc200cc77284450a31178619587310caa178460c82610d29340e27b85591ffe147a59ac32b0e6230ec32a8e610b0a3ca482c8c1909ae43ec7308eef0e450a2619586550512175c59a873104c21a5461d8c199832166426d4c3b8042008c7854c198caa1c7439186a31e1a39346814b358512175c19586550e6209841c68e670d2a1c8c35185991a06181a144c4ad065617843448a830caa1cc47308b351f2e1cc47858f730caa39848b086a30d4a1a9c35a8609190e3c1c0fc8dc3109a215c7728259001a1ec45268819098a36ec02c80851d4a2e4464285a51e86339414482b6966b19543988e611876135c8d286a321dd1a261958655071a399c34486a30d4e181c721846706ae446a344c32b0caa07bc304860b08da3fe43518b631b1112b61958655095a13dc34486831826188c310858500fa3d747fb8c190a36383428684110bc2183c2ae800b1e0e043c38f8b350a751a2619584ad0caa01743448f5d0e6239847bf8f2920d63c2a7bfc2fd1eba05fc1b289d5055201ec0a84f5d803e3dfa344c05d095a0cac32a85e122a242ac344801f0e6239844c9825f1876054426b8eef07a51a267fb8024895b0cac32a86890c221a0c3428c130c46188435d884f13be39841b384ad05fa27541e78113072a3d3477980329e9b1a9c15144ad9e9a195473091a3095a3d74724818102c639e4307846d00660e548134f5d9cc23d747cbc71f1de63bba7aec6a50d4e41240868dbb0e321562256c3670ac2045c1eb83d315860b441ba86e709593d361c69126966b1a9c03b902c8d130cac32a91a10e6239848b086890bae098434a8b350042136c80e8946966b19543988e61166a3c2c1b28f9702a22752785ce431e160092730c3970b361c8a344c32b00ba46842f0913b132639848868015166a007c7b9865503023d743048f070d1200343538f4c9ebb1cc43518ef31eb9443600f82ff00ee053c8d54e6180ba46842f0913b13260cac398865520b21a3426b8e61221a3d72419c4fd1065443601289930caa1a8c353860921da0844886808120913d763988f5d234b3bbc38f4e6185fe0f5c1e7814d1ddd2cd61c68e67224e1a8c352846716691a261958d890e3e315c3448e609f2f1954673817f1f2e3934304860721da084c237910d00193e5e18185bd1f2e44de036800ca21b13fc89b80330b361562835c05d0caa390c01286a308ce443483586890e3d468619591a30caa281c39891a5234e047408b89d523421824303854d0e4646a478351ab8e62275415483d1030246a61cb9160a34f281c7218f0b0b2d46961c687230a9e25128d1c7291e093c2e35184671e15468635585bf0302415a195c32b122d467e03c8e72a33b2fec6724e2583de38944a9800c8fd3160c27b86f90dea0d7c686849b09221e8e8448d6686570cac7c1891288b311643f487a2a337257437c519989ca329a8cbcecd09ba12d43034e2583de38928cac5871e7a1bda8c9c95f0dde096c1e74cb1847605940d44ca7994e32c28c8c5310a31463e34f85089ce713dc739518d843a08640e74ab192fa2ac28c5c6250df53be617e83690b0e257c0bf825b134a3614150827b0352090411d83cf0dde088a60cc0e518323be2852c2fd06d2160c4af858902fe42928c4c45f08c610aa8c3c6fb205a01dc3124bc786ea2f1a782cf051bc146164168e9aa3073c747944f83964624420cdc19b1f052ac616b8ab0a303044c08a82a28657))) (q (q (ReplayFast.packedGroup 6 0x34442e44a5b94b62afa836c37b14a941ae57f88429fef24547fb88daa0cf04942d44ff7806e291c7fb891720ce404c65688f90bda09b483288c8a0cf3fdc01b89171dc31ac43978ca30e3a0e5477050658e5e29e27fbca47006e37e42ec88db15562fb26fcc8eb122223e40558af697db244448780ab17d92aae555891111f202ac464863f09ca29ac594886b10e221d430d834b14a220646d1cae323392aae18086b31c1613fc27e800d155638bc0af8da29557028c48888f9015618fc380887110de21d452889df103233943ef888d17f5291e01b8a4714b2245c55589149ac301ec18385331ac12aae01b85d3148e3fdc27b8a590baa1ce447588db113e107c0ad8e0b15562324443837b1bf12aae27b877900f614cc7018aab1e51382e3598e0aa0c7057c0064a55883e295257ec41f14d62bf455e4e0b85de382a7fbc0370ba623ac46d80ab095a1ff452889df102a21c45d281289c17168413b914d0d5e36c42de8afe948f3fdc7da80368ea31d445234b6991f223ac656904116951d8e5b4906d0ec5338e86988d696d332b43b18ce320ee226447688e711aa230c2728e0b16d14166464826d11b5338e8139043219e191c272841f1142338c465504391da191c47a50419952245a813c8fb0c8e240a7fbc0370e5a1ac47798ef119453f4e27b858305993dd631b865b148e00cc778897b10aa1b0416882dd07aa05344474f139f36398276ec2d31175338e1368b4f99c62af258bc5571e26157a01bc037122517b62ba8edc83633fc448c81b11171093625d847283c3160c68140378216176c2ee8f75006e0cac12686a50e560db438e87211f36078475d84bb226911665c88808849b042c2ed85dd1eea00dc1958b4f0e560b340f0c72b19a606ac2b0895f20d20dac0f090a500263be20f0c1ff0c6e14f446d8b170d76215441d884f10522134656890f1fa617b42f786710cde11ec25181e108b209327e9cff122e222e25a7c10b0bba3dd401b832b169e1cac17e8dc10e392d3e01b832b169e1cac1664b4f9eea00dc19585610b063fdc37787230e3a1aec83483750d6a21345c888db1cc20e5401984a121861ec46568fd322e20f7456a8b4f11893fde01b832b0e5629fa7e9cad511613ec635a83a30e493dfe017800908d203bc2af4f75806e314c1954e4da206459a6aac8c511561cfc43e4c538e560f92614c17f2249307e176809a8f7f1efc42e4ad38cbe30a251cc04f15a6157c24785588e2f08444a9470ba1ca442400644e189c2109c60f44478b66314a0e5c46d1059071e35a83930e49071641f884c806f245401b810b0bba0cac22386a50d4e071435d884f1382277c0e3871711b602ac3758b37068223e445a8ad71c9a016c0e49128838f042c0e2832b006e1aec42789df088e1a9451c86a70d46177439181cb0ab204e47ff8d54838b0cac22386a302163dfc7d881c70d760cac08584470d463dfc7d8866100661c5c35386a5006e177442789df0e1615843258a8d0aae03a406f812f08ce180c006802504b643640e283d48e171bac1a08f7505fa1c2c1e74fb18656042c22386a31efe00dc77887229eff00bc2f085610b022a4432f8f7c9523404c5484f7d88da2122223c03702160cac390871d048a111c51c8ee18cbe3d9a223c32b006e1c8438e8245088e3d9a744c42112f9111e27b865f0976157c2ab8b13161500de48a810b088e00dc51cd0130d763f4c4274447922a042c2ed8037088e1aec42a897b109e18dc46d80ab13be10b4375834b06921b9c4888a390c321d843eb840307be0f642e44bdf85fa05ec1544447888e2452567c2fd2125111e0858037159e177422386a30d4a1a9c35d884f13be072c2ac855708ce35545ef8e75a2d2198a6aac9df11b602ac375885906820bf41514b799fe23b8446641cb8ac21bac1a08a710b2e072c7ba4a7188ce3ec2223c32b1de21c9201bc915021600dc5678447038f199c01681c690db404c7444447821600dc316805d202613dc2ed85dd0656111c1cb87250d4e1aec42789df201e1b9c1a08561151a359c28c812f0a621e6c17e83cd0e1707241504447821600dc0e3d0131d12178201bc9150656042c2ee85db159e3bc401b415384b60f3201bc4f7038e18dc330870b006621b43258a8d1aaa03a406f84670bea180c006802500ba054c0bc825b04460d041df836507fe111c0c486bb1722213c42a884d13be28644bd87b10b96244446d88c9116a430c87a85b5126a00dc72e4447a31a111c28c486d838e198401985610d76213c4ef8b790ac2213c4ef86eb06823ca412d84f722be29c423785ff001a21b47ba4a71909e277c37583410abe04bc1e682fd1ee9071e39286a30d4e071c538864b151a44c409780e901be119c006802521ba07b486c825b044207141e64a718ac23ca42c0882d08de29c45bc86eb0682096c016915f0c1200346e290211ee9071e39286a30bc21584794882d08de10ac0e38a7116f201720e3ca710b021374794825b0ac21bac1a090ef042a00cc59c82471b72071c73a4f67872e00ca567cf7d02163d9c8098cad0bba0cac35d884f109a277c7fb8f7f005e1ad4178872507fe12ec80e855f204a04445b08ace9fef1aec426884f13be32b480983931eff38a441fc8e312022344272883e9efb042c7b3862d00ba00bc86d8d029ecf00bc085832b0cbe) (ReplayFast.packedGroup 6 0x9540d44ac195d221f22e3c4f115810aee2e382ba80bf15d44e089df10122b5c49a85b50b6e017c39e4b058d62365a56dcadb166d2c0629a8eea952b240c45888c519c6220c5358b01183929067138dc50c19269e08b814292f31acc17786da81832454060872f19460dd4832897905a20c04185830d11f215d446d8b9110b2218c3d487b5119232040c9889310f20d1c54a497981821ac439780370db521ae7798ef0818321ac06089148f7f466449540c181821efc8018037122e37e44d3853500262f443528978934f207447c49799d963b4422947bf922a030448b88f90f7e20762ba8c41110e1eac38047bf8182236c48b8df9006e14d436f86a51da23b2c2298bed00262aaa060c0c112f220740608979134e1a94359855921521efa350c2d50d411efe06889151192245c45a88db06f61efc59b49a7806e269a4bcc739006e26a418086a50dc215642ab8b0512f2264c233849109162902582c53701023d344c9846709221364520c45f0d1e1a6411c866a81030124086808092f33d3405d8fff02720f42060c73901810c3e18786de90fb099434f897905450306060886b860220761859002818300dc06082610b2f1b4443585968da3127436840c1a00600dc36d86a70d4a03040c18597093a123c24a855f0d1e1a6411c866b005e3ffc07780070399030601b80c104c20c2c40e886b823a045c1eb481d9826165c368c4950d3103068018037136a281c4d483010d461a943708ecb018214d400a81831826165c3248f7309b236820c1c36702363d32060c03713521a9c35286a30602281c2b080190a6e3e740108621091e29c43248f0f1c4e18342af8b170c6e001c7778e79228603141a0805b01822b5c87e87f28183240446b890310d6231201bc0370306030427b8b8b0b061b4428d8a8d0a32043402e862522a5003e44b88d510fe107c267800f1a21030601b8f8b0baa21f42ec881d03061c9c6518b770c6e1ac459f8d9106160f941cb8b910dba32b475d8537097629047cb895f0de63f6412d821f16160f5c2af80c109c6073c0c48b049fb32c4c77c4f8b9f16177c43e8183006e1c9c6518b770d623644543836d07ca0e5c75d84bb096a29044af86f304363f6436b830d002a112c54284fd1efd3f6636e83d70a6a05427c5ca8303053de636e80c50a6d3be600484ff049a157a520c72719461bd45d58a409d83161c4af8d0d043e1bda70ac3d7206604cc5114df391b623ac48b88f911920dec6f9487d806e21f42ec8e150cda060c7818fd89c2b00dc43e85d5122121f6801881d830600dc43e8f03017b0c1440e8d910e6a28d48528ef91b82257c53380bd1e3937ce2728a5494832dcc89a487d806e060c43e875b903a364439a830106da0da451a8dc112be299410f8f1d0eb60a8243ec0371e06060a40ec7331b7a257c7a2475b809602020c8c347032229022f0c8b9115e3fd440e88b6874b0b4c16f887c8307291c0c180370bc217641d290030d6214bc3978ee1150e3a04651871d0c5a3aec00a805d1ef1178648a83a50eb6291c2ef81830bc12c1e02e85188bc3236c01b8ee1195a1ac43978e810616328c38e8017072e18dc2f08db90ac23ca442c825b10c60f5c57d8aa723191d6e523891111d6245c62086c58e0238543ad8870874b060c36283a5148e3b0401b85d91722244447c889f119213945838df29d83291c362818317220e9401b891111f223ac20f84e51d9237ce770890e8d8b424c1d2ca47006e0e942ec86c499eb09040d44ced924618fc4954c41922218fc48b46cd893a18d2362cdf912290e9680181839fee13dc01b8a47074a176418281830d621b143668519163e1b4439046cd9fee0e940c18037060a1604794817f16de264c28982a88d8b13dc3624183806e0e942ec8ff7148e3f6401b83050bb213dc52381830d8b14346e4805d0aae102c31a85171e39060e01b85d9060a13dc7ae86c50306003413d85a11fb61b2c28c85811325060e864827d00ea060c79446c590663dfc21443a59fee00dc52385df0a5e429c7fb8037148e177c29784f70d9a18b402e8f5d215614642c08f290602264c1d286a70d8a0a8410b83cf07ae04cc0a843a59fee00dc27b8a470bbe14bc366862d00ba147403a85190b0242ac00a8f5d202632b41d28993188200347bf84dd089610641f8855f17862c2c36982490a9633a467685c899d333a431c891e8d9b291c2ef84f7006e33d402e840d081218d4110821f162a003413d85a10d9a37ca67aca47006e177c29784f72156146428e80150b023ca403a8cf50d461a9c3668ec1054237cc10991971f861834225846d08553b0610f817d1f86003267ac4f70a3a01d428c8f290b4200342de8c471fba11bc7e182970532157c10d884597860f321d2c277006e0bbc3598ff709ee291c42286af1d8218b4578805d1eba3e2c2e0816902c6267c67a903f074a01ec04d4f8b84ee1acc3578f7f07ee3e2c58b89ea9d8309dc35984f70b42382c62385d91b923b04368851d1f1301d40064ec18d66328c38e8ec10cbe3e22422c27705de1acc27b90a30c5a0174867852f1e9e42ac28c851d108a16048008db10136434e13b86b3005a0e440d18cf4a19f3f64851c27705de1acc27b85a11c16311c2ec8dc9001a432403a8f2902fe40fa41cc8fb1072239a849d065006d41de8c083d09a23)) (q (ReplayFast.packedGroup 6 0x1a8420988b51072236c02f80c1195a245c47c8aab16a2282440e48398d42104c45a805f0b62030439c88db10721acc13b8dfd136a26bc65685d30a6e3c6c5cb86490b4520e63508413116a017c34d883894b7064c16c808b188520e6464891706f61c1452a887111d629447db875b95c6221a02fc5b31bf61a7434d80c10d6216642cd872f19c6017c778891d1d7a00ca02fd0a7018216642cd900d1b4e1ac43978df3119224440558af711d614d402f8886882722d446d80bd0eb6104c41c8a5b125633b4380887114a22bec7528085154e267a52dc8f9017a030448b8df9153228245558cd92026296a54cc8f9103a245a41cc75b122e23e446484e50ec709b464c441391b61ce43ad80c11532168c20989b5135e37f42e985371e3620e45b44413817a23e4272841311f213943ad87630ba62324136876f15e62e0c3b389c910ba107c78088f48ec723e454c80c10eb6312c1d385a3098212cc25e8739060226a47c786e1184e1a3c35186a704be316c7db8f1b0c921d8a62dcde918b6126c1a0907700492a6647c87390eb602f418080c1028204fc09a89eb07a20f541a084e51532104e468841315de3edc4474a9984c2139462d8fb7003215d406286eb00b62a6268fc7f70a11316e27285750dd6218c42e88670fee29444dd881915ae339482d85a9014a316a41cce0b0d5219223adc0bd0602030435885990b361cbc7f488391be600cc46f85e5072a394438f81451a3d02f678180bd0eb520e66d390a71fee20e26d3c72f0d620e4c66b8da700653fde48a84e50aea244457b88c911d62bbc7b8c535110d20e639790a70d620c04019890111fa0e5438f8661047220e41ea83cf0a6a3dc27f4d01f01813b8e1328ee31721017e571805f0ff92f861828be09fbb25f44aa4fd58ffa2b064e089df15822022674c6b107463ffa350c6a112252d4634d891116a223aa56dcfe910e11a867ea86a11bf6236c674828b02b623e456d8a09122a02ac61d83470eb13e3e39c830b04c2309c2d1814117ed2b6e48a80ab15b6221a674c5990b3633a26fdcf03195937ce5ca88dc99d31ac43978033072a1c7c3308cac99c72edc5cace1500652a5634b8b950d211a867ea86a111b51efe3598dfa8d4323e42728a9518961a8414582691be61efc6748f030ece202443887fd0366056c66c8a0911e91efe13484e505161efc39a88090ffa33940428ce3074e1acc7fb90029be723e454a8c4b0d42050409f813519c60c346748f031b221cd41b683d507a2086c27a8bd104c644c48a08a09172e37ca674c28b02b628247ee4ce384d213943df8f030e6a20243fe8ce317da33a4653905a99c71acc17a8ff719351efe6718ced0f7d2a5654a88da9ca32374471912f0c26394254ac5990b3623e454a84e500660c345b785350d621cbc1ca871f0c6e3e3a70ac3951d792a56397859b0b320a2c54a836d18d600cc6c88f030e5e1ac41ca871f04720f541e9830b139e0dac27a8187092238545d7c55d1626371a54ac2690e5e1ac42728ce31de2223c38f8eaf10122bbc3fe88d119ca0bd45d746a191b60a2c54a86a09fbb09a46718fdc9f6f0c3429a8d6e952b0c3439c901f02b609842ea8c270b4605047db46a185162a0c80f8a950d4209a439c8ce31eca107c47990738ba626d282fca9f11211a861348ce31256223c84386a111a1416e4488ae311a52a5639c8a95205337f40ad501f8b32166c806c03320031ac41ca8fff8e5a2f6632e871e941314d400985d918f6168c09f813517b119963328a091a553fde17c8dfb0a6e1b726fdc5d91bf53f7680f88f29fb7125c26e4ce389ca338a7ecc4ef08422e0a7eac0c1122528c626c8a309f7f019c2bb85089f6f05341ea475f8c9e1d7a6f5c7df1bd53e5e0098f96938709dc4e14f9381d23e4a7cec6b322993d5e0a08f568de71bcc61b4f1b86ce3c6a2a3c4e70a8d33a63368ce89ddb03b47764f978a6242827c9cad32211294e2118a529c9b160c7264f8b89ea464a72bc3891cad105613c84149ec70f248064f57805a3e4a379c6f31ec53c8e0118f229e37007c78d4cab85ea32aa606c27918192b761458adc90d316644344ed387123b4a4a0d01d12813d3e28b91529e63050482d4f2589fa417a788c2851f7d3bfe2b185a49dd716148cf4b358cc22cd24d2c25b13493b4613490e692cb05044b24ecb84f63f6a760c4fb1e61396e35a8e5a9d4f13ec7534ebb89ee3c426dfc3b91b7d319e2df8c669b3f1cdc6cf4eb38e623c9273cc58322cd38563548f569bc70ba48144d978d663d3a696c0311dfd103e28b840e9a2304bc6f144f5844213d20cac957154a24e40ca873c99c709a42ba8d2d166d32be1848eb2984b2a94862873c832b190c0ca85ca8b871c042e18ad48d1700e488840c181823c0c06087350d152fb67f88caf11152f46248863096ef02c46d8468b806e26d434580c1006e0b3435286d90db61bd437c822109fa2f445d58631130e126c24b9135005e10ac186830b1bd11a2e0608587006e1a2c7608d0d0eb60c147ea86a70db51a2e3458bd1018200dc7db895f1b22086c10f8587139e0c2c8c98e1503a12a1e34c8c2509b51a2e0608f03018200dc35887270db22f4436d8ca316ee3aec7cd8d9106160c3454383a9096a12ec7cb80150a6e1be42268fd9161641cc3454bd195060302574c1d903aa) (q (ReplayFast.packedGroup 6 0x1584068800f114e23cc4688825111d003e5c885e1001e228c44588ef104a2332007c191001d11a614380551fd21cbc35880331c2a2bc2143cfe90e5e1ac427b82870b322dc42344287850e01543218ff71fd23a0439786b1203e00cc1ca8dfb0e3e005411c8e2b206214bc56285e31699190e3978abf19a50a1e4308054828f107c4a48c710c8619043fe8a5113be20543ef814680ab3fa439786b109ee1abc02a8007050a0a1c019859908d31c7425d8eda850f1ac43978fe900aa0a1c27b86af050a2e2c13d8281000e3fdc74083950e3e08e47ff8dbb00fd0a1e70a80330b323afa02ac6b109ee1abc7f4872f08d201545ca82870b32348438e85811df10a1e27b86b10e5e3fa423486af00aa2e541438b8b009628747fb8e8100660e5438f82391fff2d3436c852f20612d3627b8b4d0c5a01725a6c51f0a3a36e45a64b959c2a00cc4f4c59913d111a67f486b109ee2e542cc800d08d22dc476d4b958d623fa4740872f203e2e547ff501f9fd21cbc358906507260bd438f8c45223937ee185872f0d620e546fd82550e420f5408a8c6a9fff13dc7fb8e81001a40c474084090a5e429c7c34ff79fd21cbc3588ef320192af6358839305ea326a412c41f03260b64045882515793fa6397859b072e328a7b6cf6d10853f7e27e846f1db53dfe2af855702223dfa7e2c683149d3eb624a84dc9f4b1ce44da4f8f930e384279dc02d001a0a1c54f4b2b96561c02789c20f03f52a7e54f833e9e1b22d4781c8c9183a221a780d05f1205390e0f786230c112cee07689751c862cea778c73517193b7e45a826711913b5664788f89da70be44104ec784660cda762c463093d28963598a24946f0a1c51b4ebd91d62324879889e9d6f1a945e085589b4f25d40f881e71b4d38961288cfe9bf70c2c8714df982260f5a6c8c9bb17452a6654c80eb1e162f3c0064a99805a00bc54c4bd1871a1c825d7c6f906d62f445d7459784b20e3c2cb4d518042007c31a4caba2ae1b9a64cc8a711a2064c7e24bbb86161ce45dd4c338352075a379c7350de62e3212bc25717db067c0eb4bd9a2e60cf25a2c589145d2cbe05586ea95430a145504b03803a1f642014ac588a2113c24984dc944b0be45dc49898abe3b7c2ac48c3889e0fbc75b482184fe0e6476347b98b5a28945574187843a061a20bc49b082d165e1ea83cf022a054211acb030e05018e03186ea817b1ae402f80bd046a09e461a83530b2e0e346f9910b066d192669283d08b2f23e411a83010d72017c13c83530546016c05e8a830b2e24542ba8ad70fe626ec82090f88bdb30cc885459786a630d44c485970302188c7124235817a1ae402f8bd9017a2a0c11a88f9122a17b445a4235846a1ae402f838705ea27b40c4864911f62b1448146678e7241ca324c6b900be09fc359838705ea0b2404289ed031202f411a8cad0e7226d427285d31a2a107c4768df911e917b62ba87391192245c2f6826704c217540c788210f4908d647c80bd046a2a0c35c805f122a165c2f6c57509ca22d44648917113e099c1698a53031e34ac3808ba3110e194c3b68fb7187610f440287b90be5165e541873904c217541858f8f0db6165c32586a30d4a19247a885590c460d540759178846b1ae402f827f070e45ac3108f3b0d660bd41648739136a26bc35085d3001a025429b40bd8d72017c11a8c3506a60c0405e872f071a2c1476983cf03923da205ec23511f20c0435c805f04f20d4c151805b017a15d456b87f3137611de48b838598821c0205ec235017a245211ac6b900be0e1423b86b10e5e0e343908f130e3e166475786671bf608e455f88f90bda0c3411a830b165d17b6809872f0d620e3438f8637195a2dbc1e783d506ae05445a589150a6a22bc46182670bd92afe1c6872f06b22e342c3886b97de1bca23bc38508ee404c7ef47c39aa21b9a23bc8f90d72017c39a8b8d1b22257c10d8fa5070a245c39a8b8d0ac221ac18586f306ea0c3418584e520c211dc43887f714a22bec3e18cab19322fb2435c735171a15841ac83cf07ae0dd40a28477968a41821c2c6b900be3c0c1c286b110d50e1678188f9122a1ae402f8385122e232448885750c7e1c0445a8267031d0e1618982ab0d660e1c13f82f513e245ac0428477122e15d467287fd14a2277c40a8871174a2afc37585a90e021c147968d8b04620e12752c46d2055394636c8e37861a14da6fdc2f51d2537e67238aae9be71ac43968ad8965f232444f8915121e40bc2ba8b2e9bd325d46d3cf3f0019262613c85bf03ee26247d68657006603ac19e917b06b9293e2728a4e9af301b40498058931319640fa8fac8d9b18d4366898899c7166c7864c99a22a40bc43c4c5b84d6001254fccf703f527b6359827f058d021e54f89ed010e15cc0024bd98d622e4c3968ef31ff200cc2cd8ca296d3465437a4b5180662aae1d08aaa90d721ac59acff915562bce0198a0994120a1c0768d78955703ac5e78aa7805a166c54c8f0c861f14d42ec830e953311bc0414a098cc207d459a85bd140f11bc307486b8b323634236865f131e4074812855f140e1b34198860a90731acc13f82c91d8a0b3a40ec7050e020dd431b8c788d4316f471b464988da45643244413811e3b5202fc05f1225030639880c11de6259c7788bd881831cc4435872080bf1a842098dfb122a) (ReplayFast.packedGroup 6 0x3a6c081838d06aa2f244a441038b06189c2a940a78086031c5048661072a1c9435181030ac23ca487686110d76213c4ef802d014e4052081c043018e19841ca87250d462824016803109ee192c2ab85591a06119c6e8870a814f13dc2c181e10c963722021c599001e010c4b380a71242042c43240a7801e010c47884cf018e259c50488e1083e08940d7892709ee140c1da8431014e0fec45d8d4b0ac23ca42a681031a5d0ed63ee87db0fc2277c5268997102e24d42958641107a16b2053c269036e133c1f1857b0af2107c2188433076a218c42e886714a2265c40c852b0c82029a1dac7df0ec21f5c20241b78b6a3f62021c00f0b3616644b28042835f1cac21740438b361664019804311d5040e30890f68087003c11280c71412079c49b866102061aec42789df09ee010c6a585611e52153437381e90c22182a021c3fb0d7621543f08ba70086021451681b68207166c2cc8033020623aa0cad117063d040e063852303ce089449b86bb109e277c1ca8661020606bc0ca856110b106be1fd885b0d7621543f0884d149a25ec20f8ba7153a010c042869b036e173435a8189210a0b3a0cac0c70b3210a4419800f0a461aec42a87e103ce089449b810310ae20644268a4d12f620ec42789df0cc2166c20f8a9d0d3617340ca861121ca0ed20cace870dd2132c44688b90692133c33a8433035e1d0a081c6bb10ae20644268a4d10aa25ec42789df11be22b4265841f174e265c54e81730206133c320869b09e216b43ea8125032924de35d885710322134526885512f61f84479892317fe107c5d38103099e190421980a78b5a04940538b488a47166c2cc8af2894f083c34943b5801a094627b8b5d1acd010e35d884d149a21544bd87e1083e2e9c0b98a9d0862265c021808f0d36129c49e41b7836e2332063c0c7001e244a066c0c10d4e1cc4759838d0e46196c8a340c78a46031c2c089930b060ed406680371e52158427b82511d661cc412f8a870c22087c81089370c6e196c0198397079e0b4435f884f10aa277c4bd86e7227924de3988697152a39842578eda906f09740bf81d88a47031c2c183b5019a00dc2c08f290ac2148c398825f14f22e4441b8937150d20de3988a791d6623cc48e88d1117a107c2d982d70d863dd44278855109a2a54404897b0f6212842778ab10b99148e0638583076a158484b43b5801e03340638f290b020ed42c1856104a10ed61c6810b0e62097c39187210cb61a9c26d90510d31094680986bb109e21544ef897b0dce3f9a063c00f106e042c12884f7019a15642ab8a3f0e6229e47d485231e9e2e240638a7d0a360ec413083b50a760064062452389ee03342ac800f1a960fbe29187311eb613dc2ac87230cb63bbc6818d670a32037c3cd80bf07dd28fe41b84f7019a15640758731071a1c8c32d914e906f13dc06685570a1a033427b85570ab209444d88a3f001e352c84190130d7620dc42788551bae277c4bd8e871fcd28fe1c6897501ca03ac5e2800d050a00cc22f8fc884a3033427b855700622e240168d03019a3acc27b855700622e240078d4b13621aec42a897b1fce213c4ef855916760e540168d670a321e6c05f80bb04a23cfc00681f10682403a4d8c72b1fa50336066859b0b3226660078965821600cc432c65d0e62096454a45c18c6e38820f8c285006607c47fc833687df0f4489183d4819b03340078dcd03cf1cac66940cd801e03342b0858319c50336007896503ce1c3435a80cd1a123732066c4f71a96359c28c853b017602fc48980cd0d7621544bd8ff504ce0b5c4cc877e83cf003c4b281e70d56259c43283fb07de17040f88337068226c451f89130d763f2c42749b183ce219470689b090cb079c4b386ab001e259462c84f71a96359c28c805b0a763e1405f80790592330c809862d1a0e033435d884f10aa28644bd8ff504ce0b5c149877f02e20d044328dc30671330e3958b8c83cf003c4b28d350c6e1c3c0f38d092026341c35d88551076330c4888dcf11d5342668486f883cf25940f34d35801e34d46e6d0131a0e1aec42a897b1fae244269ac1e71f4203945d48e11001e13dc3578efd130a0ccc4b3840b0c2218c410d8247031233ec683c8f1123620d44904cfb8d7621544bd891112aa243a0f3c967001e13dc2cc842903ce1abc3f88efc83cf13dc1fc855508c6106c0f38dcd004933be07489888377096c1e681bb044520de8098cef0d7623c4490892711c222ec2678347106d33be42a883b19de2442671d01319c623c44908d2f124d338e35d884f13be1b9c491885111e52e5624886fa96e301d4578425186aa09441e64b5d9c3e14625a6c14d16b92bc613c885306b6084419e4abf8a260162553ccfb158927a627b85190a3a211c03785bd00191f1e27b85990cbe11b43e3855f0b7a42e24a4c9e9141213dc4a480330b7a166432f87c693d300bc55349499412338c006803301da27a2477c06f0a39218629984f71c0601ec18391830a660c1c496805d0dbd190e2978a0a8bc713dc2a788470a261aac2de908c8bc31434305850d1c1a183a234c5331a690a1e6838e788323376419d405589ee160c3f486f91a0e376428f400f8c863fdc740872f0d6213dc02a85b1050e001c234859916e229e4651871d006e0dd431b865f0976277458286d9204a157c5c8830b0a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed40dd8c5d049e11241ca8b38849f19842f185bf108d058e02780430a62259c33088470b7e27a2025c163009e010c27b804b22fa3d748648d67211211bc2338ecd08fe00942cd8599009e010c00783b50066070600681e90b7e09ec6c741bb833e396a0c8c3790459061e010801f109218d423790d68097259c02587190e1a1a8c027866102c613dc6b3908908fe3b34233846f0086146429880ed0b36166400783b5030e01cc12a8c6b004a0f4c11090ec8097013c330816309ee359c844847f1d9a119c23780430a3214c400780ed0b3616641da818700e6012c0238c6b004a1abc0f485b10bf206ec48986bb10aa21344bd87b1149a06420ddc3a31f1906461278b91072a091c0c481bb0b9a0d040c881c11dee21ea0c8c77f10f63a0c455418789ee14642988d670f360f8c006801f0d9a43920b1c523009d03b60d7804f801e244c0218163009e03b41fb840d030e0a5c656901309ee155c22a86bb109e20a486641879e9e13dc2c185590aae2cb40c84163830e15840b19080830f003c0b1901301da010c1fb90ab009e13dc2ab85592192340c6b384551d9a00bc12686a70d76213c4ef8829080a403c1a081871db20ed20c3c2fd1cea0a840bd8186880b2474223892287ef003c48980ed08090d6e25b83f113110b760818042849b3e6c09c8724837f0c24618418788c60032081c4f72322040a076c187009e010c0df8409081a0934794851715e2214c076908e849b010c206835d04f213dc82a82dd173d06fe0c381bf1e5216041ad824d01da2dc21adc27906b60b760f58f38849b061c13c81bf1e520d6c0f882510b02003c0278043215600cc4a0800d0d460fd45c084b50ed60ed20f8c39f1cdd06fe0b1862d001e013c0c38043215609e427b85570ab2432476680eb03e2008c1ad8285178a0034126847303d605f45c084b71bea088c35183b5037e4362142cda71af907c627b855901d6155c6b3866308be37a41a981f0830f003c0c3891284a30e840758cf6830f061c2c18915030e160c436418789ee013c2ac80e50aae25d402183e320aa2e7c5c4903903d60a140188b810d46061c86c818919f5061e1428ff3030e3ce2027c00f009e244a0c8d139175618c45b0825082c7010c39582dc809f166c2cc80330086013c38782dd0e2a166c2cc84f703220fdc204840d1752058c14b855c82c72c4c006827b0d5e058c0fe842f86ba07c21fbc04f00861c3c16e86bb109e0fdc2b0907e87ef06440078043009e1c3c2cd8f5d2156054411c871b09ee359c52490891d9a11fc1da82fd07a90646027823f00861c3c38d819105ba40442a7858108350646027823f00861c3c16e871b032228dc8084191809e010c38782dd0b3616640c88409081a00348088f4103e1064602780430e1e0b74808804f047e010c38d84f70a32359c298879b03210b762c187e90dea1be416e82210c610a6635a83a31ede4272027c04f0b060a5e2b0908083cf414c427404f8b3616640198043085e079c13e90c900ea32b42068fa1009e28b435d885512f6243c4888acf0c722c22128d1391a1a3c820f3c4f7008610bc8be8c45145a0944021842f0b36079c2048f4f1f4200346e3827b054e32b4151817b05a21afc46d88c91096227a0f3c1e70c5a003c27b8043085e45f4128859b1ace3d7484481511d9a0e5423f83b505fa095414b870d07a90a5e1ca84f7052e09540068c6904f605b4357429789ee0fdc23186af004a0a6414d8297049e41bc1e641e784a2079a23fc3f118ad10ce242847f0b4910c64719171117910be128840583ce40421dac5dd1bcd09462cd859900660ed413c825120260e7c65686bb109e0d4c19b81db121e20a42f7863912210ed6128839f076a1c3435a84051e8210c40768968880b010c0108023081a3b5c6b380ed1d82016c4b486bb0682213c4ef8a19080a10ba1dac4f7076a1fc4218c0430b32166c7a081f1001a1024656825120260e7c27b83e301ca1aec2ae841b109e11540ed88290be2243a1dac3b5008510be45b88b917fa22f2202c1c10522099c80788d0876b1034011802109ee0ed21dfc3bf078a38121f1c4f70a32372c6b3425184a2010c27b8b691cee1bec3868f3d06c20d8c20683b58fe23b5a128c62d1756398c1cf859b0b32010c12882dd08e63cf470881f100190b7627b840d092239342ae42518012102476b8e4d1305010e00780431225031e7218e9a814f339c27b803108da3dfc006860b18c201d46e290168087031c0538655001e042c02184f704a200bc16e87250d460d142c28f290b02304c26d84a70c110d1632585570ab2119c06f8c1321b90b761cb8251818e029c27b82511332029a128c8690d461cc477940a7814e003c12888ea845b022c16e822d1cd1094627b825085af03a42af425192221aec42b881910aa1f84267841f08620fec6a5856115bd078632f846d131e1f1a081c4f70689029e05385c111d5029e08183b5001e078402180a7018e071c01983970e4a1a8c12886bb109e277c27b88db116a3a1c59b86110ac2181c325855908ce4372128c6bb006621543f08b91085222f4479892316a623441fd82d7106609442b0885084a313dc2ab85590efe359c28c825108ce3bbc06f83410cc601fc05f90dd04360f321dac043018e13dc4a3846d1efe160427041e1808626c2081c043018e) (ReplayFast.packedGroup 6 0x3d742cd80432156054402580c91e52094c398839506ca0f4a064c04f1eba166c02190ab02a2012c6b3873104b20e541ea829d07a5030e11d8336809f166c2cc80330086013c204800f00963d6c32e800d01861584794825303ca032439883951a8a042c34886111226079c64340c98746068412340c3809619740278ba9008610347ad800f0e6209641ca810b0d2e1c7c348843b0d4e18cc8288b98814f1ad41d181a105020b3a027c9670096197400784f7009e1614794825302161cc41ca869109ea0f3c1e98c6b018602e428e407f85ee004c12b404f8096010c1f18d670e6209641ca8dba8097013c02184f70096103403f80c901da09f40d781bb006e03bc0b180a7005e03a42ac8d790a222a9c2e08014814f00cc617865f014e3ca20b1c0430096103403f80ed009e03240d780ef0cc2070c35183f681df03bc31a40ed8086012c064807f081a102402784f701da058c00682970621058e025807f019203b40278163006503b60278043081210344d8816309ee00b45048661001a439413d86350442087c0fe82a70a2e1562064c07f0086012c206804f09ee16642cd80c9000e09f403a80330cc20a640768ec118ba01642aa80e3004a31fc077c221043e2c52076cf290a9a07b463f40c992ce013c021804b0812103403f80c90b36166427b8661001a43942df85a1038218d410d8221030e1c3438c917d02a20f4a064c4f71e0a003438685a080ff03b403f804f09ee064406481c70aa6197c2ff82d7006503260c8800f01da03bc027807f0376244c27b80c90cbe069401940c9832203bc02580ed00fe013c06481d3185e15842918f2883a7003c076804f00fe06ec48984f7034b03a42ac856121d5032602781bb0086103427b85311dd63b040378025034a1a8c392871d072e0ecc1dc8033019211b458b41a58086103402781cb109200cc2a88093096e3a9a0c8c00f01de03b402781bb122619840e38b91034a1aec427884d13be1ec4526819111b5070e7c990ed206d0696021804b009e198420680ef01da0fdc35181c70062137403f81bb006e001c2988eeb1c02009400981e921da069410d8395048d06ee50482dc81df26c4076c04f0b3201fc2cd8033141200d400780ed12261aec42789df1432236c07782830376244445a8915113e223413482e11d0e0d1c30c81b719f103be02785990b3600cc50480ed001e03bc48986bb109e277c46d884d149a1ec45c88191922222d4443891511923c0c0c8893481df003c021804b009e166403f859b00661984504840d1dd63b04012854f0a9a211c0f490f70d56086c7538913010a02545c88395048e062486186bd109a1ec415b88c880ff013c077807f02c713dc0f084a680ff003c021804b01de1034204804f09ee070c0f98aab001a132c188801f1226074c03f816283a713dc0278043009610240f9800d0996070c55580ef001e093a0b1c40d062200dc09084f70d76213c42689df0f6229341168189122a381c0b1856103a6110428d41639722236c464819310f2058c45141d382f2074a116cb91045a12d20e9c25b03a50c468879036849f00dc2988aa70026244c643884f13be093c02d8e730ac2381a127cc87109e28645c8847e83e7093c0e1800f0086012c077840d0812013c27b800d0b7e00cc26581f30cc20fdc0c3860912b61a9c01281510436087c0b790e114460c441e6424f8086012c2068eeb004a14c400781c301de102402784f7166a00dc553800d002616fc01984cb122643b46428611116a236c6a18914838703bc4d841c18b3616642df80330cc2211a077c00f009e012c021840901da03bc2cd859909ee259c330800d21ca132c3088913116a236c48a90c31a8503be2cc8b348097013c021800f009603bc79485810b06093c85581c1001209f403a81c303da17041da865f014d0ed626e842b0769170603a840584fa2b3a0f6c4f51e41070e27b8a0903c23bb20e0c043049e42ac027804b01de160c2c08f29001e13dc2028037094e13740e080330242170431b81ed0892144c0e141ed883238ac5a389130d76213c42a884d13be25ec3d88a4d0b91070e419844d076a00340bf85bf04f607b415281c302dd172648a85c90d3a08b646d822d12211706794858522ba003421585bf04f605f40f6844912b62aa20e0c02d1fbe10ac0e083b4880b160c0278a090809154e35a8a1c8a47013c16e800f0066072c351872506ea244c5c886bb109e21344ef87b10a462164456887f183a2302291c88f117a2344171897089c314c4477424f81de093c00785830ac243c2265c6b5170d12de35383970e4912d644788bd11a20b8c55c424f809e012c077824f0b060b72253c02f08da3b6a23fc8b511b624541a390f4880b013c16ec1e116a1093e02785811e52010c27b8031005a282433084dd006e071c12782dd00120fdc35186a7105a027c2158551157e11221fbc3950e490b760278031005a282412781e90cc2010c0078fdf001a4394215821b076a0e54634424f806e010c27b85310a3a11240378fdf085503be025804f09ee192c2ab855908ce093c7ae90c9004a03bc00682978b7e09ec0be81ed1d0a3fca077c02d141203ba127c04b05b908b644388c902c708b449a404b8096058c00785990096160426e854d1e52166c02780431b72259c33081e921ee211c27a86ab1c56)) (q (ReplayFast.packedGroup 6 0xe7c06682250d76012c060891c80971aec42789df13821394189804b1246451442086eb15ae1b9c6a4828d0c2a3cb2025c6bb10aa25ec58e84e50d762134526884f10aa25ec025852681d3244435d884f13be385c48a40cd808600d4504800f0a7a2404759808791f623f435d86130c72213c42a89df105220ec4bd8b3d209e111c338866f1d4215e42bd820709461d72021c00f010e017c01a80430d7603a446f8c53019903a60718087006a010c629800f00be00d4656810301d20e543958b3f0e421c8c4658dc10c6e354c17e88a081d332b4272800f00be1aec4268a4d109e215c40c885512f6089401a8b1d0a4e2cfc0744103995a003c02f803509ca1aec4278b3f08b1021e01a839f0e560d6439086a7010d010e32e810b0085033648c85b3005a00c4007884f109a2de40d886b51f620e8c13b8eaf019a0b3c27f8a38819b09dc1638c1f059d010e39480431aae08dc3488b45059903267668f94810f0a140f8895e808719743948722806b259c02180e31412003c02f82250192010c0078c531412017c07180cd09ca198455682251246238c35d884f109a24dc50c8a4d085a323c6728419010a029c5168d41006a22f44538269199e202435d884f138213947df884d149a323c2108ce510ae20642db8087184a15cc5fd40cd81c6010c504800f00be314c05cc2250172032635d80c18aea213c4268857141e27045268819174a2b5c6478ce50b4a16a425280cc8173238c468826d0d761394427884d101229342db8c8f08263392052c57509ca213c4268857141e277c5268819174a1f7c6d1403589ca1aec4268a4d006a33f40068a7307f620ca021c00f017a0e542cc800f014a017c021804f0cba1cc412c810b01822fe434886a71e8241442c99174809f246c49388ff1242385c4ef804e814b003c1ca8225014a2a0c32e873104b2042c5568bf90d221a5c30884c5019203b416880b90d7d03b61e783d51e82264c110811506e502e64268857149a20646728c8f0172139446884230b4a16b4571808f0aee2d22064c9010d7602e6427885713be206437485ad0682331a052c00f072a089407180c9014a441c49184e50d76213c4268857141e27045268819174a2b5c4d08ce5019a16a2052c0b30d061aec427884d10ae2704526881915ae339464785a9014a108c09280fe81671aec4278855109a25ec5268ce5191e012c2d9808513be139440480b3145a385c21840b3949a20fc0598b3d04da3d0a025c08513be139470b89550172062402540b981722342064c00f01c632b435d884f109a293467280850086032407680ef96f2237a076c0e30d7621345268ce510ae206464784e5109e21544bd890f010a03240218cad001e0894074c0e901d90326021872b072a166c2cc86b501923c947578239058a29fc1b68f63175e13d41e940ed949a02cc8b88809204609d41398e631a1e158483340e9810a1cac1ca8d4110122e4473182fd06d23e2c37b40b3884202ca021c72b072a0d6402186f881c7003c47c40cd824a02945a440c98d6a0a2205cc9a11d122552059c8c113423f72027c63909ca16cc411842108461ff440f8ce512aa02140c4897d119e012e35a8b748087257c2a78982801f012c0278655001e042c02185851e52304c39880b2808713dc02789470172010c0258655068a00ca05cc0431d66012a021c00f0096042c027804312cd02ce12f86908087012c398804322a2195427b8259072a02cc34b85851b76359c21d851a8167304c01282530d2101661e980b9079d013e0258f5b0086003c27b810b009e0164759873101c6102420680b3132603342ab855f1e52097c53d80c91dde2c2c1e940e3809e012c3988eb300b2003c021810b09ee42ac07185611e52097c1b28a7b00660e5c1e983cf028a04bc16882fd0abe00541ad844d098a244c35f820910ad038e027804b0e62010c02c90ab1eba003c08584f70aae15645e180e3163e03a44c982bc81d3136424891890d321134130801481c7010c855804b0e623acc1c6835301d61dc439183d3178a005432d86811b410166027800f0086012c0858f5b09ee01642068eb30e6203342ab85611e52097c53d803316ae03b2066c73120722e2426b8a7b0d1e097c31940b3819a012a02cc04f001e012c0858f5b00b202cc39880e30cb603a42b08f2904be00cc1cb810b01db244c48a86bb109e215c4ef88190dce1bac30883410d32302c1e940e9809613dc1f7855881c7012c39880431cc2340c794825f14f600ca064ccef006502ce02c804f0086012c398838d0e461c8432d86a702063ca4128803280b3012c759804f81d2012c2cc859b009e00cc32e800f021613dc06485851e52153c28b82530e620e54348871f09ea1a9c1e983cf00b202cc63540c9809616642cd804f0066010c074840d1f42038c012825301922ea432e8b99087610fc190869681d3012c2cc859b009e00cc32e8043001e13dc07485851e52094c398839502161a4427a83d309c231aa074c04b0b32166c02780330cba002400784f701921cc412c810b17f211cc3d140c98012012c0218e1108e613642488ee4809f166c2cc8033008603242068409009e166c2cc800d04f610bc7a780e91e5205f482440e98b32166c021840d081200342178ba900963d6c7d08c511732345c21d8ee48193166c2cc8033009e) (ReplayFast.packedGroup 6 0x16ba049c00f0655020e02585d91f52175c0f48309002600bc0168093027a053409f8c1b00b601dc0a980230322106421a84371c5610ac1f88095093a002c47c81a1010627cc2c741a18ac200dc2c784e506d214241e887f313821cac4dd884f1e1e315484c40c9949a322204ac13d02a604fc016802f1f520214896849f0c22068404a862d128a074c0d880c883a71fdc4318da9122906861b48625079a32b40e48fb904ca3d9447c4191827a054c02d85d9010a064457f84070896131424a8497091644b486381a0832304f40a985d90bae02140628191089613147668495225a06860d086bb109e21344e08a4d176a06c627281e10a11068647f890919122cc477f4191818a002c0428a8f150a44b48b1834103e5032606488fe818b05ec13d83691f71025639d891307a21aec1a081f0809707a4009804b005e0534735809500163ae204ac1e90612012c0a68c1b00ee016c7358097002600bc7008137027a2bfc0e98ae9089e0a6c0bf829f083238ac1f88025092a125c19c8a410df632b446488f909ca293c7f6912e809707a404283090026031460d804b0362053c50581910066109425881a108a6001c04a8ae902fe009420681e4832307a40d883090026095465781d702f6067c0c840c583d20c24009806d00ee02b40628aff03a6113c2128033014209545f641d395fe101c4c9802504b6074a0a9c99302a60092110c4d30899081e644890483fb1cc44ea41f39fa207c6427884d13be29340f68c89121507b60ba86ea83d314c429a81e7810a079647c8e6d122507860ba85631215074e0e281d7079a0b040d441c5806200b412a81d714460f320d8c3090026306c228844f029e124c06bc99301ae00920c8c1a9006200b40c841a1801a031605080b982f606740ea404b8612004c35186a50d4e3d341528acf02f602e40eb825507860f045f28e6b018a0684019804b0d6e025400684251f3d012e00983091e9a02e40eb83c1018a095435386a3159e0a940bd83ab07862f9473581a100661a945a380a10012012c62b8d988343021435286a3012600347cf8419122635a447c40b98342004c18480c505861a9c152817b017200b40d441a186121a9c15281b902f63d341b3836506a62b3c3d38013029a0eb41e28be503423e5c0d88031033e090c35b800f0b3e1c8a0d8c24b0d4600cc26981b1089a12fc4ad8bf9217906c61fd8a8f09363c3c34c90188343004c05a82c3035200c41218bf9158a064621581638012028205cc3091e9a0d941a9824b06ce1a9c3d386a300262c0473580c505861adc0d4800f0062090c2cf895b1d66244c05c81751521012e18481631e9a0d941a986a70f4e1a8c009826104aa0f0c1e0803317ca39ac06284d3012a113402586b707f6126c0078f0f1c3a0c540ba80b882c7024c0a68bda824f0da439a86f68243140c05e41038e1e1c440a140ef8e2e3dca074c127024a0ad2071c91f144e246a059c6611f61029635a839d0e41021e30c8d5c806b05346c4400f801e02f401a405fa0ae450a027c2d500c5010e0758988806b003c043805f009e021c05980a5006a010c32f80e91b1a1c741d98731122a11b435d884f13be038c27288db0aea1b9c59b8eb5116a16c456040e988da1a8c35281cb0c1e129c00381f8819b1f7c8578dea8193240446b88c5006604841cb80c911fa1aec4278855109a277c4bd8a4d126a0334320913e819b2f3475085c701d102960598087001e00d405286b507261c9431b86bb109e277c42a897b11f2213452689c11d42236c48a85751ae2223459b86eb0dce0d24243801d0fb222d420189d7010a2aea052c0431ece00d4027808701921aec07188db019a244405288c8819b02cc48a40c98e624412059cc53009d021e1c6804f01661a8c35286a7010e197c569894709ea29c488d4087810e00d40278043153200ca059c087006a013c54c80431b1a00ca043c03502c5013e007808700be021c0778043006a003c1c68191009d021e077810303421aec007803514f21cc4064853d010e1394427884d1382277c05980cd0d06413c8228ad706820ba413b8e9c819b16cc066914503620ba456040b38a7a003c01a8a790e62021c1c980b28343040c01a8a790e620e4c35a87251f3603bc78581a1031218dc4a541a184fe0e4c35a8d871d25040e08180e309ca06820e1ccaf0383057c0d441a1995a1aec42790591011040e007803501de23e41c68f0b0086040c0d0838d0e621c84353800f03820d4c4a2833701ca17b475141c189ca32b435d81bb909e069676f8808834315d45484103871a010c01a891d0206248c0c8c7310e421c8c352865b006603ac75b898908c6157a0c3c0db063d021e043890082071aec42789df1c2e040c46840ef801e00d459f816300be061c5418cad01de29ba0c3c00f006a2cfc0b1805f121e23e408188c882c71cac1c683590e421bdc353905112be2e3208ac21103f5040e35d88550c7213944268a4d12f626847508d6312a903a669e873c8087003c05e80428193235c47188dd1526237a025ca8f1d9a032477a8448808700d400780430096017c504839f1d66013a066c9df1c2d02ce48e80b3124502e648e85b3038a1aea025c0351d66038c01a804b001e010c06686611f6202e2066c6bb109e277c8098e2901d22472025c04b006a3aca025c0431412))) (q (q (ReplayFast.packedGroup 6 0xe546dc83d70436098a13ac36f0ded09ce2198506836b0b6c42687b1032632041bb837904da29344d18d1d1095004642687b103260b6c42a897b0b961a7415b82b3025a16d42e785ab149a1e5c158808b011a343c39e8011036909ae2768c8d0a4a0f8422d42578d7e213452687fa84ab158c27389c484a71d4c2e7425199763222127c78f19a1091e2ea89d281c714bc07142418e6e30b20e0c1c103b108e64818575125508b6731812717560282112cf990a39088625f845081771bb435d406980b601ec2848902803b277c4e084e71b021b9c283820d020a121c552874b003a1ddc3ec8831044a08b4034828d044202ec404422d8006100a112c9c109ce141c243880707fa18741108069007600e440485e90a8d08864e08507090e13ac03b873c83e700e466241f18c7e1b120f4c7fb110d07164a18b7313d5011e42180471ed9070e895800f034106a66bf8914834313945d94191925633b438041538dce1bac23e80fb1e5903ce874802481c71ce450940d791f2158c48240c582ea242c2b18900817716e430e407784d61874036c5bb1011016609f81d2809701dc02c85310a6a012c184801303360da40f480e3087e111421c80f301ae009403680bb02fe26940628153224a33d2079c369061203cc3d38bdf04fa00340de848f172903ce1b48309017603cc12a8d41079a0e241ca81c281e701b4062800d0176024c1b48309032206a40d081c50b3a07c452282a1039e03cc35586ad02860edc64a41f1838a07241e6838b0387244c87f86ba834301b4062800d0176008c1b48309006603c422e81bd206a07240d083cc837b1aac35683f883430dd4019805b06d20c240e4829b07ae1cac2ce83a7098623e420a863709ca461c2b085090fe627044dd884f20f5064653681c9037a0f344e583910d461a94502803281c7066c1b4807700b214c429a804b0612004c071825b04aa00940c8806d0176031400681f1080e2bb40e1844d07e6068481a81b9038a3ef40f2c39105890716395839707a1068613b829b15d106461b4804b0612004c3d38bdb17be09f40a681e481c7066c0f4836900ee0164298804b0612004c0eb8caf02fe05ec01281911bc61e9c5ed8f4d012a1aac356827d029a068400682430476312c7cf84191e2e038c691419180ee32bc0bf802502f60c2400981d703360da402c806d0176418c0e28191038507c61b48495092e1bea0f4c36900ee0164298830904c2175c5418a2f22fe377c24a859083372454184819b00b6016429a804b17b6051429888f912261aec2ba8a2083cf2404725890a83cb00340e1c4070066109411041a1809628b404a8031048609040e9872483370164298853511f2244c27286bb109e27042848575122906460dc8191035101de025830900ee053c5ed419187222d3204ac3090026070c0eb405980960c2400980cb012a06fc02d807b028a01640f28191034202f4049819a834306840cdce01089e2b1424988370049064602580130612032c036819b037e05340f2819100b2051403d805b012a00341f983f103ce07a40d0c5d9034107a602581bf00260c24065806d012a01ec02c819b03ca05340c8800d07e60fc40f38d110066350412a8419028a016c7008ae903ae13140bf829f0536288c757823b004a0cd424b860b034232b458288c911f213947e287b91fda23920f3c0bd0126155c7678e0083cb066c00983090096032c03d805b012a079405e809303ce096c01284d308be114c1fd84990aae244c53a88f883cf012c0098309019601ec05e809300da02540eb8caf02be00340bf901d084a230c7cf802483cb00c402581bf029a0c2400981e50bb228945f283bf07963b2c61941e580b2012c0df814500260c24065807b00b606820cdc059009606fc0a280130612032c03d805b033631ec2ec809303433f444278857138220640d885a902ea24020cdc04b037e05340e9419182f6066c0194059809606fc0a680130612032c036807b012a0da4062800d00b207840d0802502fe270c0c881d283c310940e9c59f001e168a02cc0130612012c065806d00f60254062800d06d206fc0a681d3084a00cc12a8d4101c60164758824114ed038e00780bd1e2a0cac0bf8ae880b3012c0098309019601b403d8095018a00340df814d084a00cc20c836900b20e541dc8c111a45016602581bf00260c24065806d00f60254062800d029a10940198d4104aa0fd41f9836900b21cac39a86b71d2a004c184804b019601b403d8095018a00340df814d084a00cc12a836900b21cd43958d1113e635041fa83f108323ee40e782650312090c11d860f01c63f3447c84e51d91074e00983090096032c036807b012a03140068369034200940bf89a519c2096c6c28caf035208ec01b85d70446004c0d480311fb62c4402d8caf0bb223e483484e514e63cba0d0c407089e112c2eb84d31fb6125437d4191806212cc0d4844b134a101c01240a1893a164204ac30900ee020e0a78c1a8097020c13b8095009617640f3409583d20c2403d8f270a3a2b3c24c917c810707a418480831cd601ec793814d0a3a45f405084990809020e02585d9012607a404283090026020c70280a1028a02b413e87a7012a23fc57288f6812b02544848f2f15ce322204ac6bb10ae20644268a4d109e27046b48c890832242c0ba8d71177e) (ReplayFast.packedGroup 6 0x14dc517814f02621a1417a86b30a06174c2ea80190e663de45c283d68857140c14187330dee1bd421d83ab171d0ec639989af0262174c281853707760bd435983b10baa006431b86770cfe1bdc37a85610856245c2178c9b06ea0eb43848f7910e2016c68f442f810a02d41ea83751c8e1c22215c2450486112405a82c4882f00cc04b839119350eee09885d520020eec1f6d065155a2af432d8058877704c42ea873307760c341278441024d0eee09886b10a06174c29b8b6d049d0ec614189e503410cae180836908821bda159c023003e16446cf42538d3e1a6c27688e9113a221441288c6849f0a0c09885d30baa1ccc45a8edf113e2324475819305a6093c48b86b113ca068447c841f0366094c40286371635093e09885d5113e0b4c0c9824f05660dd41bd86f311b5093e0988283120a174c475824f0f6d0a0e3998a8b0179077e3fe87fa82631ccc0ef8a2f02622a0211ec02f005a19aa098c1df0e6608f433d81310d621c7c1d886da826308f413081df0c3e18ac4af8ba1047a1a1c33d8a2f0236044427a86290e660a0c0988301187d04c665681a10ac23b7c1dd86d9065604c421e43bb995a06841f683bb117d0fb665681a11012207c83e83bb90121ff447c8c3b1a663dc2195ccad0b3a06843538bc117b20cf41c581fb0066002c23a84c308322e0a11ec23d177608f439981df06560eec8068a2f022e13d41cb83d28777309c4c0432b83be08f44d487330db618ac5d082831ca2187c65687330db218ac5d08a2f022e257c27a85610c5214d40d08917002a04c41e98cff066a0dd401984d70d2e18dc25f8ee7089a099470983ed15090a0e39989b481330264006423d8e6608f434b81df0c3e28bc08b811109ea1844358832b0cd609141e9423d83be18ac5d0895f0c3e28bc08b811109ea18a43088733047a0a0c26d832b8d623aac35986a7121e0f4c1ba9033067a076c3238709105638c2141c1df0c562e844af81a10c3e1ac465686b30d4e28bc08d811109ea158439984d707760cac141842f0546002c00a86cf0856113a195c1a10d621acc3539175026332b45c887670ede21c44e4878f1f6e35540989115200e0caa1ddc56104922f9448b83bb17221d9c3b7887113921e3c6aa813106f6332c88a43bb860a0a8a11ec1a1195a1acc3538117022213d42b083fb082e2a1426b800b05060f4c7db823d067a2e4423f8b7d0915077e1dd87330dea077c3688495024e1ccc34786370d6230dc13089170d6622d444f88db11920b4c0c9837b16ce32020efc73303bd0eee39986f50dee273c39986db07761b42245c8d7118a2edc577447f9106411c444445f8d621cbc732445d805a165a22ccf1b145d0f0e24e84f507851146218871e8897001c0d1444984b23e9a223c5b7101205642e643038606422a222c5a918ee1692050c6f901421bda1ecc37107b1108e39a83691942049c6088627084511061b48a2f0c561a146fc8c3e887f064c621443b8dea32f437b407180e2003221cc727086f328c38f84359f3610c626081d2885f0c1c7ac442587a20f5c11b82628847046c180818317c230fa20ac7391bf901f630f807d12290d9e13c833c80fb195448b86550c3e304c2fa86590cae00cc31083670c6e0dd41c5807d11b61ebc3088e87116901f631b861106ea297409981390ac2047c5b9807d01890d9e33d86790cee18dc30884f516e60e441a08375084624541b38f4107521b8420a85330a5e07048564415818a1052211c34106ea264c21186e91256249c468904d1179108e431885d141e26ec381903a882b394c48b44138d52182425d860c880b0bc44f843f7893214721ccc3991af50fd618689c687e7158c48643f188562b120d4c81510261fdc4ef81a91d3e36021f7cfad1c010f8e4b58d3687b32eac37b4249817a163c02f856111f20c2c1ac8c370e6a12745f7859106ea0e1c1c6811707ae092413083d9121a22cc46389070c7e1c14439883b18fa23a45f28d2b11090f6647c83d9014602f42b0858f00be1cd461b849d06b22fbc1ba838d070e0f8c438870506570cac45f43e38146139c3fb8a5115c635521ecc887017a163c39a8c37093a0d645f78375071a0c2c2c8811707ae09845f283d910e2245c620870887b3294461d43cb9e821cd443543c386724144088802480e701cc00643c194a21fdc0d081b11fc10efe5158e18877346040a843b583ee45da1d9c65306fa1c0a1d1c56717d22f5a1bcc5b519910dde10f818086e71ab46ea436f8d4e0a821b6c38b066d08f6783823d19b907260e483d686b71cd44ee434580ea13ec28f40f385fa31cc4c980f281bf037c2ae43359e820e2c1e941c18baa14cc6fe80170382075a195c1c31e0225b482d432191fe15ac4844315841e098a188cba30462131a177c705135a322216ecf2922f90b5e3a084e907b2142a166c5670d36277c40386e7058717a42a042c19e521e8a15ec6a70db908c638082310e090ad617f836907a10ac627689d885330c044e3429785de0a8a142c925123e20d447a405f8e6a0d7c37c828500be0a262c180bc850b0d7c37b86f9093a09e400382831822009460680491e450a0e00f811b1b69017e1af86f70df2127413c8db7042a2e84012805f023605846da427d8e4e0c0409383691cc609f439386b114c909f613e83d11946045c635427d872e)) (q (ReplayFast.packedGroup 6 0xee448b872d099614d412788ea89971ac436e43b992260b7c65688f9187a32a418bcfb720110b7e16f8c3d0d62410448b86b30a661c044388afb1b5e32b461e8d6f1d790b7e61e8739087501b6137806c831b125426d4175921e185c4ac40b185be245444f80b112260b6c464818d04ee0b442d18cad20260c5c0078731072628b448282c709da0ee41b28e4908fe05d426588f887730f441e780ad04be0ee218bc9150162244c656818d0516245c35d884f109a270441489bb0b7223e4253859f0dca352471d8487121e41047968317199516e648a80b11226245c35d884d149a0b4416f818d113e0b6c46485a304ee11fc68c834106ca16e472484f7059639ec48245a384ee1a9435a89170b4634641a085b98d76213c42a89df12f61bac2b0917d1595168e65688f909ca1aec265884f0dca167e4ef8b2e8997132c35d40b1831a245416f82d120263edc4758cad0162232424588f9017a24142b580bd09aa09b446d835314c621f226ac1a1092f1dbc3c78c3a81631ce4359903d0fce02f426a8501092e02c47ce449784ee125c35744d58d6609dc5bb81cc831b245416f9013113e22d417089130e720b4416988c90d6610ec47c8fb711d602f448281a10ad606343f98a4d187506366bf850709d6100403383fd121e185c3b087450b760634127449f84ee43521dcce4905510b7e2d188c9110e227c16f88b505ca244c16890130c220eac24f802306ca1f2c1dc449f913e221c172891320260b7c2d188c90e7226d42e988eb05a222d430883ab13d6021466b8189195a09dc359859e87570e3c1c880330e7240f43598277077216e45638d5b1b0a38bc1d584d50a2614547fd849e8b730604724809b133d0ee639c827706ca097c1dc8ac28b3f167c22e83530506107c5238d150b5b13b448245a3913e0b64443459f913e221c17282d91226232466b8e49158d09ae1358137000d09ae89981370011000e4268a4d109e201c276826b0b8a000c506459b8d76278471e413d827a026a2ccc5a11f11165e2998e548b27158c57b458f8a6632d22adc72d1bf915561808dc087eb14d41fa45539912021464d40298052238a03bc5330dbd00a627385630a121bac08285070dce121c1068765105e2a943f187810a86150401c83db088203640148123167a16a440980771e5900a627385430a8207cc06c802908b515461c982f1079d153e65689328a9b362c2d4401d938200746bf454781c21aba292c4cf1245148e2e18a5e8363140c0d844ff8d3a17ca21cc0b5087113f60078fc289f7003c89042c189ee0b02274c0b504f902ee2ba80ba849b04ec12644e1a13e41aa26fc0e71e75137680e905485bb13dc16e439989fa24fa078c27f0731038627c80f0801b038400640e781ce0032037c06f0019015e02b800c80a30144006404d809a0032078c4fb00190126024800c80130024078409d80120272003c00701e1026e003809a89972b0442740b3806200b40e980b2898f004c49744b78e5e26ba029c053013912d685a8527153a022c44044b380b60f0452b423787ae08dc1e844b1a10e42ca253c4e513ed1296731849d0ded128e5a487ec892f1a8c35582cb02d236c211bc2371ed1030642680c1137608c220cc07b1cc60bfc7a58f1d1741042620c840b07f1040608081090b51124620f84ed1a15122e00c8d6088ff01ec389444f8a1a113a23ac5671651113e42d8dd10c0d113627b830d05ba218403d83651e99112e1868b6e8883150c2a080f907b625421b0c44106c225745d086f488831be42c68c10887b0e341e8443b8a661b721a2c8fd120e248c2b389c1003a06c2142c4f71e52146428d8fa1081a198a0ecc5d5061636bc39c82610a5e07040188a94838b0c1427b88610a6601ec70186a7205a3124152407580ea17640e24075861601d20bcc1f1122101d605e828700ea10bc0079013038a14bc0bc85610f8505e627b85190a3610347d084090cc601243cd800d04b6004c0bc81d8838b003c1438147a02611041424075850e02f421d8ecb00ea1b844bc85330a5e051a03ac43b1d960a1c05e862d087a26fc3218861028e2b1c13b817f054603cc794851500ea00342318ec51286071462c89f12095051e00b862d09ee2ba40bf8f29028e0d1428f8f5d001a00942318ec518b2137c79f914b0ab5051e00788c9110e3f3c28a82a304f22d6c8098cad028e110656d8cd8828f003c492814711e910f676584f70d4e1b1c7a680f300ea16044f3800c88770d0400782872026456c217c287122910ae27b842b0abe3fac7c3442b89fe00240178cee85130f5c1e781331b710a1e05e82870e6a2e2a143c5831de1015614480bd050e1be42998f3d1f1e01521e5c727171a30dc1c6849d07950fce1bd879487ab1cfc44343bb8cbe45221d8c3f312050cae8898888856712e4303424f883e344c54e40b5816a279447c4131a0822c2205ac131016a093a098c1310baa1ccc195428385920b1c2258c44816b0a0c28182b305ea1ccc4d783bb0262174c2ce8537076210bc05880b5012e378c224803307aa10ac3148685139e0f5a1eac73305ea112409886b30ba6175437983d107aa273c3468685130e3d842618cad0832109c00581a31dc63d92217c3b105ea1acc281828302621754399842f0dea10ec2158495193609645b2442f8e6626bc09885d30a06) (q (ReplayFast.packedGroup 6 0x8061a38269063a3b44115820085ab078c40441ad801e277c0d641ed8a7e13cc0aa8ed08037277c00d81ad835a24120f1c20b0f22300a00dc01b0bd9065e38f8abd0cbe01620c2c28b074a225416a88788037277c1a386eb0ac23a1c2448611181226e400d866d03da1f0450c82690076179448287391bba082c23c829506f6016c4648d6700ba26d201fc2d51681009e01380da8037277c1a386ff0dd615ec4dc81ed0f8224446208bfd0faa24d400d87810f3200fc6cb81f111d500fe1a38313119206145d6837b10e200fc18d87b51dd2065c0cc81e283db02f44ef834703d90f761ee8cf28bdb003c48b43ef8bb2004c04a803107dd17a62048e550a3907162ea81c5002e20da2f3cc471f11178e46982db1151137680e84dd17521572146c28d231d17460758972899313242d244fd8b7a13f22e7c2771f8d0f664ef8e3c852f25bc0e98556839b099442041b1a3361bd206fd01d023a046406f846f211904064438d831191011e05e804706d21cd4211809b87b20282023c0bd03420c0448b88f90b9e026c05180468137040448b80bd110e244429a8a670136016c0d882770e26427414b815f173906c605e80c5122e173c0d083010362262c61f82a90d5609e410f910b220218344378455100e150448241b186820d4c880891510de277c0f6410191f202f406289170b9e068418086a30d4e1acc0d8888712223c6c04d805b13160a941a0910b122a04044ad409b8ba227f2023c1b104ee026c66b804713d506c648b88c915c61ff452889c110e206c4880881d0399174606281a110e21fdc28488f88b9f404c0628cab1229138643a881910e229443fb8ae1099a1dec2758c5b031d0e466f886ae860f0c1c05e82dd00f6292c68c40479cbe011a04dc3010722138477d809a89c309dc3598301059636c472f815f0a5e2b1c1d78a1a8137026c27045cd89f2146c28c80790c4a261225dc06f0a3504e609c800688e3182430684bb08e10e6e1cd83368b971cd41808369079e0f5c0998dbf02a117267c482a28b8f0c3403b44e994a21fea234c3011609032606487f2845b1ac4393828709d20c141168e63024e11a42e045c589da0b541338d5e8b871fec57a89708b832e8427a821b0511073602d8279039916ee4888639121d16e62dc858122d916e6359827f0d4213dc3598b5f170e41c485c80f10aba34840198f3116c5168e02d8341052d167e2cf8bd90ab2157425c80328b3f03ac4bb452b80d60004345429784ee0a5a26ac5671bdd132e08c833a895b00246f8448b86820d1c19b88da80af015c566445d915622bc43d882511250fb64878c3912210e961d2887b05b222aa1eac86310e22e8c3af43ab91921acc0ba80e31776386c16fc73905ea11741f6424f898201620bac1751191091e323875082eb14cc81e408989da02220acc2ed1a31040631b8b2a807732b461e810112261ce41278175116a0b7c475803b0a66107c0ac88db048e232417a86b31bfa0e1c22e8c9b13da02140c48d130a55091e16f88eb0202244c127803b083e14cc00b888702ea22d461e8d7317ea227c0c48246807704044898c3d0e7226bc4648daf113e0b7c4758175116a35cc01d888685bf05d445a86e30202244c1278c3d0ba63edc5bd852f1f4a221c48b8daf1192227c058808b032639743da887120821c020bac24f0202244c61e830102ea23ac2978d6e82eb30f4080891306021ce416f83d5100229444bd8871075625e458288c9122e2e8c5198231174a05d21d5cc3d0202244c127842d0896107c1808cad0c2217542e6889f0312064c46483ab19ad112e39c87e70b1e175424543d5987a0404489824f0c222a741ea84ed110e24142c7853300ba24b21eac41f01460f5463888c887ab04044898301187a1ce430886b31bfa0eac13b82c9010a1e22127c3d511d623e40808913049e0c0405e890509ce15ac6568fd509590f560808913049e0c0447c80bd120a139c2b58c3d0e7232b42e98fb712f2221c4648ac11c11093e080891307aa245c35888b511f202f448284e70ad630f439c8cad049e236c22f8b93071a2f4432d900d00b204ec41c88c91a56099c4438b831f6e3cd21eac8b511f2040448980bd120a139c2b5890f00762abc4b083d4888342dc48b44158d7621344dd8705025a2e9a065c06f0195040635d81012162245a080ccad05be003c48286bb0083159c427884d10ae277c52688190dd6083440384ed0a4e04042d488090a8604940208aa506323e421dcc571180d0c5e075894485bf1854487424f82b2335448941598dc6093c058828b05be003c358815912090b7e145815b049f0b7c127891685bf30f43588bba849f30f42ea824f0aea23e416f88c906f629ac43887b5183a163c44342df882a30f2127cc3d0baa0d1c3088b2b0c6e1ce46ff41598ace22d41a38269187a05644758fb701c6221c3d688f882b309a4276890f1aee334201dc6b9187a00ec1278daf02b1093e127904105f60b7c47c8cad062e30f2127c2fb07710566489830d049d00762b5801c807732b448786150c2e14cc29a80ab11f202f447584e5083e241461d84d5149e1ff4400803b1382201c4bd8d710a8211042f381590ba10ee616f88f9017a24142b581a1195a243c2258535187623ac3fe8b4b100e179c2a0424f92260b7c05e81a1195a227c61e88c90326) (ReplayFast.packedGroup 6 0x9e41c68337039a34941e641cd84660c52077c313036a215c40c884d149a213c4ef80c5034203bc3ef834b17f6149a0dac84f13be031412186eb01df242c0da88a680d30d4c21e404580f60bfc29880450f4e0c744c9840d0a4215841a086bd109e277c37589148007000c034853105ba0d9418e40698006232414a804b05fe028c216891701de1afc426885713761ec440c8069039a1a0c5d181e11a7630844808ac9142e15ec2bc864d1ada2d2426841e1949a26ec34f8705055e149a0e6c6bf10ae2064426884f13be283c0e681e704da09ec1a083530dd6238a034c6bf10ae206442789df141e2134216806906820d4c0f081cd0dd6079c13688e283c326f489740698d7e215c40c884d1376283c21682a500d207345358705225e0dd413c85d1103a446c19c907121720784203883280d310b413d826f00b601a4151426f8d7e213425389bb1746213c4e084e5149a10b42858485056a08c4138826f12720b5c76a42b58d7e213425389bb1746213c3d88d3b07ba1da43e98402854b1afc42b8819141e21342b081cd04f71afc42789c110fa079e35f884d13761ec469d8ba310ae206467887690fa6213c4e08ad50b4a2b841ef8481080507364dd89011b22098a077c2951192000c48b804b06d21af4427884d138226ec07783e5039a1584377895f03ce09ec53588d684f70da417f887d1376148a0f3c27919c207bc0be8953217507361b48f1b231503be487829500062a0c35e8857103221344dd88c9122e028c21681cd01de1c141c08383159223f425385730aee128a0e6cac91fe103be14a8003122e2a0c35e884d1376213c17f80ef00b607343d340ef952e32fa034c2a904f209ec84f837701dd000e4648295000601a448b80a303ce1cdc17f86bf137a213442b89bb10321c141ba8bf3056a236469388d683cf068406286bf109e213442b8a0f100e26ec40c870504620e0c131890b120233144fb8f5503ce03e45a4426384622e944a7402991b200a446b406991920a5417f853100f64254022831d054a1e9c1a08993081a147429086a90ac212742478a41139a01a44f1892a80d329ac471803b10bd000e46482950096098c1b280030a620c72001c2ff000601a410b8a4484c7232414a804b063e000c034835304f2098c1c48ec6863f0a54298807b212a011418f8e99122e103428e85210d5212742478e27217d01a617f81a10d7a213c42689c113be26ec190800304f233843d380690e0a442c5e34069876201a2001c6bd000622a448681b511c9000e42b8819109a26ec4de87050e0208c446f88d911ae0e0c322863b0e9a13343f5800286431ae439d8917137a1c141ba83cf06820d4c121431f852a0bfc298807b212a011418e82a50f4e3a646e28917081a147429086a9132a42fa18ec0451fc50c6e39580a10dee053c22c82d4852b0a54170c2db11910b561eb821b0849011684f86ad00f6011214ac04b113d0a462b38bd70dd615042a1820d08fa03ec6ee424391ae238c6c088d88457221c55a88c8840b07dc0f780e701ba11940124201816a244a0fec5d71bfd0326275808d019107b646d870110e221bc3da801b0961078e1ac8240812b090c04a419584c20c24758418786b21a9c5c683c30ded05de006802482ab1cc41b48a1503f9041e745817b01c103f613f8f3681b71ad413b8e7c819b102428c4099980a09aa022c4090a3900f60a5811e804f0bf45224001851606b40ad80990356009c3e089df068e09a44dc8e870dd6082c244874b0f0a011401e800102aa065204cc9df1119011601387c10636055401ec02713be3a1c10583470dd6122466d402b813200ca013ca1904d20d1c14a89df0dd6041c5bf801b004e141401e802b01fa01aa015c9df068e1bac7438489035a1f0413487730eee1e043a5820508f2245c18f837f0a7e036a013ca19068e2dfc00d80fd04d220244ef8e870076179450c8347052a1bac0838489004e06b43e089171bba081423c831f007216dc2da87470e921e143bb879f00563604035402780361f0450c89df068e09a474386eb17fa1f5424480270a0601142b880cd16fe0a543a587650eee1e7c29580fd85c6244a066c0450f82277c1a381ad17fa1f543758e87091215c43b2879f040214fc3c98269051620247568c02808b06b41458ead008a061c4ef83470dd61f545fe87c101f9011600d8912804f277c00d8177035a23fc06687990f0238f449481ed068e1bac74387c1143209a456e8045052a14140308027101200ac18e417783da277c0d687d5068e2ff437587c1030e0a444818add01fb011407e8ed1040205544d9879c808b277c74383470dd612243ea8bfd0f8209a43a5876503c61e143c9879f101205dc100804504550a460c389df1d0e0d1c37584890faa2ff43e08a1904d238f406687650f021e643c98201004e0a441708177000208ae0aa9118804f277c71e83470dd63a1c3e082690a0a018440480db0256009a0c3c9df068e1bac74384890faa2ff43e08a1904d22dfc14a82e3020e1d2c3b287610eee1e7c295850500c23654404402b86fa0dfc0158186804f0c6c5cd8027005507b64ef8347003606b43758e8709121f545fe87c1143209a429e8d810ae20c84481874b0eca1d843bb879f15ba07b45bf829505c614aa0f6c9df068e1bac2b88e8709121f0413481ed05a9))))) (q (q (q (ReplayFast.packedGroup 6 0x150c2a0861b0c3203ec1f084a907cd07163ad81b4808b0c0435881b5122e19b40228fb71ade14bc0ef81c50e020944437808b003a2f520efc01902de01141808d6f0a5e03147db84ed036a1ac448b86b30d4e223c04587fb05de1ff45289087100e21c41a98d64838b00640b78045060235bc29780c50d6206d448b81c506820d4c37589f511b5071631b8045060235bc29787390d621a9c351898b0542016c0f081c5077e18440fe910b0c11071602283011ade14bc7db84ed036a220c0e281de83c300ec1df9026808b19b427686b102de06d448b80450e0221c44378a51153a1fec47988810896007447340458e720c0427686b102de06d448b8637008a23cc8218567038a204c4378a6b0e0a236c1ba83530c9107162b386a30383277c4038e38808b1ce418084ed0d6206d448b86a70d462a7452a87fd06ea0dec40388db128a0114522835301a2301419b854902c208440fd845518c905be0da816f04ce09b446d805f1169069e15d852c82df02d43588019036a245c3598735034e05bc0d08f49038a16ec38488710f6a2bec48881c10341076627688b2838b1cd47a480b50aa90706786890f07da14cc186902f11d61b842ec889e82df069c0b786b1122e18fc3718150834f1cd40da86b1122e0dd41bd818711b505be35889171dce1c240b78cad1e9223e20b7c0b512221cd46568ca10ac205bc180899b030618920b7c8b510e229440d984e082bb22bc01f887a82a7202c43188710a861504535815282a3244405a8914818f094c20f80c71ae62d3c2d98888818f107c43c88a1011616cc682403f883e064c04582d9156a3454402869d1ab1006e04582d90571006605e80190a5e057406386b10d4e1a9414381510036056c46d8f41007e146c119859f0f36174c2c7403f818e02f400c852f02ba054414386b10036056c46d8f410d4e174488d8389006611b41ba89170d46158479481cb218218dc3088a5d1229006e0a880bd003214bc0ae80c7036a1ac448b86b30d4e1a8c0e088b500363ca412d83ef110e022c01f88db1e82174488d83750712307401987b5039621c4383401b8d62245c14380bd0032031c0e0852f02a222d42ec81b50d661a9428c851b0466422446d910108da0dec438886f154e1ed400d80132165054605e80190a5e057435380f302a1057635285811421054605e80190a5e0c046b786a7060e221c063816f11b606d4358891702a221c43da815d02e30b6444f416f817a14bc1808d6f050e1a9c1a98c350466262c8858f290a2e0cf410f817d09fa42e20a8c6b1122e1acc35386a30e0a44043808375186a18dc885862e818f02f400c852f018e05bc00c80c71f6e006406385d3017a14bc142801f00461ac4353825f0e7236bc00a815b11b63d042e881511c4a00cc26b82210d2d05be1808d6e818f10bc3588917050e02f400c8cd910de277c43887a90c5a404c03a85bb0a5e0a1401181b50d4e1a9406388b520062ca437482671e82158428c851b0b3e0174204805b0f36012418681eb0dc2122c1db822302e20a4c169889e818f1ac448b8287017a404c297828500461a9c352830113262ca47a682a10ac205f428c84091f11006605e86b10d661a9c35286a303b2079c063865708520784011862309b605bc14b90c10c1a437c46d8a411962084c10781a70032056c6b082a7081e20cc7c441a78baa1a6436481d082df07640f380c71e6618dc14386b1122e1a9c352860302de03ac19f833d06ea05041a085590ac2394c48a416f83ce031c301850d08de076432b81e10046136c3118659017a1ac435288db03da147413880bd0d661a9c3518f8902fa05bc0d38305038907b635886a70d8e1b2c367869904ba085c10c82a102b507860ec81e7018e3ccc31b8287017a06d435889170d661a9c794913108ce143430181e1004a3d7403c8fb311b607b453588af039b090c43840c783ce076405e86a50d46031c1378f2904ea0a5c2ab86070582073463142758d46079c0ec826f1f5e02f435880c711b614347ae82718382056a137c6a70d4a1a8c311882d0c1202a410786951f821a4a063c0bd0d4e1a9435180c71c86211c7d780e50aba167c08c81e0848729448b7888683cf1ac470d41d9850e1ac40a382870d62245c47580bd036a079c0ec8533110e022c11988db06f6107c7484233817a1ac435286a30466008c2338ebb1ea213ec14b8c4d097a126c4c78d6707320122119c6b10d4e1a94351916b07120e2c0198f7d08da447a0f3c6b1122e02f40da86a70ac216040f38a6b11b6290c8b541e790ea206456f891083b30a1c05e86b10d4a1a8c28c844f0a1a447a0e0c73903b236bc18582610cb214bc0e041e18d4a359c28d852f0a1907360058dd0836b1acc464419986a60db209ec2cb027a0b1a077c13b0861026e00783690e56026a056c0ad054501161a98e5680530da421282d504e9000e14a804b05fe000c007804500520da418d4029852a23240018045001e012c17f80a3018a1afc42789c113be201c0778069036a07341ba8395072e00cc01484a10d7e215c40c884d149a1ec40d08c810f9206645b586bf10ae20643ab41cd801e06d41a0873110ae2064062864880d31cc400782ff06a609e44ed838d00d230140a68009000e44dc15140ef8d7e215c40c884f100e277c4e0800f018a0d14077802906a6) (ReplayFast.packedGroup 6 0x48448288c909ce15d4104886f10ea277c40388190dce010c37585410a8611f42f280fb00c708340314209922e139c2ba87050e0229ac1ba863711b608243f987f70fa2218c2a085430dce082c0214209922e1c041048c9084171bac22a80d10c220d0459942098aea245c3808ca90bca2e8c11884e70cda23ac2008a330a0e24e41fe87e5101a116c2a083a310061874433820d0dd506162ba810190ea20644888adf11d503262dd8b270085018e4758adf1bb9014628180bd0b3a032403185d3122e24142ba804513521ce47db815b11b6089438087050c6e0dd43d2825f04b204043738d810c220d04347805109b2135c1e387cb00650406080886280a31b9c021861117921a3c26c84d7004a00cc06e8143067202740284063922e140c05e89050aea011c46488b504ce018c0518911113e0b4c31f819316522cac38082350c3618641a7887507020e0c6498c750411018e464826709ce15d4443818500ca1cfc12a83bf00c61fcc4e0820b069e26ec40982231221032648b8503017a2414119857501922322119c045061e245c28182250e0a0dd411e8233116908f68658916846725141a982790102262a112c87102032944080422384621112110c45f0e5e011417a80a501fa27c42608ec283db07b405241f389ce27044ef88070802141c37583fd020a1d840f9874480ab01541ac8098843f039c19c421d90de201c43887f70ada142407c854282d301142978bb8818703f41c3835502d2030c0d14197843a065c770421d87261cbc0be421982be068a10bc88b119a22e43fd81ad0ff9084e087826a83af02f427b8e0a806b0e5c01a408380f2020a0eac6a90a35020e1848082833f1df43b6417380260bdc0658033033e05cc012840d08a6125428c4127812e131a065c01305ee049c0128ea9081205cc0ce9091019505ce0ea821703ad049e20684d308a5026e09381730426026a077c72f008a276c5e880ef08bd026602282f513e20e1c04c8f80842702d439a830106d200a46f08117014108462d186ea83db0e746748ccd027e04ec41c4197808a38541c9819683d738dc58241e9816a0e4c0be41e7837a37c20f0c2791a99077e018802d03a50716007808d08360cdc12684ac837f14042d041b782360dc415141b58e6a1de209ec2810279069e25f842883373e248698efa82ff09e44c7835d1b6905f6022843682e7011439a87790b9628d410d8ba082b305ec802410b84ee0562083cf890a35037e48280bf83d2232205bc0d30a8502be3568106812728bc37e8ba104be0a2200cc17b004d002e00c800b01d600b4007838b062e037c54f809304fe2a3481b85610b0616041aa841b042a083c5ee80af028a053421580bf079e05cc39d80b70216023c65881d082e7003c39c816f8a5e051a05fc14505a20f2405b852f0dae2a1c0a340b7816e1f1402140b795d6249a057c38b01d6024c5468581083640dc10780df005e13dc2af8b8906aa0064005802d153e09fc35386ab02860f3402980b7015e1472049c0df07160c5c00c800b01d613dc09a809312de1374231851f0a3205bc7a0841b003e083c72a80bf0799024e00c800b01be3d5c09a838b01d60c5c2b085831e5216142c08355083608541078335079a024c2b086d505a2244c35f884f13be010c48a4093826a0f3409f82d1005e13dc007823d01260c3439c85e9028d024e00784f70e76024c34984db0bd206fc64c803b164a244a06fc38b003203ac27b846f12de3aec79481ef0835010e01d86e6803303ac00c90371be20e2c67b4019803237c427b8141027e306406f896e803337c4075802f09ee010c0a0833f09be05b40b980190d5d05ce27b8df1005e010c0a08c1912de11cc01080eb067e137c0b68165182a1abc00784f701d63e8428f813f028205f414e817282fb003c27b80eb1f42146428f813f02823a3c05f8173858a1ada06fc0eb067233dc2338bcf01be00920b7c00b005a13dc79481fb12de34dc2318f4082af421410e817d02fe0bb489b90911e9a36c2047cc85114a3b74467408d8e560e340c340118d3a21343d882db002213fc117876c808b05bc022891480d7140c297853300d62202022c6b1033613b448b8a53036a011413381b702ae05cc047808d034e08c43b687450b6e07120d3c87110de1d9c4ef880706f216dc37386eb0a821d141a7834d08fa1d820b9c0450336055c27681b504ce1ac448b86a707e6236c0b988090ede1d9c437880310c635d20b9c4ed0d62245c0b987fd10de3304296417389da1ac40da89170d4e277c40386eb0a860d040688d65067221c41ba87b514a2069a0abc567033501ae2b3806b0ffa29444ef881510e21bac26a831080d7099c2b381c509da05cc20e8c890f9201ac437887513be206460484d50aca33aa035c08d04ce1c14118818f055a1db43d487750e8a055c1478293069e01aa0c7c81504c5032606484ed14a6099c0db81c50b6e063c3a28ba304621db20e2c4ed192e20243b383830ffa204c43787fb04c50116022819b80322412022c6b1122e22d40228c9102de1ac4022830109da06d448b870110e229440e28a9d0ff623cc447819b0a6a011c35386a51c0601ec1fb8f1e838b1ac400c816f122e0114380887114a221bc27686a70d4a300448881c5018a346c03d8533044a0d0a062c80713be031459e86e70dd6)) (q (ReplayFast.packedGroup 6 0x31e407086ab04f237c430783eb0a3214cc72a879b099501f60268dd3018601f4312859480fb3d0451d406780ce01f4061c49d091e182a03ec04d00ce374c7a4859480cf013463c80e10a36147c29785e0809b0114026832f00ce151c2d88c4721722414024832506ea0144464838d1316245c10288b480cf0114026832f188e0cc455085bf09ee04e401084711e92019c03e8d5080cf0114550838d09ee245c026890509c603444c784550a92201c437881c809b01140268aa103ee019c2098f5280cf019c02683b503ee16fc482861112ba24541c68357122e256c31b847480ef1c9c1b0404d81c20134033890506ea01444648045019e0e4403b85b1075e0ea421d80c2819f0e3448b8f49122a3d4c0338905008a311c2de846b065a183c30686370c2211d203bc0511192019c7a4838b01c201340228df107220cf42d881ef039642341078025013e0114186853300ee053c55b80cf08861042107c0e1013e14cc1fb8054839724141ba806f018722d42e28886809b011413c8c4706a6262c1da804d0b31019e02284f7154213dc7a98ea508da1604794855f1e8207bc4c6833d0d56072a028c20f00a216e417a806700a209fc107804509ee1abc10a852f01860a1210ac051001e386a033c387008a3b4c17c805104fe0aac1ff82c9153e01d40338daa80a30884028405581c214cc25d405180a2015448a4121903a3362003c16502ce0cfc7d58357000d0146107827f055601140908bbb07561ce40284121920a159c02282f513e20e1c48b820f04fe0aac18980c909da311c090885d0dd60d045e491331f01084e60b80a0842316f42fd800d0679083e02a820b922a001447c40558e6a0152104c5190b2e147a102c267192d07ce4ab87ee83db16fc73841dd8cfa19a20e2ce4f17d5070638f898712c502b632a87290c3e2b44056871f1e7a0d8c351898718c9023639b8359071a02346cd871f0862337c33d8be6837f0d64395838d011a2f4438f83e3086106b64f28359035e1cac1c68b8d0dee2e842c5858d042a07120d4c231028102ee1a6861b0175065e1c08e34831f0d4c13c82a705460bf40c0417786d209020b9c2e904ee0b1a0a6cbc9179e04ec066c10f000d01ce07080cd00e5049e13f839b04260cfa083c1f503de081401984611a5a05da065c26105fa0f3a041d03f00fe146c0af86a5027901fe07089e7020d004e2988083024e01fc0098173019613e41f8407f8a62175c03f4127829a049a082c10506a10616109833682ff1d1c3c541758bda24120a2c005122901ce07085190a3610340398024820f0384083414190ae206404c8cf10f9904ae5078099031d04a6427880713be159c5eb82c3008104962b3885081f720544318871174a169437386eb0252120c79640f18d3616c40e040c58d6a114453c40ad87420e7c019865b0c3e03144c084b9015a182a062c61f0d461824056c3230ded01fe065807f0065026642b8819109a26ec2a6406782ea02f2031c2310f99014602282f5070e026416482c706ae09ac5e780f103450016028800500ce24442ba90a700c614d457b88ea80c7001402890a70e5e003c03180ad11b6140c022853717c223241368887113e296c06f4067800a014403385d308d1019e0318051001e24140338cad1192031405688da818b139c1368f35170502b602880ef0009019e02880051be61cb400785750a0601143718a590caa1c7c0a0900d0972019c30886231826188405681bf18c612cc0bf40ad8d5616fc2de837700e2356a033ca590972011439686550e3e181c305848d0b7e083c0778f0680c33c6c632400580a2003c48280ad0146018445a859300090186056891100c60144007890509ce011445a806119a21ff476f81ad1082236c733890e80c33edc475400589ce15d400289c113be201c1ec85070faa021c2a083db1605001627385750ffa204c00285090fee218c5d287d5233900162ba88130b521ff46448125191e10840338061233a05241a68787193a0012056c8b500a2003c482888719721fcc52680df00c7014428180fb00c6048c29b406381f614d447580fb0a6a15d428180630eb230ea031c0510e5e03ec29a8051001e241427385750a061b8c031891115be20544098afb0782277c6d480c5041a111c0f9406386820bec03188db068e22d41c98a2d07a209dc056412385ea1cbc58287bf0ba6065a002c4e70aea3604590886310ba219c3fb87d11032142428385410a8613242198adf00720f6c0918403000a1f4c3c087e30ed2036422d863d03ba209a07dc4b700a103e66478c9f1dfd018e39681ec80a303e402889170aea01145dd806302b603ea031c9170a0603e40288fa5017a241427385d3008a2eec39c82f50dc615d413b81a90b520514224812b0432335c1ba870510e221bc10e87f713be201c56085070dce1bac2a082cd08f6018a095c50301f201447d280bd120a174c17a86e3158e40fc1a0805b1b020f04431412193761f4438282311466150c09587cc81f7140c46d80bd120a139c155873901320d046c08b2b10ba26ec3e88705046215042a1812b09561f3207cc0fb122e22d407c842d196615d4270891081f7245c28180fb008e32cc28180bd00a21b8c2ba887110de0f044ef821081f715d402280f9061e221c3d5847681f3061423b40d9807203e406c405180a2) (q (ReplayFast.packedGroup 6 0x20ec52888c9212a00542ef803b009218b4443866f120a01745de8c7080b72454002804f001605bc47c405582c20452029c1c9046d013e005872f071a05f2026c7fd19a1012600585bb122a00ec23a8916807b1e8447e402f89ee01142998b070b8d003600589150b762414028806b1191002e005820b186e002c39a81b1049202d402f895d0c4e189408b8111017a0034109833d0bee117c028891706ea1094186870510e21ed4786400d801600343128735036204444ae85f7067600bc122837504ca045c1248627017a068448b8637016a01444648669084a128438482d11cfe21c2017c65f1ff1003631287350362002c124800d12ba00bc6f886f3065a3d4c235860e805f1aac108400d986e257431283b502223bc2005cf49009a002c0708bcf09ee2f240688341029a2414271804f122a3b8448b802f001a37da017c61117a62072006c9170c6e115402985488017013c31b804d008a2a84017800b1be20e4400690b901ce18041dd8337007a15841a089170092162c595891480933cf42ca403d808a2a84017800b0722012428f81d50a5e1044011818f008a2a840058055005e01241c881d52172013c07383bb120a014431b88c91e92245c0358914801700bc0268045188e16f4199803d0c1a0fac0058dd31035002e0178045188e0ccc2de803d0c1a0fac23284551542002c13c80d10412241402786370ac2165403b89170a8a014e6f28700807b01340178045188e0ccc01e8dd30c4a1274308804f0c6e24542b08595165217b201ec045188e09e4017803d0a3e14640868596807b00bc0228c47065209e4550804f009a102c01e80250436014c28d8e550b8e1b4c097805b0011014e0228c47005e0ca402685331786014c1e9405b886241c2029c6d5079900f6027802f003e03747998f490c6900be022804f009a01bc6238279005e17dc19d84f5007a102c20d403d8a3e146408c8596805f0114026804f00de311c550802f00a6019c28e851f00b600f41b040678816019c012405b8a5e01140058c47009e14442ca8465034e079a029c04515420134027806f001600bc62382791caa14cc029805b03de07d430180250816079c74084bf008a171c0ee877880b716f419d860d132a0fac28c400b8016254a029c3610b9a00f63788bcb174100be022804d009e01bc62385bd00a200bc08c807902260cec0298603007a102428a80730c6e232448b8701039a23aa01ec045009a013c0378c4703ce280425f805a805f0114026804f00de00bc1f586031ba6147a017c045009a013c0378c470b7a1834193802f0a5e01f41dd865f085206f4288803c80fb0114028804d009e01bc2de802f0a66014c550860d0016241462383271c4e09e4464859d00fa1bec48a89170a6618dc035c06b04a101f6288811703ce050c25f8032805f0114550804d009e01bc2de860d0016311c31b8a010a3610242b08117005e01cc48b859d02863ccc080870080e701141dd865502060af45aa86d8805f16f4027805102c60274017813f1dc2011418686dd0dbe19f4627406f9be22c3c1c840678d5637c41f590c080b714bc214404f80ce013c19983271be209e43558045009a31e4005890503ea07bc07080511e92117c48a859d00b614bc299805300de39540898143006611ac3038611185601ca037c04500a2013c355804d18f2038403381ef001637c4193805b0a66014c22f859d066607d4037851f00fa181c232846b004a269c019407d809a31e4070806f0a3e15840228051009e1aac03381ef001637c4193805b0a6614bc7a48915120a1844039c4ed0e9e12d2037c04d18f2038403381ef008a002c02786ab1be20c9c02d85330a5e117c2ce8f49122a0144199890503ea102c28883eb07d2009408f814b0066130c26284ed096a294440a8e9680b73d24022806f0816216c498805b004a1ce428d81170db21a14369406f8a322adc24e848f0c0d016e7a480450816216c49880250e7236ec34286d8809f01140268c7900ce002c0fa81ef01c2311c2a3860500fa0ce4027806f0a32146c0398e0f09262bfc213845f00b616742618143006501be7a48915008a013463c8067001624142a38051188e013c02a807d0b620384464809f211a166422f891700de01ae045806b10f501be48a806f1209027e48a8045009a31e4033800b120a151c0288c47009e015403e85b1010a027c09f872500df159c061404f809a01f40228c790a8e16c40708c4700ce002c0f785611742013c037908d010a016439280c3922e24540288905009a23244a280c303b21ffc0a940c384ce13b4680852680df019c0fa804f006601140268c79001601f419c8c4715fe144c22f805b0b3a050a02dc045077a0f1436e404f808a013463c806703de2e8448a807d067204740128561068203846238051119200bc061805b0b3201bc45a888704ce013a061c0e1041e423203ec067008a013463c85470c0a0384623800b03ea07bc006804901ce009401980c30932125428e852f00f9030e022804d18f2151c0708c470092019c0f7800d004a07d407380330c0a002c0ea851f0a5e124c03ec4270986117c2ce400b83ea07bc0058e9b1e5200cc25c8d211cb20ccc3504067809a31e4022806700fa1aac5038df080fb311c85c833e80cf013463c804500ce01f46238049067d01f603e8067009a) (ReplayFast.packedGroup 6 0xfe029803e80b70014489403f800a1ad413f839d05920b441678189001e068c0b2803f067e04ec2fe8637122632b44f740538d6a1012027c23f03be17f2026ca9f03f6007c13540479f5600fa022c6bf109a2934042800f040d00fe19b80cd067d00de6f8821e805f1824083860680171ad46ce4005800a002c48b8037009d002e00785ac800b01140268301005e002c46d841f000a245c01f837506f6232413b82c9010a14a45288871006e11da002c00f120a001448a8567006e00bc3fc8910800b013401b806b000900fe52a802e806f011c01b800f005e245c00588db20da00fa023c037001e0014017842d122e002c46d803f06f60114026844b0e722b640238879083e022c74840478d3600dc007802f122e002c46d8afd007f00dc0268739008a2b6400288c903ae0eaa01bc90509da00dc48b8905016a2454017866d19a232dc3fe89df100e0a4201bc905009a0014017842d08961ce40228ad905be23242768887007e227a002c03704160a1c00288f9122e035c0234005809a082c1b4804506b61cd414380050602026c050814f00a60c0a002c02f085a011402688f9000a245429b829880a30a2437e404d809a011402d8bbb001e014202dc04d001e245c027c179005d013602788f9120a00bc005805b122e1cbc02680b51e9207a42dd8cad17220ac2026c905122a159c017805b122e3a0402e805f0ff2013202fc55b05bd01764648905122a159c02d89171d0200bc216800b11b6011427684b50ffa2944000881515be057410b8bbb1125016e482802f0016236c02d88c906f6017448a83f303b2295202dc05b00bb00bc21686ff016a3d247fe85bb120a002c46d8cad09da329a02dc6ff0016236c48a805b0e7240a202dc905005e07c4026c02f0016236c45c80010099013e0028915016a244401784cf009e22d42818005122a0174017842d0a6e028c482800b11b609a402d805f005e158c273800b11b61ff452889c1100e205428384eb1f7e33142d383fd01aa05242db817e80bf06cc017405b805e241428184e7085a125a027c04f000a245439a80b50a0600bc21680450bbe07ac36c404f920a158c48b8047800a00bc4ff8150805f23ac023802f02462322017c047005e013c2ec85d300b609f4105405b805e011c022820b07ea017c45a404f8e5e013c1868be2809f1bfc0e18469009e245402d805f91f21cbc332888680b711a445a404f8016236c00288831162016c5714047805e013c02f805100be199c023405f808a17644db820a809f00bc4648045017a2414105873507ea23e40278cad0846328445a85611a52221a027c0bd0342245c005804f11b500de05a820a805f011402f82f511d6038c0b4852f20f212dc48b802f120a2444033889e805f14bc17a80450016236c0b484b7135e056c13b86df089a00dc01781df050604f40af83af158d019e48a863f0e0211d4438886f0c36186457d88071d4216ac00588db09da159c05b405f8016236c464805f1d02245c1bd870510de277c47580450b8e06d448a85331d02002c2ec9003063a21841a089b91209017e464800b11b6011403780670a5e01cc1438f49138e0b4403a837506f6017a03ac9051192002c46d826d0b86221a039c52f1192002c46d891500e6003c48290a70ace21644318a5101bd01ce00588db122e221c04581711681019e464806f0016236c13688991102022c16c8067120a10fc64440678016019c46d406f861605a4475406b9e9208b2033c00f1682245a02fc439122d016e00087fc80a3002c801404f8ec62322024c00f120900f614d85e6805f09dc0228843033636c2006c5bd1e1d002e017873900b624540248005001a014446482670016011401e88a11136038c3bc889910f2031c8b7800f122e294443883d50e0100f6024805111920b4c017805b122a0014133800b032600f405e81a1120a23ec5db880909221ecc4738fb7156500f601787390092003402888c904ce002c02280e30ef200f444488810b66031c0078247122d00f60178739008a1de407180511192064c02482d3001a099c005808b17ea35cc15b8fa311da1ed4420887104a6003c48b90430e0100be017800b009e0034028854a805f016c48a804f0016245c66c886f13be0124604805f0ac215e42b3890500b62454005804f122e336443789df00921f5401e88710f6a003402888c904ce32b4316889f0ece00bc16984f109de221c0458761056e062c3a2405f80b62454005804f0192245a02dc00d00a2232402482670016011405a82871de21cd41e586f30b7624142b0891706ea2444384887110ea1fdc3da8a51103213b460e832b1dce1de407c8bb6801b003412488f91de20512006c0490516002c022805b0a66017c5dd804f122e01d4006405f80b614cc18587351de2170461b405b80b6245402ec0450616271a02dc00b008a1b8c1858bbb16de05a40a34049809202d448a800500a2002c464804517761ce402d88b71162224c2d980e30ef2057434f845c80b7011400580ef1f6a26a2024c00b0b7601444648045009e245c024828700be24147fe870107ea21c4274887a8093013c00588b500b6012403a890480b72454005804f122e336443789df007a0c04022805b00ba1b7a01ec005001602f447d803d11ed017602889150016013c2a585bb122e3364438805b10e6)))) (q (q (ReplayFast.packedGroup 6 0x1cdc0ac8e2d1ad606dc24e80e681170da439b8fe318e6024a023c0790e6e022c0478359070e1f3c13f8167030e011c1798dab17860b3c6d283d302ca097c0fd408f811e022c02d80790556014404a83930d6a36b44f28aad116a13b432d8134812b245c028815b115a237443b86c109da285c42689f90c9e19345268e3f0f99022e02d807913ca003c04781e3122e0176028815b115a235c43b808a80a301e404a805d02aa0142054cb910a9d017603c805d012a023c05480ad011a2e4402d807509da153a056c05d122d02a60078916812b017403c826105e2245c39b8b3f07262fdc05a408b8ac61afc4fd8099139a213c426823101b205043c1811280fb232c4de88dc80bb01e437f808b00ba0146130873706d20bf44ea80cb1b7e203c0998a2f00a2047202ec08f012a01f4045807913ca017447c409580f227940bb85e5011601f40b0808f803e01e2028c2610e6e175c5188095139e0142045c08f0dfe4104045401f8e6e007a047c079011e18dc045408f8c3e023c13087370d2a07f40548d311e561a8c35585bf048202841b581f8811f0bc41ac838714ed022e586807d840201e600a805a80bb01d42738cad03761b02023c35901f900a646489bd11b5007e07c862b145e0324540401580b201f40b4872b1cc6023c024807901ce045c01486ff038600541b4801f084a0b4408d8de30ac21b04023884f109a29344e0805d11f2141c1fd8c6d096901e603e816900b2398c2b081af174201e40ff82d105d206b4656808b1146233446f884b0d81022e02486c1109e213442b8807149a20640a784ed191215a4464808b17f501f60b48059011e398c02482fd00f2039c0b480591cc61cac4ce82fd00fa0e541cb8033071a0da40c181b702361aac5ef8bab18c60eec38e4079933a398c03c80ac80b301640b4872b016e1ad41c9871f1f3610c459f405980b205a405b8b3f0d6a1cac1c9871f098222d402486ff035e1a240e18135814e23e44438563153501660b480b7167e1ad439583930e3e10d439582f107262cfc35a871f09821a241dd8ca100b204d403e82c91c460f446a3860d091e273a05bc16f02d201d435e884f109a293442b8819016e32b402488f909ce069205bc9c1116a012437f81c3037e2e4447c80b7101105be0b481af035a2e44656807502db34e402441699f06245a0b3c3871a9d058e078851e82c3058447c410d919a1fec44540e3821a038c067803282c301d40ae86be82bf317484641538d7e21344dd838480530bfc01440e981d216a2088c3791b262022080cf4506be09e40a98a2f20ae0444080415d8ac6139c427884d10ae02644e08807137620640ae85070a8208c451983db191505762b9827281b3139c4e088070a12036466241599e8a36f4064415386be1bda0a8c4e713a100de0fb8036829f237444b8fef1181053628680f0829716f42328606828f030c072811f823e033c79941458e0a24920a1c7fb10fd04fe66888ea827b311c2cc82a68277030c07240af8d4a03840578139833a04f2086c0c700e5015e0868056826f073c0e885d7002d04be84f8f471f1104a635585bf0b7a1722093c6ad1e8e0382091c0c30c19047e068811f18ce037a08fc0c50b7a181a08ec737075a40cc1d386fd031a3dea08cc0c3189d045635585bd01be0cf204ac09503f9044e4dd84a7174624e2087c84d1376159c0954095832a175c1308094821b139c2b187f4820f0b8c4488b231115040e2b38b2481ab234400388e28193035406440fd870e0cdc07e8e57079e059c78940c981920092080c36717b2015207cc6f70dea03244e740f180e6434407240ef94c20562075c4ed109e04a430a8f6a811f1cac04740e78a7a1642004c53d001103962ae890481c7156448240dfa172241206ec5811209035e2c2890481ab162448240d181ca2412067c0eb1209033623189048193161c48240c788da2412062c46f1209030e2338904817b407448240b989ee241205bc56301f100fe01f805680cf427c03340b587260312056c6ef0b81029e1798416814b1aec02b40a1871e2a2204fc73114f1027613c819881370ba424f409185d602e2047c369094901f627a8bf080f31cac20c407783ee041a03ad0c300b501ce2ab890480e3157c482406f8d76107c4268a4d132e02443288653033d01ae4918b2300ad019e012807120922b3c0c04005800a023a02fc0051a950176002853880af00144934053800a14ea027c0050d6d013600285da808f00142ee403fa0362534600400f800a003c0058912805f077c7b0400f8caa02b4394861f1c8a2b441b589cf0382123c784400b801619543368aad005e22d4007890509da245461590c30d7e213c4268857141e277c4038f6b149a20645d284d50a8211f454e89a303e61692017c6551cce1a8c721838d18f2276c0c7802f021a304a005c8db001e241427689150caa003c4828567001e241435d884f122a201c2a189df01e226e418c8808800f0e7413f86b5001e001c016800b059e029c11d8337067e015c08780088017001c0078031073a013c0934007807e001c005824f0149001e13f800f073a00fc02680071d26280c13f800f073a00fc02680071d260b4435a804702da1abc0ed8161026e3c4402985fd05e6376a029c6370cb6404c02d8cad0d7a213c41485ef121d013654f804d0309) (ReplayFast.packedGroup 6 0x2934024809f0ff602d200ac6bd109e009400a80250092159c008802f13be201c5eb89b9041a1afc4268a4d00ba043430c84ed180228f4020854107c216dc0694015808a0002008c00100c600bc04a805101460094024803f013202942b1801510aa213442b883b0f62293440c84c9013e02d4001826d011e03a407385af002203fa04fc00100f7012473d8a2c807f018c0128049007e000403d82ff0096000c35a839301b6427423f8811043101d600e88fc80c7009403186bd109e277c024808900e901f606d807d145902260008049000609dc35a80db172e2f5c308803b01660eec05381a3038e16fc159407d800201ec15f909c80c7018c012804900eb1af4032c84d149a04fa031c04b000100be017808c808b0114516405d8286230202bcf6b109d00be012800f0076040c02440298072015a012c08d004a00a448b4025922e009408888f8804b009448b80390ace1afc50780fa804b0004174827718e602e401c88db122e285c35f86370ca2194c6548c41109a283c60989bb174a03ec33985610af225640ff8025018600bc0394059807236040828d7e80af159c07d404780ae277c023803b00861ba448b890f06960d24519857901f9011e0008277008d015e000827711ca2abc46e8047970e311c7c4909c80730a2c000c00100b500d61aa8c0e802729344dd888b028a13b404487fb13ee018a008c22f044d002e06088c4800b08c40234001800a02b400080a905c600e2002c005116a0124000801300720b8c44585670d76213c4268857141e2e947b58a4d1032186c00540078d6a10146d58a28800b004c48b85eb0026000408380388003000400280ad010e21dc35e884f109a1ec45268007016a099c0c980f5056e04b401a804909da268c0084035815a21dc01a40078002001405688770d7a213452682f300ae012435a839300b20172002c001000e001401c40078002015c03283930d6a0bcc003827f1d2602cc5cb81a3077631e2032c00100ae22d443b83930d6a012417986bf109a03ac52680598166154a02bc0010026245c01c88770bd5000600080750071002e5fd8c8880030c240098057116a1ad41c983ff0002001c13f88211ebe2e5c84883bb00661c9400585bd01c201f2000c08d0d76213c00088da80af004c48b85eb0026245c15580a300161aec427884d1376015c00080f911b602e4382870119b20484118812b0c6e01942b080cf01be16f406280bb07f201cc25e81d280af004c0358916806b0164009c05b002603b403a83930e62003c00388b505a20b8c43b82610aa2032406a888704c21cc404f8035091a074a009c05b116a03b443b82e300ea002c02b8013110d015e48b86bb10aa25ec17182ab00de015c565406f80de023a02bc6bb109e000435d82ab016e03e402b40b791aa01be20a806e8027175c009405d809202dc27685b300b903ae427800101d62372088c0c10d7d01c600f8071018a031c6f891748203235c060805081fb329466540f9909a26ec3828567035103de1c38b1881db00e402d407d8176317a02bc0b900f9005600a805680d70054035403f802a00fa003c015000d02c600a80b081cf005429240d9802a426a06bc0150471035600a80ec81a3005467640a5802a0292065c015210d032600a8e328177005442d40b7802a247205ac01511a102b600a88bc815300544474099802a240204ac0151245024e00a892a811f0054479408d802a2452043c015114d014600a88e28073005448a80391222021c0248051116a1af442789df0faa0ee43a587850002215c40c884d149a201c2b38c890b5203dc51e40878072054c48b4039810e003c656803902d9022e00a8bd7122900460088808810f005448a89170cda22d400586bf142e213c4268ca90c8e277c40380011376236c382881d06ea038404384ed0521021e03c801f1e82106c19c81ef1be2009406280d701c901f603c801f20e901e606e8621028d019642689bb055605042b0813b20e9017600a884f109a20248b8826701a9014630c856f1649002e02d88f9002a002c48a80ab116a244435d80bb0b36213c4e089df09d61bac043828d0ec20144273811080b3005435e884d13760642005c05b11f20054336800b122a22d4171801d00a305d400a8f191229011e72087cc8017005433688b5122a02ac11486bf11b6213c42688571382277c1ec89bb10321bac02186e706820d342f2800b0c2237742418917090e393c74b809919e2143c08f80651f022d240cb88c88073005445a8edf04d2001c46d401f81a2304c08f401d8d760074427401580b6007c4f28014803f016c028804700b2005400f817700ba00e437f81c3133a28bc78d8c6f119201e4136854e80f31d540a1403980b2005402e8177003e011c02880391152228444a889b112e139c4d54039802a0164023805d02ee007c01c88d31206247c47282db02a100e60238059002a01740bb801f00f20b6c4de803900f901e600a81771686232a02ec1770e6e040202cc05900b500e601c88d680b301644f2805900ba007a036ccad0261017602c804700ea13b402e808d001e02a202ec91700b2011c02e831306b2090403a86bf00da057447d406d80ea23e401cc6bf109a26ec380864d04621c1442788070ac6139c7aa8141198a150404c806d0072115c49d404780f2011c13b82e90116)) (q (ReplayFast.packedGroup 6 0xc0078c6f00120074011804f188e00447998033001a2c9430881ed01c2012c031803100b2442c01a860b095e3f92006c003001e013c2b3800c80230074028838b006d00360018023188e007400280b9003e0034038805d02bd003e00e80f72216014a000c001001e000c0028023003a005402680810051003e00088f9002200ec00183130d7634fc42789df1052010c2bf857d001d004600088f90d7621344dd8a4d000e004400b40078d76213c4ef856b000e1b9a008c003000a007400f8f81004a00aa007c0390406245c4878ca91c6100261c481f500ad001e273856b00060c4c35d8aa314d2213c1068487002100060018023003a005400c8027007e00bc02f8001000e0124026838d0012015c0168054800f1104000c0030046007400a8019005e017c0008c47000e013c02486bb109e277c045400780060054013801d000a0e1c7c08dab1b6606e442240018076003c35d884d137629347dd804909da000c0028023003a005400c8047009a0e34017800700ae0004030805f045601dc084400f8076004c0078910805f011402c4013800a000c1898069005e245c35d8013109900be01d8003008218440028023003a005400c8047004e0164000806100be00f4205846502960fe402789911f022f0c01740698076184400180690172008c00e80150032011c022805900c2037402f81191bda038c2058c5e80d302e4001802300f2011a033c02301721aba032c5bf02290006093800080c704f400040618252000202fc12f000100f601e800080bb16640004059831e000200cc0190001015e0f08000804f009c00040538b9e0002028c09d000101364ed800080973e24000404781e60002022d165000100e601c835080834554000403f98e60002018c843000100be3b8800080572514000402985460002011c279000100761a98000802b0bf4000400d8002007c0fb83b50b7e0d743108122800b02340008003212a23e400280a3001a012400183130d76008c03a884f0c32186c008c9c113be0162006c0010006425401080058002000c84a8313001a005403480110126021c16d80d9014a27e442689bb149a27dc00240118002000c0348010802b02340008003002a004684a80a300221aea006c08d0002000c034909501460032008c84f141e277c336802b002200740148902805702ac0214015800209841a989db071a1cc40b5400d91f219b4006801d00230004001801f128a308c48b400d80763a32001c94d0002004400a8003001a01ec63740038002005400680490022000c0188a2d010a2b92001c00d0006028c00a802b007e1aec42789df0111000e0008015001a0104001802f0091010603e8000807f00340248075024a23aa00ac01500224174000800d0092012c017c0650d7500ae006800f00760124011c0570d750056000800d145a02145728048801b005400680218d76005e48b88f9018201aa00ac0170022008c04680a3002e1aec017884d1376213c48b88db002a320a00bc00d122e2ec401c8001004200ac006801704ee245c02686bb0122283c5ac805301a203ec060856111f201fc079402b8072000413b800d122e004416886bb109a283c4dd802b19b201ac07d80c10ac223e405780f3081a030c0b1402b805201aa010c1ab007e245c010802a807f0004155804b0146245c35d806f021e0102015c02b012500c604382db016900ae06589f901250036046800d005600442f18c6f05c20082015c00d035600ac48b802180421aea015d05d002100860008039109a26ec51988571032213c3e089df0022028c0018021111a0ecc339876916921eec0e282e715f209b41bd84788043004405b88d513f20ab45d3400d922e003435d8a0f0051003648b8011001a0084011c88705ca227a010c00d0d76213c42689bb002a283c00882d1020200fc01580210046188406180310d4631940918f330496025c0f24031800218840118277172e3ccc0a58f6100620112015c00104ee264c01580c5018e01141b781571d3101160008f77014e026c4089090805700044c9802b0d4a3d3402f80f08057000413b8b971e6600ac3548060805700044c9805f01e2290c03982a902e6077c10c40158002277c00880b9008e042c23f86a30682264c88586e90c22048c058400d922e0004130801105a2010402280510d7600fc00a802100461884061800d0d4603bc787400d800209dc050800d0cae3d8200ac001002a09dc4c9805d018a031c0158f771e9a0f34614918114c2019a006c139001a00ae0008277014204e4015809a807f21344dd884f13be28cc01f405d8002264c42689bb141e017c0788f4d00b9017e01c856101f501760008a4301ca36ac4eb405182021aea022c00104ee02bc07980dd008a014c02f814d01050116000827701e603740578261081a147c028829f026e06740228f8880a30004057827701e60374206851f025e011606680f0808300e40d582ab00220b4405182e70f761ef435d878d109e213442b89df1376206402081010ce622340a48a1f07661da2020c001009609dc057810b08fe03cc1a0836502f60374374805f0c2200ec286840b1e1e290c84886a313ad00fe01d888d00861ba406b900b0af20d2407e402f821e245a012c3750e0a25fa00ac001017a05ec1b9400b8016234a008c0250022005405486c3109a) (q (ReplayFast.packedGroup 2 0x2fa003c003000e0004002800f18de1b0442a897b00d9001e0038005110e000c000800f18de095c4644007800e008400080030172008c00e800f009e019c031910b00c9001e004800b000e23e2005c003003e00140048001003a3e040158c6f06ea1af44fc884d001622a444887b10326006a004c0050002) (ReplayFast.packedGroup 0 0x2d808d0002001435d884d149a000c0038049001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447209 : (runProg 6 (evenMask 217) (s2447209,get4 s2447209 0) p2447209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  intro h32 h43 h44 h47 h48 h50 h51 h52 h58 h59 h61 h64 h96 h107 h112 h114 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have good : Claims4 f s2447209 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),Z1704,Z2739⟩,⟨⟨(R Z469 u66 66),Z4020,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1257 121),(R u6 Z1920 6),Z2895⟩,⟨⟨(R u6 Z647 6),Z4121,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1414 96),(R Z2112 u107 107),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R (R Z894 u66 66) u114 114),Z1552,Z2360,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3787,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u51 (R u43 Z1760 43) 51),Z2782⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4043,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1317 u122 122),Z1958,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z686,Z4162,Z686,Z686⟩,Z1455,(R Z2169 u122 122),(R Z3260 u125 125)⟩,⟨Z935,Z1576,(R (R Z2431 u107 107) u112 112),Z3546⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3835,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),Z1840,(R u51 Z2812 51)⟩,⟨⟨Z571,Z4063,Z571,Z571⟩,Z1365,(R u71 Z2004 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u71 Z732 71),Z1481,(R (R Z2297 u47 47) u61 61),Z3319⟩,⟨Z984,(R u96 Z1627 96),(R (R Z2537 u114 114) u115 115),Z3591⟩⟩,⟨⟨⟨Z431,Z3875,Z431,Z431⟩,(R u96 Z1207 96),Z1881,Z2847⟩,⟨⟨Z612,Z4087,Z612,Z612⟩,Z1390,(R (R Z2063 u72 72) u112 112),(R Z3104 u122 122)⟩,⟨(R u65 Z824 65),Z1516,Z2329,Z3375⟩,⟨Z1019,(R u1 Z1653 1),(R (R Z2697 u114 114) u115 115),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),Z1721,(R Z2748 u125 125)⟩,⟨⟨(R u43 Z481 43),Z4027,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1263,(R u6 Z1925 6),Z2902⟩,⟨⟨(R u6 Z653 6),Z4137,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1418 96),(R (R Z2140 u44 44) u58 58),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z898,(R u96 Z1562 96),Z2365,Z3470⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3803,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1118 7),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2793⟩,⟨⟨Z533,Z4047,Z533,Z533⟩,(R Z1321 u122 122),(R u7 Z1971 7),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z697 7),Z4166,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3292⟩,⟨(R (R Z950 u67 67) u115 115),(R u96 Z1614 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3566⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3841,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,Z1846,(R u51 Z2818 51)⟩,⟨⟨Z576,(R (R Z4070 u50 50) u114 114),Z576,Z576⟩,Z1371,(R u48 Z2019 48),Z3085⟩,⟨(R (R Z760 u8 8) u32 32),Z1490,(R (R Z2302 u47 47) u61 61),Z3325⟩,⟨Z990,(R u96 Z1632 96),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3879,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1223 57),Z1889,(R Z2857 u115 115)⟩,⟨⟨Z619,Z4104,Z619,Z619⟩,(R u96 Z1402 96),(R u57 Z2072 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z834 65),(R u96 Z1520 96),(R u48 Z2333 48),Z3382⟩,⟨Z1034,(R u65 Z1670 65),Z2706,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3758,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),(R (R Z1742 u66 66) u114 114),Z2753⟩,⟨⟨(R Z495 u3 3),Z4031,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1292 u58 58),(R u70 Z1941 70),Z2907⟩,⟨⟨(R u70 Z668 70),(R (R Z4149 u50 50) u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1425,Z2154,Z3246⟩,⟨(R u51 Z905 51),(R u96 Z1566 96),(R Z2377 u112 112),Z3491⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3817,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R (R Z1820 u44 44) u52 52),(R Z2802 u114 114)⟩,⟨⟨Z557,Z4052,Z557,Z557⟩,Z1339,(R u71 Z1991 71),(R u121 Z3026 121)⟩,⟨(R u71 Z717 71),Z1468,Z2264,(R u96 Z3299 96)⟩,⟨Z965,(R u96 Z1618 96),Z2488,Z3572⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3860,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1191 96),Z1850,(R u51 Z2823 51)⟩,⟨⟨Z580,Z4075,Z580,Z580⟩,Z1375,(R Z2034 u8 8),Z3095⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1502 u32 32),Z2311,Z3333⟩,⟨Z999,(R u96 Z1636 96),(R (R u51 Z2620 51) u59 59),Z3620⟩⟩,⟨⟨⟨Z453,Z3883,Z453,Z453⟩,(R u57 Z1232 57),(R Z1900 u69 69),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4110,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u96 Z1406 96),(R u57 (R u43 Z2080 43) 57),Z3200⟩,⟨Z845,Z1526,Z2339,Z3390⟩,⟨Z1041,(R u65 Z1679 65),(R Z2725 u61 61),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3762,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),Z1746,Z2767⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,Z1301,(R u70 Z1949 70),Z2911⟩,⟨⟨(R u70 Z676 70),Z4158,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R Z2164 u122 122),Z3256⟩,⟨(R u51 Z916 51),Z1571,Z2422,Z3517⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3828,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),Z1833,(R u51 Z2807 51)⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,(R Z1347 u59 59),(R u71 Z1999 71),Z3052⟩,⟨(R u71 Z726 71),(R Z1477 u125 125),(R (R Z2272 u107 107) u112 112),(R u96 Z3308 96)⟩,⟨Z978,(R u96 Z1623 96),(R u57 Z2505 57),Z3579⟩⟩,⟨⟨⟨Z417,Z3866,Z417,Z417⟩,(R u96 Z1198 96),(R Z1874 u5 5),Z2836⟩,⟨⟨(R Z601 u5 5),Z4081,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1383,Z2049,(R Z3099 u122 122)⟩,⟨(R u1 Z806 1),(R u96 Z1511 96),(R Z2325 u125 125),Z3341⟩,⟨Z1003,(R u1 Z1644 1),Z2693,Z3641⟩⟩,⟨⟨⟨Z460,Z4015,Z460,Z460⟩,(R u121 Z1249 121),(R u6 Z1909 6),Z2887⟩,⟨⟨(R u6 Z638 6),(R (R Z4116 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,(R u121 Z2098 121),(R (R Z3207 u122 122) u125 125)⟩,⟨Z872,Z1546,(R u48 Z2343 48),Z3422⟩,⟨(R Z1051 u69 69),Z1687,Z2732,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1065 6),(R (R Z1716 u2 2) u50 50),Z2742⟩,⟨⟨(R Z472 u66 66),Z4021,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1258 121),(R u6 Z1921 6),Z2896⟩,⟨⟨(R u6 Z648 6),Z4122,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2117,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z895 u66 66) u114 114),Z1553,Z2361,Z3443⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3789,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u51 (R u43 Z1763 43) 51),Z2783⟩,⟨⟨Z527,Z4044,Z527,Z527⟩,(R Z1318 u122 122),(R u7 Z1962 7),(R u121 Z2936 121)⟩,⟨⟨(R u7 Z688 7),Z4163,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1456,(R u43 Z2185 43),(R Z3261 u125 125)⟩,⟨(R (R Z947 u67 67) u115 115),Z1578,(R (R Z2433 u107 107) u112 112),Z3550⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3837,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),Z1841,(R u51 Z2813 51)⟩,⟨⟨Z572,Z4065,Z572,Z572⟩,Z1368,Z2005,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z735,Z1486,(R (R Z2299 u47 47) u61 61),Z3320⟩,⟨Z985,(R u96 Z1628 96),(R u51 Z2606 51),Z3593⟩⟩,⟨⟨⟨Z433,Z3876,Z433,Z433⟩,(R Z1212 u72 72),Z1883,(R Z2853 u115 115)⟩,⟨⟨Z613,Z4088,Z613,Z613⟩,Z1391,Z2064,Z3158⟩,⟨(R u65 Z828 65),Z1517,(R u48 Z2330 48),Z3376⟩,⟨(R Z1027 u5 5),(R u1 Z1655 1),(R Z2699 u114 114),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),Z1724,(R Z2750 u125 125)⟩,⟨⟨(R u43 Z484 43),Z4028,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1269,(R u70 Z1935 70),Z2903⟩,⟨⟨(R u70 Z661 70),Z4138,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1419 96),(R (R Z2141 u44 44) u58 58),Z3242⟩,⟨Z900,(R u96 Z1563 96),Z2372,Z3472⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3806,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1124 7),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2794⟩,⟨⟨(R Z552 u44 44),Z4048,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1322,(R u7 Z1974 7),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z700 7),Z4167,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),(R u96 Z3294 96)⟩,⟨Z951,(R u96 Z1615 96),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3568⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3854,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1170,Z1847,(R u51 Z2819 51)⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,Z1372,(R u48 Z2022 48),Z3086⟩,⟨(R u96 Z768 96),Z1491,Z2303,Z3327⟩,⟨Z992,(R u96 Z1633 96),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3606⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3880,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1225 57),Z1890,(R Z2858 u115 115)⟩,⟨⟨Z622,(R (R Z4106 u50 50) u114 114),Z622,Z622⟩,Z1403,(R u57 Z2074 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z835 65),(R u96 Z1522 96),Z2335,Z3384⟩,⟨Z1035,(R u65 Z1673 65),Z2707,Z3670⟩⟩⟩,⟨⟨⟨⟨Z187,Z3759,Z187,Z187⟩,(R u70 Z1091 70),(R (R Z1743 u66 66) u114 114),Z2755⟩,⟨⟨Z501,Z4032,Z501,Z501⟩,(R Z1293 u58 58),(R u70 Z1944 70),Z2908⟩,⟨⟨(R u70 Z670 70),(R (R Z4150 u50 50) u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2156,Z3247⟩,⟨(R u51 Z907 51),(R u96 Z1567 96),(R Z2378 u112 112),Z3495⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3823,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1139 71),(R (R Z1824 u44 44) u52 52),(R Z2804 u114 114)⟩,⟨⟨Z559,Z4054,Z559,Z559⟩,(R Z1344 u59 59),(R u71 Z1993 71),(R u121 Z3029 121)⟩,⟨(R u71 Z720 71),Z1471,Z2265,Z3301⟩,⟨(R Z973 u52 52),(R u96 Z1620 96),(R u57 (R u51 Z2499 51) 57),Z3574⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3861,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1193,Z1851,(R u51 Z2824 51)⟩,⟨⟨Z590,Z4076,Z590,Z590⟩,Z1377,Z2038,Z3096⟩,⟨Z792,(R u96 Z1508 96),Z2315,Z3335⟩,⟨Z1000,(R u96 Z1637 96),Z2690,Z3632⟩⟩,⟨⟨⟨Z454,Z3884,Z454,Z454⟩,(R u57 Z1234 57),(R Z1901 u69 69),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4111,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u96 Z1407 96),(R u57 Z2081 57),Z3204⟩,⟨Z847,Z1532,(R u48 Z2340 48),Z3412⟩,⟨Z1043,(R u65 Z1681 65),(R Z2726 u61 61),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3763,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1099 70),(R u43 Z1748 43),Z2768⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4037,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1303,(R u70 Z1950 70),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z677 70),Z4159,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),(R Z2166 u122 122),Z3257⟩,⟨Z925,Z1572,Z2424,Z3519⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3829,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),Z1836,Z2808⟩,⟨⟨Z566,Z4060,Z566,Z566⟩,(R Z1348 u59 59),(R u71 Z2000 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z727 71),(R Z1478 u125 125),(R (R Z2274 u107 107) u112 112),(R Z3311 u112 112)⟩,⟨Z979,(R u96 Z1624 96),(R u57 Z2506 57),Z3581⟩⟩,⟨⟨⟨Z421,Z3868,Z421,Z421⟩,(R u96 Z1200 96),(R Z1875 u5 5),Z2840⟩,⟨⟨(R Z602 u5 5),(R (R Z4083 u50 50) u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1384,(R (R Z2059 u72 72) u112 112),(R Z3100 u122 122)⟩,⟨(R u1 Z811 1),Z1512,(R Z2326 u125 125),Z3351⟩,⟨Z1004,(R u1 Z1647 1),(R (R Z2694 u114 114) u115 115),Z3652⟩⟩,⟨⟨⟨Z463,Z4016,Z463,Z463⟩,(R u121 Z1251 121),(R u6 Z1912 6),Z2889⟩,⟨⟨(R u6 Z641 6),Z4118,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1411,(R u121 Z2100 121),(R (R Z3209 u122 122) u125 125)⟩,⟨Z873,Z1547,(R u48 Z2345 48),Z3424⟩,⟨(R Z1053 u69 69),Z1693,Z2733,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3724,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1067 6),(R (R Z1718 u2 2) u50 50),Z2745⟩,⟨⟨Z474,Z4023,Z474,Z474⟩,(R u121 Z1260 121),(R u6 Z1923 6),Z2898⟩,⟨⟨(R u6 Z650 6),(R (R Z4133 u50 50) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2124,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1555 u32 32),Z2362,Z3446⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3792,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1110,Z1773,Z2787⟩,⟨⟨Z528,Z4045,Z528,Z528⟩,(R Z1319 u122 122),(R u7 Z1965 7),(R u121 Z2937 121)⟩,⟨⟨(R u7 Z691 7),Z4164,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1457,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),(R Z3263 u125 125)⟩,⟨(R (R Z948 u67 67) u115 115),Z1579,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3563⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3839,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1156 71),Z1842,Z2814⟩,⟨⟨Z574,Z4066,Z574,Z574⟩,Z1369,Z2011,Z3083⟩,⟨Z739,Z1487,(R (R Z2300 u47 47) u61 61),Z3321⟩,⟨Z986,(R u96 Z1629 96),(R u51 Z2607 51),Z3595⟩⟩,⟨⟨⟨Z437,Z3877,Z437,Z437⟩,Z1216,Z1884,(R Z2854 u115 115)⟩,⟨⟨Z616,Z4089,Z616,Z616⟩,Z1395,(R u57 (R u43 Z2067 43) 57),Z3178⟩,⟨(R u65 Z830 65),(R u96 Z1518 96),(R u48 Z2331 48),Z3378⟩,⟨Z1031,(R u1 Z1656 1),Z2700,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3739,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),Z1730,(R Z2751 u125 125)⟩,⟨⟨(R u43 Z490 43),Z4029,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1275,(R u70 Z1938 70),Z2904⟩,⟨⟨(R u70 Z664 70),Z4139,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1420 96),(R Z2142 u58 58),Z3243⟩,⟨(R u51 Z902 51),(R u96 Z1564 96),Z2374,Z3473⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3811,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),Z1799,(R Z2800 u114 114)⟩,⟨⟨Z554,Z4049,Z554,Z554⟩,Z1328,(R u7 Z1977 7),(R u121 Z2944 121)⟩,⟨(R u7 Z703 7),Z1465,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3295⟩,⟨Z953,(R u96 Z1616 96),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3569⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3858,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1184 u8 8) u32 32),Z1848,Z2820⟩,⟨⟨Z578,Z4073,Z578,Z578⟩,Z1373,(R u48 Z2025 48),Z3087⟩,⟨(R u96 Z771 96),Z1499,Z2304,Z3328⟩,⟨Z995,(R u96 Z1634 96),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3610⟩⟩,⟨⟨⟨Z450,Z3881,Z450,Z450⟩,(R u57 Z1229 57),Z1892,Z2859⟩,⟨⟨Z625,Z4108,Z625,Z625⟩,Z1404,(R u57 (R u43 Z2076 43) 57),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z837 65),(R u96 Z1523 96),Z2336,Z3385⟩,⟨Z1037,(R u65 Z1675 65),(R Z2721 u61 61),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3760,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1093 70),(R (R Z1744 u66 66) u114 114),Z2761⟩,⟨⟨Z503,Z4033,Z503,Z503⟩,(R Z1294 u58 58),(R u70 Z1946 70),Z2909⟩,⟨⟨(R u70 Z673 70),(R (R Z4151 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1429,Z2158,Z3254⟩,⟨(R u51 Z911 51),(R u96 Z1569 96),(R Z2379 u112 112),Z3509⟩⟩,⟨⟨⟨Z368,Z3826,Z368,Z368⟩,(R u71 Z1142 71),Z1828,(R Z2805 u114 114)⟩,⟨⟨Z560,(R (R Z4056 u50 50) u114 114),Z560,Z560⟩,(R Z1345 u59 59),(R u71 Z1994 71),(R u121 Z3038 121)⟩,⟨(R u71 Z721 71),Z1475,Z2269,(R u96 Z3303 96)⟩,⟨(R Z976 u52 52),(R u96 Z1621 96),(R u57 (R u51 Z2502 51) 57),Z3575⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3862,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1194 96),Z1852,Z2834⟩,⟨⟨Z596,Z4078,Z596,Z596⟩,Z1378,Z2040,Z3097⟩,⟨(R u1 Z798 1),(R u96 Z1509 96),Z2317,Z3337⟩,⟨Z1001,(R u96 Z1638 96),Z2691,Z3633⟩⟩,⟨⟨⟨Z457,Z3885,Z457,Z457⟩,(R u57 Z1235 57),(R Z1903 u69 69),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z633,Z4112,Z633,Z633⟩,(R u96 Z1408 96),(R u57 Z2083 57),(R (R Z3205 u122 122) u125 125)⟩,⟨Z856,Z1534,(R u48 Z2341 48),Z3415⟩,⟨Z1045,(R u65 Z1682 65),Z2729,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3784,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1100 70),(R u43 Z1751 43),(R Z2776 u50 50)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4039,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1307,(R u70 Z1951 70),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z679 70),Z4160,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),(R Z2167 u122 122),(R Z3258 u125 125)⟩,⟨Z926,Z1573,(R (R Z2429 u107 107) u112 112),Z3521⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3830,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),Z1837,Z2810⟩,⟨⟨Z568,Z4061,Z568,Z568⟩,Z1354,(R u71 Z2002 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z729 71),(R Z1479 u125 125),Z2276,Z3317⟩,⟨Z981,(R u96 Z1625 96),(R u121 Z2531 121),Z3586⟩⟩,⟨⟨⟨Z424,Z3873,Z424,Z424⟩,Z1202,Z1879,Z2841⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,Z1385,(R (R Z2061 u72 72) u112 112),(R Z3101 u122 122)⟩,⟨Z814,Z1513,(R Z2327 u125 125),Z3372⟩,⟨Z1015,(R u1 Z1649 1),(R (R Z2695 u114 114) u115 115),Z3653⟩⟩,⟨⟨⟨Z466,Z4017,Z466,Z466⟩,(R u121 Z1252 121),(R u6 Z1915 6),Z2890⟩,⟨⟨(R u6 Z642 6),Z4119,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1412 96),(R u121 Z2107 121),(R Z3210 u122 122)⟩,⟨Z876,Z1549,Z2346,Z3425⟩,⟨(R Z1055 u69 69),Z1695,Z2736,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),Z1720,(R Z2747 u125 125)⟩,⟨⟨(R u43 Z478 43),(R (R Z4025 u50 50) u114 114),(R u43 Z478 43),(R u43 Z478 43)⟩,(R u121 Z1261 121),(R u6 Z1924 6),Z2901⟩,⟨⟨(R u6 Z651 6),Z4136,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1417,(R (R Z2138 u44 44) u58 58),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R (R Z897 u66 66) u114 114),(R u96 Z1561 96),Z2363,Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3801,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R (R (R Z1796 u67 67) u107 107) u115 115),Z2788⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,(R Z1320 u122 122),(R u7 Z1968 7),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z694 7),Z4165,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1459,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3291⟩,⟨(R (R Z949 u67 67) u115 115),Z1586,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3564⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3840,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,Z1845,(R u51 Z2817 51)⟩,⟨⟨Z575,Z4068,Z575,Z575⟩,Z1370,(R u48 Z2016 48),Z3084⟩,⟨(R u48 Z746 48),Z1488,(R Z2301 u61 61),Z3323⟩,⟨Z987,(R u96 Z1630 96),(R u51 Z2610 51),Z3596⟩⟩,⟨⟨⟨Z440,Z3878,Z440,Z440⟩,(R u57 Z1220 57),Z1886,(R Z2855 u115 115)⟩,⟨⟨Z618,Z4102,Z618,Z618⟩,(R Z1396 u32 32),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z832 65),(R u96 Z1519 96),(R u48 Z2332 48),Z3380⟩,⟨Z1032,(R u1 Z1659 1),Z2703,Z3665⟩⟩⟩,⟨⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u70 Z1086 70),(R Z1741 u66 66),(R Z2752 u125 125)⟩,⟨⟨(R u43 Z493 43),Z4030,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1291 u58 58),(R u70 Z1940 70),Z2906⟩,⟨⟨(R u70 Z667 70),(R (R Z4148 u50 50) u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R Z2143 u44 44) u58 58),Z3245⟩,⟨Z903,(R u96 Z1565 96),(R Z2376 u112 112),Z3483⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3816,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),Z1800,(R Z2801 u114 114)⟩,⟨⟨Z556,Z4051,Z556,Z556⟩,Z1334,(R u71 Z1988 71),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u71 Z714 71),Z1466,Z2263,(R u96 Z3297 96)⟩,⟨Z957,(R u96 Z1617 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3570⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3859,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,Z1849,Z2821⟩,⟨⟨Z579,Z4074,Z579,Z579⟩,Z1374,(R u48 Z2028 48),Z3088⟩,⟨(R u96 Z777 96),Z1500,Z2306,Z3331⟩,⟨Z998,(R u96 Z1635 96),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨Z451,Z3882,Z451,Z451⟩,(R u57 Z1231 57),Z1895,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4109,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,(R u57 (R u43 Z2078 43) 57),Z3198⟩,⟨Z840,Z1525,Z2337,Z3386⟩,⟨Z1039,(R u65 Z1676 65),(R Z2722 u61 61),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3761,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),(R (R Z1745 u66 66) u114 114),Z2762⟩,⟨⟨Z506,Z4034,Z506,Z506⟩,Z1298,(R u70 Z1947 70),Z2910⟩,⟨⟨(R u70 Z674 70),(R (R Z4152 u50 50) u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2161,Z3255⟩,⟨(R u51 Z913 51),(R u96 Z1570 96),(R Z2381 u112 112),Z3512⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3827,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),Z1831,Z2806⟩,⟨⟨Z563,Z4058,Z563,Z563⟩,(R Z1346 u59 59),(R u71 Z1997 71),(R (R Z3050 u107 107) u115 115)⟩,⟨(R u71 Z723 71),(R Z1476 u125 125),(R (R Z2271 u107 107) u112 112),(R u96 Z3305 96)⟩,⟨(R Z977 u52 52),(R u96 Z1622 96),(R u57 (R u51 Z2503 51) 57),Z3578⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3863,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1196,Z1869,Z2835⟩,⟨⟨Z599,Z4079,Z599,Z599⟩,Z1379,Z2043,Z3098⟩,⟨(R u1 Z802 1),(R u96 Z1510 96),(R Z2323 u125 125),Z3339⟩,⟨Z1002,(R u96 Z1639 96),Z2692,Z3635⟩⟩,⟨⟨⟨Z459,Z3886,Z459,Z459⟩,(R u121 Z1246 121),Z1905,Z2886⟩,⟨⟨(R u6 Z635 6),Z4114,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1409,(R u121 Z2096 121),(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z868 u2 2) u50 50),Z1545,(R u48 Z2342 48),Z3417⟩,⟨Z1048,(R u65 Z1685 65),Z2730,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3786,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u51 (R u43 Z1754 43) 51),Z2781⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R (R Z4041 u50 50) u114 114),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1312,Z1952,(R u57 Z2928 57)⟩,⟨⟨Z682,Z4161,Z682,Z682⟩,(R Z1453 u61 61),(R Z2168 u122 122),(R Z3259 u125 125)⟩,⟨Z929,Z1575,(R (R Z2430 u107 107) u112 112),Z3524⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3833,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),Z1839,(R u51 Z2811 51)⟩,⟨⟨Z569,Z4062,Z569,Z569⟩,Z1356,(R u71 Z2003 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z730 71),(R Z1480 u125 125),Z2283,Z3318⟩,⟨Z982,(R u96 Z1626 96),(R u121 Z2532 121),Z3589⟩⟩,⟨⟨⟨Z425,Z3874,Z425,Z425⟩,(R u96 Z1204 96),Z1880,Z2846⟩,⟨⟨Z610,Z4086,Z610,Z610⟩,Z1389,(R (R Z2062 u72 72) u112 112),(R Z3102 u122 122)⟩,⟨(R u65 Z821 65),Z1514,(R Z2328 u125 125),Z3373⟩,⟨Z1017,(R u1 Z1650 1),(R (R Z2696 u114 114) u115 115),Z3654⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4018,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1255 121),(R u6 Z1918 6),Z2892⟩,⟨⟨(R u6 Z644 6),Z4120,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1413 96),(R u121 Z2109 121),Z3211⟩,⟨Z882,Z1550,Z2348,Z3434⟩,⟨Z1057,Z1698,Z2738,Z3719⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447209 ok2447209)
