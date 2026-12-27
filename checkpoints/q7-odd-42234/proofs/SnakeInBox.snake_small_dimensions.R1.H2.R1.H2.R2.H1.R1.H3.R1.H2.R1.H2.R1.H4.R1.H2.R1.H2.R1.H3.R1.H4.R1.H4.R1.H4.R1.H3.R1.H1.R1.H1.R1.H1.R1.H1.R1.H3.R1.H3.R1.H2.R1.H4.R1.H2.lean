import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2466049 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203773386943) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (lf 140200551866527) (lf 1135030266031145164)) (node (node (lf 385055) (lf 3260715) (lf 385055) (lf 385055)) (lf 8560118009301034123428) (lf 927851487757353094) (lf 141302345441441)) (node (node (lf 2080579607) (lf 12080685108) (lf 2080579607) (lf 2080579607)) (lf 16040452263) (lf 6376005711) (lf 136905372803241)) (node (node (lf 4093878299) (lf 12483436602) (lf 4093878299) (lf 4093878299)) (lf 34638576115739) (lf 52232641470535) (lf 1144046262788374734))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 136352864600136) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (lf 102815948431523) (lf 128107668906183) (lf 6778560549)) (node (node (lf 18143619768341) (lf 15704563818) (lf 18143619768341) (lf 18143619768341)) (lf 1080961229026295952) (lf 16040714439) (lf 131407411765419)) (node (node (lf 2214846487) (lf 16107315312) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 123709622509769) (lf 141303419314353))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 131955757547606) (lf 3154452519) (lf 3154452519)) (lf 55531042054213) (lf 140202833862871)) (node (node (lf 3025491222364862709779) (lf 3277139) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288703013) (lf 58829979607107) (lf 60480119652390)) (node (node (lf 101715631349897) (lf 12080701492) (lf 101715631349897) (lf 101715631349897)) (lf 32988905898004) (lf 132505178595529) (lf 7584129101)) (node (node (lf 14966579355) (lf 128653061865496) (lf 14966579355) (lf 14966579355)) (lf 68723570810909) (lf 9150593986187843240088) (lf 17047683286))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 468400752277372964) (lf 139653010145376) (lf 468400752277372964) (lf 468400752277372964)) (lf 8412670172895966150788) (lf 6510329936)) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228259887) (lf 1679437) (lf 62129454227529)) (node (node (lf 102815008792731) (lf 15704580202) (lf 102815008792731) (lf 102815008792731)) (lf 3355754518) (lf 5839151123) (lf 69826572574767)) (node (node (lf 123705863954585) (lf 138549740404776) (lf 123705863954585) (lf 123705863954585)) (lf 4228341807) (lf 15101288661) (lf 2089087)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304359002337) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 128655343566906) (lf 29139809902627) (lf 29139809902627)) (lf 139650795946142) (lf 1135026967093543068)) (node (node (lf 1302673) (lf 3244337) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 1646665) (lf 7181475939)) (node (node (lf 5838659603) (lf 13422862408) (lf 5838659603) (lf 5838659603)) (lf 3288719401) (lf 7449731147) (lf 1117024664621449384)) (node (node (lf 270233571774644244) (lf 14228267092) (lf 270233571774644244) (lf 270233571774644244)) (lf 279256166205636634) (lf 51682885648454) (lf 1144045712696787118))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 1319057) (lf 3162443) (lf 1319057) (lf 1319057)) (lf 129204361715875) (lf 128106595131529) (lf 15571132580)) (node (node (lf 17593863946260) (lf 16644087928) (lf 17593863946260) (lf 17593863946260)) (lf 3557187603) (lf 53331750412365) (lf 15772237994)) (node (node (lf 4228112411) (lf 16912621692) (lf 4228112411) (lf 4228112411)) (lf 4094124061) (lf 123709622493385) (lf 1153054011731804336))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 319523) (lf 123159932829786) (lf 319523) (lf 319523)) (lf 97926681115943859833552900) (lf 122610245099727)) (node (node (lf 84672462880915) (lf 3318163) (lf 84672462880915) (lf 84672462880915)) (lf 368677) (lf 113813212455107) (lf 1908841)) (node (node (lf 7969822190145161576596) (lf 13422878792) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442524836) (lf 132506252353741) (lf 8389435469)) (node (node (lf 8191210140627843104918) (lf 139648178307096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021045) (lf 1794139) (lf 17249018041))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 138553766936676) (lf 128104447402149) (lf 128104447402149)) (lf 4899528771) (lf 6510215200)) (node (node (lf 99516339626131) (lf 1105925) (lf 99516339626131) (lf 99516339626131)) (lf 7449468971) (lf 5436448837) (lf 57731139051561)) (node (node (lf 120409073885339) (lf 16644104312) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 1744981) (lf 69826438324303)) (node (node (lf 1008894837821472912) (lf 116560312827956) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 516127) (lf 14698586317) (lf 8523595838)))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 53332690034767)) (node (node (lf 1433735) (lf 3195197) (lf 1433735) (lf 1433735)) (lf 58827831894059) (lf 44535120437257) (lf 811075)) (node (node (lf 118207768879251) (lf 14362386518) (lf 118207768879251) (lf 118207768879251)) (lf 7583703081) (lf 14027448523) (lf 1925227)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 423386199232135190) (lf 62129856716849))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 131955623329876) (lf 125906229502117) (lf 125906229502117)) (lf 111063963566275) (lf 105785658228184424664121374)) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 127558718357668)) (node (node (lf 88520954929301) (lf 17046741118) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 62127843418185) (lf 7584178253)) (node (node (lf 6375858207) (lf 98966247473176) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 119311307448473) (lf 1153054011328954544))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92370185240710) (lf 136354072559706) (lf 92370185240710) (lf 92370185240710)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 46731190509587) (lf 3244397) (lf 46731190509587) (lf 46731190509587)) (lf 12684992683) (lf 120410416439491) (lf 7047258153)) (node (node (lf 1269787) (lf 14362402902) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 8855446076609906966672) (lf 13429788190295175299116)) (node (node (lf 53328528793625) (lf 116559507521576) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971869) (lf 51683154018330) (lf 141303956185273))) (node (node (node (lf 1417373) (lf 3244321) (lf 1417373) (lf 1417373)) (node (lf 128104984289445) (lf 138554169589866) (lf 128104984289445) (lf 128104984289445)) (lf 5302181955) (lf 123710025179345)) (node (node (lf 117110136316053) (lf 1187845) (lf 117110136316053) (lf 117110136316053)) (lf 11879702699) (lf 13758980293) (lf 66527500509225)) (node (node (lf 120409073868947) (lf 17046757502) (lf 120409073868947) (lf 120409073868947)) (lf 136351858458792) (lf 46734747664404) (lf 110621361578709332567638062)) (node (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 16980336797) (lf 17249067231)))) (node (node (node (node (lf 1597587) (lf 1157564759124410592) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 123158724870216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4026925088) (lf 69825498701911)) (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (lf 10994736881380318609451) (lf 468418346611163144) (lf 1876069)) (node (node (lf 963853893275631750) (lf 15033475168) (lf 963853893275631750) (lf 963853893275631750)) (lf 132503030849705) (lf 13893198023) (lf 7181459499)) (node (node (lf 1286293) (lf 15302008932) (lf 1286293) (lf 1286293)) (lf 104466222637226) (lf 999917878962077846) (lf 132507192074449))) (node (node (node (lf 581639) (lf 3260681) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 119861129461846) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3260753) (lf 1812127763) (lf 1812127763)) (lf 3288703019) (lf 1663051) (lf 7449894951)) (node (node (lf 101715631349909) (lf 10201653272) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 101553901283135817486237712) (lf 7181475885)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 4094074909) (lf 136904298930329) (lf 6577340466))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 26940786663461) (lf 128657893703776) (lf 26940786663461) (lf 26940786663461)) (lf 125908377215173) (lf 9371954918370892693662)) (node (node (lf 46732801155093) (lf 3244399) (lf 46732801155093) (lf 46732801155093)) (lf 846773498580123812) (lf 981897982156300482) (lf 8121032777)) (node (node (lf 10404224882845128286226) (lf 15033491552) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228177943) (lf 5704933443) (lf 8523751535)) (node (node (lf 6509830173) (lf 125355600674856) (lf 6509830173) (lf 6509830173)) (lf 1135011022429847708) (lf 14967070875) (lf 2072701))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 128105521225897) (lf 139654083887216) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 17248821465)) (node (node (lf 7822230220957683957892) (lf 10201636888) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 1679557) (lf 136904835899593)) (node (node (lf 981886983818403986) (lf 11275477032) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638710399027) (lf 14564368533) (lf 140203907735759)) (node (node (lf 3422871587) (lf 138550545711156) (lf 3422871587) (lf 3422871587)) (lf 69823216705567) (lf 16980385997) (lf 141304358756543))))) (node (node (node (node (node (lf 286739) (lf 1153061708313116862) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (lf 105015844126878) (lf 1008926177527169180)) (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (lf 8560081976655523119240) (lf 963880284776317062) (lf 141302345375905)) (node (node (lf 47830836387863) (lf 12482723845) (lf 47830836387863) (lf 47830836387863)) (lf 16040583343) (lf 7449747535) (lf 132506789159081)) (node (node (lf 2214830101) (lf 13422362641) (lf 2214830101) (lf 2214830101)) (lf 34638576050203) (lf 52232641470487) (lf 1144046262788374702))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 138551887888456) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (lf 129204227498147) (lf 128107132035269) (lf 468429893160960036)) (node (node (lf 13745439023113) (lf 16107044869) (lf 13745439023113) (lf 13745439023113)) (lf 434227) (lf 16040845519) (lf 15973834954)) (node (node (lf 4228128799) (lf 16643981329) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 136904298930391) (lf 132506789224625))) (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 335911) (lf 136353804124246) (lf 335911) (lf 335911)) (lf 55531042086981) (lf 123710025162911)) (node (node (lf 10134659219) (lf 3342675) (lf 10134659219) (lf 10134659219)) (lf 4094042157) (lf 12175256455500821782594) (lf 57181181886502)) (node (node (lf 119309428007049) (lf 12482723847) (lf 119309428007049) (lf 119309428007049)) (lf 103916265447589) (lf 132506252353743) (lf 7584129069)) (node (node (lf 12819095703) (lf 131951596797976) (lf 12819095703) (lf 12819095703)) (lf 95509714816837451367415836) (lf 9150562459341049888920) (lf 2039929))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 468396903785332744) (lf 128658162139236) (lf 468396903785332744) (lf 468396903785332744)) (lf 8412670172896167501956) (lf 6510329888)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 5436448843) (lf 62129454227497)) (node (node (lf 120407194837147) (lf 16107044871) (lf 120407194837147) (lf 120407194837147)) (lf 4161060886) (lf 6107586627) (lf 8523735147)) (node (node (lf 123705863938201) (lf 139649252048936) (lf 123705863938201) (lf 123705863938201)) (lf 4228341791) (lf 15101288653) (lf 69826438225983)))) (node (node (node (node (lf 1204357) (lf 141304358969569) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 131953878499386) (lf 55528088969251) (lf 55528088969251)) (lf 4228358193) (lf 1135030265628426396)) (node (node (lf 1433745) (lf 3260721) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 44535120453701) (lf 6778806339)) (node (node (lf 5838725143) (lf 14227767301) (lf 5838725143) (lf 5838725143)) (lf 7583703087) (lf 6375989319) (lf 1080992018976014504)) (node (node (lf 10805813403) (lf 14362001425) (lf 10805813403) (lf 10805813403)) (lf 279256166205571098) (lf 51682885648406) (lf 1974385))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 123159530176596) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 1450129) (lf 3195211) (lf 1450129) (lf 1450129)) (lf 129205167055019) (lf 119311039013001) (lf 127558718357668)) (node (node (lf 13745371906056) (lf 16912449541) (lf 13745371906056) (lf 13745371906056)) (lf 483379) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 6375596059) (lf 17046683665) (lf 6375596059) (lf 6375596059)) (lf 8389107771) (lf 136904298930389) (lf 1085498367650955440))) (node (node (node (lf 79791760605864921497911300) (lf 3244303) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 385063) (lf 125358956118106) (lf 385063) (lf 385063)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (lf 499757) (lf 129206509478091) (lf 7584161893)) (node (node (lf 7969822186296669536392) (lf 14227767303) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524820) (lf 132506252353737) (lf 8389435437)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 139100906021037) (lf 52232909905947) (lf 16712016089))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 139653278580836) (lf 101716168335497) (lf 101716168335497)) (lf 47834058006599) (lf 15101321433)) (node (node (lf 117110136283283) (lf 1089543) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 663629) (lf 66528037642313)) (node (node (lf 102815008776339) (lf 16912449543) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 1008894837687255184) (lf 117659824472116) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1040447) (lf 16980336853) (lf 69826371108926)))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 4161241136) (lf 69825498701915)) (node (node (lf 1695879) (lf 3277117) (lf 1695879) (lf 1695879)) (lf 58827831861283) (lf 468418346611163204) (lf 811043)) (node (node (lf 118208171548823) (lf 14630469637) (lf 118208171548823) (lf 118208171548823)) (lf 91882494582086001678942224) (lf 14027448519) (lf 7449960547)) (node (node (lf 12684894365) (lf 15033171985) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 14564384967) (lf 7583965233))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 136353669906516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 105785658228184424395685918)) (node (node (lf 1812111379) (lf 3178833) (lf 1812111379) (lf 1812111379)) (lf 1053944579064430763) (lf 8560262138234951729288) (lf 7449944103)) (node (node (lf 101715094462613) (lf 1187847) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 62128917192781) (lf 7584178221)) (node (node (lf 3468267126628559306774) (lf 102264782405656) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 68723570860077) (lf 136903762026649) (lf 811091))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95668787273862) (lf 138553095848026) (lf 95668787273862) (lf 95668787273862)) (lf 125908377182403) (lf 9371954918371161194702)) (node (node (lf 46732801122323) (lf 3309933) (lf 46732801122323) (lf 46732801122323)) (lf 11879686309) (lf 129206509461699) (lf 8121098345)) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (lf 4228276263) (lf 8855446076609772716176) (lf 1957999)) (node (node (lf 6509830175) (lf 117659019165736) (lf 6509830175) (lf 6509830175)) (lf 851282596235411612) (lf 50033282596890) (lf 141303956054201))) (node (node (node (lf 1679517) (lf 3277089) (lf 1679517) (lf 1679517)) (node (lf 101716168319113) (lf 139653681234026) (lf 101716168319113) (lf 101716168319113)) (lf 5839052867) (lf 123710025113761)) (node (node (lf 117110136348821) (lf 1089553) (lf 117110136348821) (lf 117110136348821)) (lf 11879702695) (lf 1679563) (lf 136905372803301)) (node (node (lf 837756402579759250) (lf 10200743953) (lf 837756402579759250) (lf 837756402579759250)) (lf 136351858458776) (lf 46734747664404) (lf 140203907735787)) (node (node (lf 3422855203) (lf 128654940913716) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 15101239501) (lf 17249067199)))) (node (node (node (node (lf 1597603) (lf 1157564759124345056) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 125357748158536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 53332690001951)) (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (lf 96218878664867) (lf 468418346611146760) (lf 6778806341)) (node (node (lf 963857191877664902) (lf 15301640197) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030833321) (lf 14966972619) (lf 61030076801099)) (node (node (lf 1548445) (lf 15704342545) (lf 1548445) (lf 1548445)) (lf 104466222637210) (lf 123709622509781) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 123159664394326) (lf 2751782947) (lf 2751782947)) (lf 55531042021443) (lf 140202833862875)) (node (node (lf 3422740499) (lf 3342673) (lf 3422740499) (lf 3422740499)) (lf 3020251173) (lf 50033081294923) (lf 6644359207)) (node (node (lf 101715094446217) (lf 11274616839) (lf 101715094446217) (lf 101715094446217)) (lf 32988906012708) (lf 101553901350691461298487312) (lf 8389484621)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 8389107765) (lf 136903761928345) (lf 2089209))) (node (node (node (lf 368645) (lf 3326229) (lf 368645) (lf 368645)) (node (lf 26940786663433) (lf 131956428636256) (lf 26940786663433) (lf 26940786663433)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 1053955576194228418) (lf 8121032745)) (node (node (lf 10404368998033204142098) (lf 15301640199) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34088216215574) (lf 5704933395) (lf 7584211023)) (node (node (lf 6509830169) (lf 128654135607336) (lf 6509830169) (lf 6509830169)) (lf 1135011022027194524) (lf 14698504347) (lf 1024060))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 128104984289417) (lf 138555109113976) (lf 128104984289417) (lf 128104984289417)) (lf 118210990497987) (lf 15101272225)) (node (node (lf 7822230220957885309060) (lf 11274616837) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 1695823) (lf 136904835899561)) (node (node (lf 1286173) (lf 12080021521) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 14295802005) (lf 140203907735727)) (node (node (lf 6644097059) (lf 139650057355316) (lf 6644097059) (lf 6644097059)) (lf 8523341871) (lf 16980385949) (lf 17114718431))))) (node (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 123157785346106) (lf 93469629776035) (lf 93469629776035)) (lf 139650796044462) (lf 1135030266031145116)) (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (lf 8560118005452542083208) (lf 963883583378350214) (lf 9445746397715736690848)) (node (node (lf 5838675991) (lf 12483338298) (lf 5838675991) (lf 5838675991)) (lf 8781505959783715651750) (lf 5302214727) (lf 136904835670185)) (node (node (lf 4093911069) (lf 13422960712) (lf 4093911069) (lf 4093911069)) (lf 2287666513556575436826) (lf 47834326425623) (lf 1080995317913600174))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 139651399532616) (lf 99517413499043) (lf 99517413499043)) (lf 5570617411) (lf 52232909938719)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (lf 129205167038635) (lf 114912455598217) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 16107217008) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 8781650092566125297862) (lf 15973834922)) (node (node (lf 6375612447) (lf 16644186232) (lf 6375612447) (lf 6375612447)) (lf 4094124085) (lf 123709622509721) (lf 141303419117745))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154436131) (lf 138552827412566) (lf 3154436131) (lf 3154436131)) (lf 97926090784102505085681668) (lf 140202833862863)) (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (lf 401453) (lf 12175328513094859710530) (lf 60480119423014)) (node (node (lf 6789122479188201341064) (lf 12483354682) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973625493) (lf 123709085556937) (lf 8389533773)) (node (node (lf 14966579351) (lf 136349643374616) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 9150593986187843141784) (lf 17249018089))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 468400752277372936) (lf 131956697071716) (lf 468400752277372936) (lf 468400752277372936)) (lf 1630279) (lf 53332622835744)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 5167996997) (lf 66527500738633)) (node (node (lf 102814874558611) (lf 16107233392) (lf 102814874558611) (lf 102814874558611)) (lf 34088216215574) (lf 6107586579) (lf 7449960527)) (node (node (lf 725166411895472272) (lf 102266661453876) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341883) (lf 16980386011) (lf 8523726942)))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 136351925076026) (lf 29140078338083) (lf 29140078338083)) (lf 4228358177) (lf 1826911)) (node (node (lf 1695889) (lf 3309873) (lf 1695889) (lf 1695889)) (lf 25841543503907) (lf 40136939708425) (lf 6778806307)) (node (node (lf 84023517438318590189256710) (lf 14228168788) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3288703017) (lf 7449731143) (lf 1117020815994978472)) (node (node (lf 10537361557) (lf 14362484822) (lf 10537361557) (lf 10537361557)) (lf 270248416591036442) (lf 47834259308566) (lf 7584211025))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 125358553464916) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 1712273) (lf 3244363) (lf 1712273) (lf 1712273)) (lf 129205167022243) (lf 8560262142083443769540) (lf 127558718357668)) (node (node (lf 17593863946248) (lf 16912523388) (lf 17593863946248) (lf 17593863946248)) (lf 417827) (lf 62128917192783) (lf 7584178277)) (node (node (lf 4228112407) (lf 17046839422) (lf 4228112407) (lf 4228112407)) (lf 33539064504365) (lf 123709622493337) (lf 1153054011731607728))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 128657491050586) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 29138736029715) (lf 3178861) (lf 29138736029715) (lf 29138736029715)) (lf 11879686315) (lf 129206375243971) (lf 8121032805)) (node (node (lf 7969822190145161576584) (lf 14228185172) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 8265082710607389065360) (lf 13429734147099646853164)) (node (node (lf 2214846493) (lf 102265856147496) (lf 2214846493) (lf 2214846493)) (lf 139100906021021) (lf 51683154083914) (lf 16712016057))) (node (node (node (lf 1286277) (lf 3178785) (lf 1286277) (lf 1286277)) (node (lf 101716705222821) (lf 131957099724906) (lf 101716705222821) (lf 101716705222821)) (lf 5302198343) (lf 15101321425)) (node (node (lf 99516339658901) (lf 1106053) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 630853) (lf 66528037642281)) (node (node (lf 120407194820755) (lf 16912539772) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 5704925252) (lf 8523735119)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 8523341871) (lf 14698586269) (lf 69826371108926)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 117661166649416) (lf 55528894308389) (lf 55528894308389)) (lf 4161241120) (lf 53332690034719)) (node (node (lf 1433759) (lf 3309885) (lf 1433759) (lf 1433759)) (lf 10994520702001000833058) (lf 360328107062231048) (lf 7181459523)) (node (node (lf 118208171532435) (lf 14630821978) (lf 118208171532435) (lf 118208171532435)) (lf 97318524526761) (lf 14966989007) (lf 7449960491)) (node (node (lf 1319069) (lf 15033573472) (lf 1319069) (lf 1319069)) (lf 103916399583387) (lf 14967038103) (lf 508967238012370992))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 138552693194836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 105785658223678075989245982)) (node (node (lf 3422724115) (lf 3211601) (lf 3422724115) (lf 3422724115)) (lf 1053944579064422562) (lf 8560262142083443769480) (lf 7047012391)) (node (node (lf 101715631349911) (lf 1105937) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 62128917192777) (lf 8389484645)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 68723570860061) (lf 136904298930377) (lf 811059))) (node (node (node (lf 237585) (lf 3195157) (lf 237585) (lf 237585)) (node (lf 95668720124038) (lf 139652607492186) (lf 95668720124038) (lf 95668720124038)) (lf 117111747322053) (lf 8265145767599913156766)) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (lf 12685025453) (lf 129207314800843) (lf 7584161865)) (node (node (lf 50031738740763) (lf 14630838362) (lf 50031738740763) (lf 50031738740763)) (lf 4228276247) (lf 5839167571) (lf 7584211051)) (node (node (lf 2214830105) (lf 119858042454056) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913260) (lf 423388398255423514) (lf 136904835801273))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 128105521160357) (lf 136355548954736) (lf 128105521160357) (lf 128105521160357)) (lf 5839118407) (lf 141302345490593)) (node (node (lf 6641530511650192507012) (lf 1187973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819243183) (lf 14027432133) (lf 132506789388489)) (node (node (lf 981871590655615122) (lf 10201735192) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 5704810516) (lf 132507192090831)) (node (node (lf 6644080675) (lf 131953475846196) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 16980386005) (lf 141304358887647)))) (node (node (node (node (lf 873787397950718084) (lf 1157564758855909600) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 128656283091016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4765294659) (lf 69825498701903)) (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (lf 102816082665643) (lf 128106595147973) (lf 55531981545509)) (node (node (lf 963857191810515078) (lf 15301910628) (lf 963857191810515078) (lf 963857191810515078)) (lf 797232803100295312) (lf 16040714443) (lf 61030076801067)) (node (node (lf 1302559) (lf 15704662122) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 119311441764553) (lf 141303419363537))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 125358687682646) (lf 2751782947) (lf 2751782947)) (lf 46734412161093) (lf 123710025195679)) (node (node (lf 5570224147) (lf 3195219) (lf 5570224147) (lf 5570224147)) (lf 4094009387) (lf 58829979623499) (lf 7449665575)) (node (node (lf 119307280490633) (lf 11275395112) (lf 119307280490633) (lf 119307280490633)) (lf 32988906012692) (lf 132505178595533) (lf 8389484589)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 9150593986187843240136) (lf 2040023))) (node (node (node (lf 630789) (lf 3162391) (lf 630789) (lf 630789)) (node (lf 57727649128487) (lf 136354475212896) (lf 57727649128487) (lf 57727649128487)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719403) (lf 1053962173398221003) (lf 7047028777)) (node (node (lf 10404369013426501156891) (lf 15301927012) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4161159206) (lf 6107619411) (lf 7584210991)) (node (node (lf 87046200935750735069642768) (lf 131952670539816) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 122610245001371) (lf 17249050813))) (node (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 128105521160329) (lf 139654620758136) (lf 128105521160329) (lf 128105521160329)) (lf 118211393167559) (lf 15101206689)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 5436465227) (lf 128108474212521)) (node (node (lf 2214830107) (lf 12080783412) (lf 2214830107) (lf 2214830107)) (lf 34638710399003) (lf 118761551593620) (lf 140203773485263)) (node (node (lf 3615787041520735256611) (lf 109963645616186) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 8523341855) (lf 16980287693) (lf 17114718399))))) (node (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 125356808634426) (lf 1351717) (lf 1351717)) (lf 139650796044446) (lf 1135030266031079580)) (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118009301034123400) (lf 963883583311200390) (lf 827491)) (node (node (lf 47830836371475) (lf 13422362629) (lf 47830836371475) (lf 47830836371475)) (lf 1450033) (lf 6375989323) (lf 1117024664621449416)) (node (node (lf 4093878293) (lf 14227767313) (lf 4093878293) (lf 4093878293)) (lf 279256166205636650) (lf 52232641372183) (lf 1144046262788145326))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 117661971955796) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 69825364451407)) (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (lf 102816082649251) (lf 128107668906181) (lf 15571132612)) (node (node (lf 18143619751945) (lf 16643981317) (lf 18143619751945) (lf 18143619751945)) (lf 3557187619) (lf 1712209) (lf 130857655943338)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 119311441666201) (lf 1153054011731804368))) (node (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154436131) (lf 139652339056726) (lf 3154436131) (lf 3154436131)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 10403111059) (lf 3277151) (lf 10403111059) (lf 10403111059)) (lf 4094009381) (lf 12175328519692063703115) (lf 60479716769830)) (node (node (lf 7969714099905612644488) (lf 13422362631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996881045) (lf 132505178579145) (lf 8389533741)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 9150593986187708924056) (lf 17249018073))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 468400752277356552) (lf 136354743648356) (lf 468400752277356552) (lf 468400752277356552)) (lf 47833655337027) (lf 53332622835744)) (node (node (lf 117108257235091) (lf 57349) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 630859) (lf 66527500738601)) (node (node (lf 120407060603027) (lf 16643981319) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 102157552558725185994768402) (lf 7449960495)) (node (node (lf 1008894837821505680) (lf 109963242962996) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 516143) (lf 15101288605) (lf 8523726910)))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 138550948364346) (lf 55528894275619) (lf 55528894275619)) (lf 4228259873) (lf 53332690034775)) (node (node (lf 1302663) (lf 3178813) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 44535120453641) (lf 876643)) (node (node (lf 87421443301523) (lf 14362001413) (lf 87421443301523) (lf 87421443301523)) (lf 7583703085) (lf 7449862223) (lf 1117024664621220008)) (node (node (lf 1286299) (lf 14630469649) (lf 1286299) (lf 1286299)) (lf 279255615845777434) (lf 51682885550102) (lf 7584210993))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 128657088397396) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 1204243) (lf 3260747) (lf 1204243) (lf 1204243)) (lf 837765199746654370) (lf 7969930299079227113608) (lf 15369535652)) (node (node (lf 17593863929864) (lf 17046683653) (lf 17593863929864) (lf 17593863929864)) (lf 417811) (lf 53331750395977) (lf 8389533803)) (node (node (lf 6375596055) (lf 92369177608216) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 136903762026697) (lf 9445818464106941382832))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 131956025983066) (lf 783718705347707014) (lf 783718705347707014)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 46730922074131) (lf 3195245) (lf 46730922074131) (lf 46730922074131)) (lf 11611234469) (lf 129207314784459) (lf 7047258185)) (node (node (lf 7969822190145161560200) (lf 14362001415) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366241058964) (lf 8855378520966094717072) (lf 13429788193594112835628)) (node (node (lf 2214846489) (lf 109962437656616) (lf 2214846489) (lf 2214846489)) (lf 139100905971885) (lf 51683154083866) (lf 16711884985))) (node (node (node (lf 1417349) (lf 3211553) (lf 1417349) (lf 1417349)) (node (lf 97318121808009) (lf 136355146301546) (lf 97318121808009) (lf 97318121808009)) (lf 5839069255) (lf 17248821471)) (node (node (lf 117108525703317) (lf 139269) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 14027432139) (lf 62129453998121)) (node (node (lf 120409073901723) (lf 17046683655) (lf 120409073901723) (lf 120409073901723)) (lf 101716906541208) (lf 5704925204) (lf 8523735087)) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (lf 8523341855) (lf 16980336845) (lf 17249067247)))) (node (node (node (node (lf 1335443) (lf 1157564759124410608) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 119860189937736) (lf 55528894341157) (lf 55528894341157)) (lf 4161142816) (lf 53332690001999)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (lf 10994736874783114616866) (lf 468414498119122952) (lf 7181459491)) (node (node (lf 711652314142883974) (lf 15033171973) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849709) (lf 16040730831) (lf 7181459531)) (node (node (lf 12684861589) (lf 15301640209) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 14430036119) (lf 141303419363561))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 139652204838996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 5570207763) (lf 3244369) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 8560262142083443753096) (lf 7449894983)) (node (node (lf 101715094462601) (lf 1187975) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834773) (lf 101553310987325458780586000) (lf 7181475917)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 4094074925) (lf 123709622395033) (lf 679987))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 125907840344261) (lf 9371954918371161194654)) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (lf 12684992677) (lf 129207314768067) (lf 7584161833)) (node (node (lf 50031738707987) (lf 15033171975) (lf 50031738707987) (lf 50031738707987)) (lf 3422871575) (lf 6107603027) (lf 69826572574827)) (node (node (lf 53328528777241) (lf 123156577386536) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429913244) (lf 14967070923) (lf 1153058409375531192))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222793) (lf 138554572243056) (lf 101716705222793) (lf 101716705222793)) (lf 98530627489893313900199942) (lf 15101272273)) (node (node (lf 7822122132367603810436) (lf 10200743941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040468655) (lf 1712333) (lf 132506789388457)) (node (node (lf 981886983952629915) (lf 11274616849) (lf 981886983952629915) (lf 981886983952629915)) (lf 1531963) (lf 14564368581) (lf 132507192090799)) (node (node (lf 2886000675) (lf 136351522422836) (lf 2886000675) (lf 2886000675)) (lf 69823216705583) (lf 15101239453) (lf 141304358887615)))) (node (node (node (node (lf 1089541) (lf 1157563659344281824) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 131954818023496) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 69825498701855)) (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (lf 129204361732267) (lf 110514274869385) (lf 7047258181)) (node (node (lf 1253401) (lf 15704342533) (lf 1253401) (lf 1253401)) (lf 1080961229026328720) (lf 14966972615) (lf 495454789460115498)) (node (node (lf 2214846491) (lf 16107044881) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 119311441764505) (lf 141303419314385))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 128657222615126) (lf 3154452519) (lf 3154452519)) (lf 55530505183301) (lf 123710025162959)) (node (node (lf 3422773267) (lf 3227987) (lf 3422773267) (lf 3422773267)) (lf 368683) (lf 58829979639883) (lf 60480119652422)) (node (node (lf 119309428007061) (lf 12080021511) (lf 119309428007061) (lf 119309428007061)) (lf 29140413874196) (lf 123709085573321) (lf 8389533797)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 8265118743802991411352) (lf 2089175))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 26940786647049) (lf 138553498501216) (lf 26940786647049) (lf 26940786647049)) (lf 8412634141899923931268) (lf 53332689952801)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719399) (lf 1053962173263995074) (lf 66528037642341)) (node (node (lf 10404369013426366930962) (lf 15704342535) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4161159190) (lf 5839151171) (lf 69826572574799)) (node (node (lf 123705863954589) (lf 136350717116456) (lf 123705863954589) (lf 123705863954589)) (lf 516155) (lf 122060489179290) (lf 17181941948))) (node (node (node (lf 385031) (lf 3244331) (lf 385031) (lf 385031)) (node (lf 6789194545579406164104) (lf 139654889193596) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 118211393151171) (lf 17248821409)) (node (node (lf 1677910035) (lf 12080021509) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 5436465223) (lf 136905372803273)) (node (node (lf 1946378261) (lf 12482723857) (lf 1946378261) (lf 1946378261)) (lf 33539064487963) (lf 1761367) (lf 140203773485231)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 140200551866543) (lf 16980287645) (lf 17114587327))))))
set_option maxRecDepth 524288 in
private def p2466049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183449988f1013a24dc47a897d06462b4c2c585890ada2fd407e80b10216107423a80cb153603241ae801d03da0024412882710922b22569c55515a61622614c3a50711309e2328588984b15545d14c0f90761ce4032466b931226342aa860d0152029c3358c0f17ea032c0a38c18984726244c68c0f0c1a265405480a7182225d40a38c2181962fd260fc3a30fb530761218c1b87d60d7260ccbf912e9305e1218c1586220992609cb6f067930460ed8662981f262430680fd131a30362aa858a98171a9c4cc4c098aaa2fe2603c72d133130163b987ac980715542b64c018a6a2ffe307866097fb1d4c35f4bfb8eae1f925fcc1050b152fde3728ade97eb15542b74bf389b6177a5f8c3e5162d2fbe40387de97db02b405583e50fce10543a981db0f5a204c4ca4beb8ec61afa5f4c6190fc92f9e23786c297cb1d8c3604be387be2f861ae825908252f7e078834e97bb10dc233849697b7157c5554bd9820a2f5e1ef835e97ab1a842b64bd386661ee25e8c2430d852f3e2ac855b15492e160ed8b84979b24cc478809d019e035c5524bcb86561ee25e4c8e510492f1e0ed84189573209c21d8ab8978b0764559cab3010d2f0e232858c978304142c64bbf858e0b0420c4bbd86460d7a5ddc71f09ce130a5dcc76316e12ede0e983e9082d2ed606a833c97671efc4c64b1f81b22c7a5d8c1db0ccd2ebe1d28414975b0c941d2833a975720ec0324ba9815a02ac3d84ba78aaa2e825d2c3291557208c5554ba388de16225d0c0d90add2e7e1dd87da973b036419e48a991c622a21ebc42d09e211821eac3d700e20f525cdc5490f612e6627a86a6972f13cc26c4b9589f211725c9c4f908c12e4605480ad131a26542d18684971f1ab448e4b8d808a04ba5c5c6cf0da2273a55ac5f115692e262db8684970f08a400e4b8587be10525c1c60d16bd2e063d88b7f85ee1e9a5bec2230d512dee126828496f3183c3314b7784521aa25bac3f516612d265a4891e96e70b5c03b4b7187d61f9a5b7c3a30fbd2b8e4938ae316db2c6447f4b6b8c322d7a5b4c31107d6104a5afc3eb0fd12b8e5af805b11ee0dac5b48ae316b12da62d98b599652242a571c8f1003e03c4571834b168f0b5c1a6405b820a016a5a0cb03123522464728890962b0f3c3ef4b0d8d1e1b4c585c46f0d7d016e58c805a91df08bc586482d8a022d0202ec6af0af60d3a02dc0fd0202016c48787bf125e0fac487805d11de009c0118021162a211c4268823105a22cc46387e70fd204bc3ac876d0c1a072c0ed89230c5e245c29d8aeb1216166c2cc868508ca152c5a348c591c6231202dc05b11fd2a1e01380210dd62d62473c027004615d202dcb69020203f402d892b0046008409781db122e2024409892f124621461f58b0680b7243c0138023004204bc0ed891700b6166c485857115d61edc42887bf125d214647788e707d61f9c3f4835d0a1e18bc176883191961256043883110a1016e0108023124e04bc0ed89170fb2243c02e805b11de009c3df892f102e0fac3c58b0b0fd21834287859908ca2c543b18847109a208c41688b3119a231c29d862f092a2bac483890b150e2c0c3a64b69820a2d7a5b3c5350ccd2d962ae860f0b9d2d8e0b885de96c3076c0974b5f8f7a243a5aec42b09012d6e3b687e496b314d424d4b578d921ec25aac61d0fd52d4e03b845b0d5d2d463ac8b4f8d0e1afa5a6c6870d852d2e34387590d961b025a4c73512352d1e24a8906968b0bfc04d4b438c3a199c5a0c5030fc92cfe2a58b3d8e061ec259dc78d0cd12a1e36486cd0db6246c54388fa96731d8c363486591c6219259bc1c708112cd63f4850f0fcd2cce043815b1092219e4728866966318643f44b2f8b1214343f24b2d8ebe1f92595c3c907352ca60138023163d2c9e3bc8b258a861eb2591c22f0dfa1aa2590c45b00ed2c7e2aa8570963b0eac3ed4b1b8c9213542ef4aeb804e008c5754b19804a008c5724b178c261fa258ac8ef11ce1fa43f3850f161d2c4e1e487de962308bc3544b0f8ede021a586c6f70d512c2e40687e7125d2c2622c86b0960f1d643f34b038d0e2c0a582c9230e7e246a581c027004a1a8a580c46d0d7d2bfe34386a295fb0c9457dc02500460cfa57cc459096d2bde23a858915eb143c35f4af39096229647088a495e31a3c3dc4aef8aba1884576c4750b112bae2ab857095d3155c485488190d6236c4404ae7864a0ec419d4ae586460cfa571c57d0696066c570c4f900ed2b7e22086a295bb13cc3944adb8a420c0c04d4ad98d121c7a56bc29d07392b56219856c95a715b4232843308612b46085810915352b3e4238086959b1cb452b4acb819615ba564c3e7010d2b1e41d8abc958b066c1cd4ac3820a0d7a560c4410ad92afe121835c957b1d0c0324abb8fde1f7a55cc82500112ade069856e9547002410b8aa2956b17bc03b4ab390922ac6032882710792abe3aa86c0955b1cb452c4aab90420022554c4d70e512a9e06d8aa580122a8e032882111c620ea550c84711c622ca54fc3f50fcd2a7623c84d108612a6e124824b15330024043882511ca212254bc849010d2a5639f8a5a952710b43914a91840e1aba547c0eb0af92a36110834c951711643534a8981e215f2543c459045e1ab2542c6d313e92a0e3698a3095032a0453386cb14e92a0636686d314c9) (q (ReplayFast.packedGroup 6 0xa2c1cd898106560e3c3f4835d035602e435c8a9b0ab21ee25d9c9ad07d626b45d987e6992b1d4c5b84c938032031c5f94c65845e1aba61bc7bf186d314e1dd833c97fb2ff43914b578ea61c9202ec05d13012be633580ad0152019c0358b5715f2180c30486851026314c61b89a0961f02b40538937011a12d425b844b090d2be657c89990d0e2c3c2fa899516ae2644632898d0f7e324a632c0a9014e15743078c1112ea1ee42c5832301fa25f4078814698ab1eec4d64bb3815a02ac62a4b0f8cd62d5c033806b0c0e2be44cc89a9015a02a4342899112660274478873f134220344d687db0e961d241df80651076238c1f588470fce1fa42878629161d2be65ab8bb300ce01ac30489a918ca1ef457c8b87973e25f257cc9a5192a26a405680a711ea24dc3ed83a315f2261422c84af0afa1abc23d80eb170d2be63358af9193215ec07886af12ea081c1178979193b090c64dc04504c532662be86a5069d2be647a893715f21a9c354859908a6081c117822912f20074121811104c601144ba4c958d921b6464a482787d62ee441387e6992f0fac5de4b5d8ea61f9a57cc937011a2be45ae86a698cb19ac0568b570152019c0358bb30c0e1a144d48c65135a317c58e8980992b2be44c24c65931a26445f6c62316bd2ece5ab89910cd602b40548bb317da26846328807132a324e4d68c918c262d7a647c55d17452fb65f68985186e2d5c4c8866b015a02a4053806700d6314c4ca860308b212bc23287bf131a32362ae860f0b112fb65ab89910cd630dc3df8bec986f21444d64bb397662d5c4c8866b015a02a4033806b0d0a180c61b8c8d13412be605680a715f1323605680a90d0a265464689ad0eb230f2646c0ad01521a144ca80a70f7e26342ae860f1746261422c8c27095d322e25c8722991310cc22c8985190f1b54642c46f190714d42494c7f8f8a1f7a5f6c0a9015a314c4ca8c6f13192ece5f68b570cd602b4054808b00ce023403587871766180c629c8090d092ece0468bed01161e1c3c28b57132217d44ca8c53130a2684611860f1765314e03488f508b21a9c35786fd18a608cc2be83471575314e046806b0036080426c872897db1d4c5ab89910cd602b40548bed0ee626b46328c5298ef1bd45454c6590261a12629c995187b184c6184bed933a022c04687890d1e02b405588070f621bdc4bc86c917231d4c6154b57932219ac033806b18ca197433c8b57131a2e442cd85a10b4a262430489850aae2b044cc8c3d0cf2166c4c485a512ea1efc2ab808b011a26b43c387df07462e844be83c917da260261ec9750aae15b42198ba112fa02b405587ad0d4e306661e86ae96af2d5c4d28c650b7225d44c8855d183226b43118bf8983331645abcc650cf219ac60c8c771312264431189ad0c4a18842ae8bf50ada2d5c63f83dd10061d4c629858719030d643624c5392660274478858d08de11cc4c285b712ea033c54d8c5298ff24cc04e88f118fe16341b1835f08e60cbc54d4c7f926602744788587020a25d42db8985086a2b443618c7d8f6a0d725abcb570da6268263dc35f15a20d72425c84b010d31de4c88c650aba16a42d68c7712e931e63a98c57161531de639898498eb11bc2c64c7388de2f0260ccc65132215742c48c190b6e11bc4c24c7196de1052632c99100ce01ac4ca860318ca167c2d8898d130a31be2ae860f17452d5e05680ab16ad31b629a8c6b83b619a2632cc65135a25d44ca8bb318d315743078bf898cf1bdc4bc4c65932a25d43098c1098bf1fcc02e4c5d803205c45f94c07895e261202ecc5d00d6019c6038807101a26a4303860b00ba1dcc631839a80bb0e644ce808b00d20ac41008b9f0e6a25f402e8998980f3174045806913421fbc3df83990736263462f8c65133a0ac4100872f135217ac4c485550ada10cc3578c0698cb31741cd87ef0732317c631c5db0e453186117837498bf0234045808900d601a40338175002e006415884d90e4531763ee8c1f135131663dd89a4989f15745fc482587621f6a335c66b1352313c4d08825011a02240358067163a26043ed872f0746267462c87fb0e46136400c81750ffe0e6a62cc5d70ff61c8a627c66b13522094627808d0112316433787f90caa17646164c5b81fa032262ccc4f131a209433580ad01561eb44d487530ee6315c4ce8ba90d921afc2378c58980b30144ce4c598e6a261437a899898af1dcc347899c8cd7313c335808d011217ac2fa865498ab1d4c3d64bd18d0e2f42629c36118a31ed43604c4f8f7e2092626c7870e4530b63ed83a3075630b2625c0f1029d31263ac87e4988f1cfc4cc4c458eaa2b3e34786be9047208c1258ace98870c8c19d4c39819630e2620c0eb069d30fe1ba834c987b08bc3874c3b86e203c41ba4c39886615f261bc0ad01561eb2335c06b00ce19ac41286410c96180a61ac2150d4530ce3cb872298630fac3f54c2f8de61ec2616c39b13012bce23b8af3010d30ae12186c0984714d43304ad386461ee2564c2150675209e3a98723133920965c189ac8cd718343358b5f135919ae4c4898d0aaa18340468089126e23d433589950caa308c2eb85d90f7617044128ad30b162fd407e80cb104e03240f6801c904f0cd408f8555126623c42c585890ada2fd4058841d00122084411885301ba060c33148258aaa) (ReplayFast.packedGroup 6 0x9c2224537814a14da024c0210091011e01080468a77029429d4539814a14e2025c0210095037601180dc9a130b3c6844d4d815635325cac02f17292e4e0178b92890f010424344838082120a242c04109091206020848080a700ec0294553815a154a2a6c0ad0a99154605685508a9f02b42a740f5805603d207bc02b01ed03e601580f8863b02ac18e432181560c820f2c0a903c907a605481e8809f00ec02741eb815207aa028c03b00a12b6e0208ada822f00f408b411b807a046a08cc03d0231094e01f8252823b00f408e445d805e117207dc02b01f50c7e055831e83cf02a40f34251807e094212ac03f04a9093e01f824e88c300bc230445f805e117a231c02f08c508de0168236846b00b411a4233805a08ca685c02b1a15208e278882287af00bc1eb4d51844208ac1584d4f8d0e1a4434988218012086c41088e310e93536166831e9a97066c305807507b5352626a87289a8f13543914d458f52145c3d84d438ea61ea26a0c04d096934fe26a852499d333a45184d3d87f61f9a69dc04d029d34e611686a89a6f0a741824d358e4613c43534d3383820e6a698c55d144d34be1528398907720ec0434ce388de338a696c4f90d5d2b3e2378ace8893126424d841d089134ae1e087da9a530bbc176835c9a4f0ff4692c61f0fd1348e06a83c10679210e03288c910853486311855d0b11347e3538d1d8866124a66cccd91459346e191810506c1346621787229a2f1a1c5164d158e5e28d25e4cbc900112276470889c9a270b8416f835c9a230aac1cc4d0f916a226e472889a9a1b1c142dd87d69a1703140c680f89a13080411b4d0784060e62682c2b10731340e02685bb0299340608289b699ff0b3c1cc4cfd8e6a28ba67dc2490d261b02355c2230d5533e63b187e495432a840434cf7855a0e6267ac3a319e7081c19d4cf1889a1a9a675cceb146133be3968a2e99c7338c35f4ced8a4e12ba675c73f146933a63978a2e99b728c466d8a3499cf134c2184ce58aba28a2671c7b30b19338622b86a699bf0be43924cdd810e20ec44248a191c6228266dc73f1459336639f8a30880f0cac1fa8388880b101c04a840499af11bc2c74cd5986e1f6a669c3fd0c5a1fa2668c9d714b629845028ccf86220f942094ccd85fa0ac2665c5ff0bfa01da664c5f90bf601da139c27504e612da663c07300ea0f4a662c6cd0d85330e1a68349032e03da660c3ab141132fe1958cbd87be0d7265dc48b0cc12d1601f8b44996f0c643bd87ae996300ac017857c957b0b541e948d785ea1ea2424c2f50f59211e4b4809a907b1eec3df8a429077238c4234823885a136a146c8e311ad01764138af90bd626242aa8c2f134a2664499809d11e21b34343805d0ada10ec658405d904e119457c85eb185e15fc2f289a5132a32dc2de85c113321a1c36689890aaa02b405580a70ada10cc22184b10ade0a344d6805d100e1c0c4bc8b910f5901764138c2f15f217944ca85eb0afe26242aa89a5196e17042de846513321b342b68443014e02b421984b10ade0a344d6847308ea1a1c4d0870900ba162c30d883d0d822124499809d11e21d0c032882310752126499809d11e2034454d483d926602743ae80871092239441e8b3b013a23c40ec8abc80bb032c57c85e5132a209c23984750cd624cc05480a7013a23c407e858701620514331836703a625f41918a9b0d820d743a983dd07be0174401428d934a26642398475023e1a1c3668933013a23c430c858b0cc2198c05881d303b20a344d0875915a21b02146c4890d0e24cc04e88f10f161c0c29c8979116622d447188e51042211c41e88550012021c03280dd047a083c193828d03f932e6192833a996f26644c486870d9a1554499809d11e215b4219843b180e32c657b8cb10d8532d62208492985f1eec6174cb383b61052617c827185e2be44d68c470bca265430c8c8998922682623c7bb15f230bc2f58989101e209c2f28995135a2ea430c86ff184a2612617caf9185e17844ca8827188e16cc4ba87bb135a18646084c4798aa311c4d08af9104e30bc2f0899519121bcc05680ab0f5632a63a98be8991315fc4cc8c890d0e32cc4c2846f19521afa659c6ff161d322636486cf191132a63a980ad01561eac3a980ad01561f143d64c89961e2612603c0ad014e11942378c06988f209c4d48c2f15f217844ca8ca9188e1cfc644899899632b442c64c47988e1b2439f89990df21bec4c28979195f11bc656c2430d8932ae1888794988f1cfc6054c2f9352209c33580ad0152019c03589890c16155462386850b7216d44ba898508de30bc4d086d519521afc34886930ada15bc21e8747179932a63ac8c54985f15545608999015a02ac6174c47904e15fc05680a7126e023433c880b102a26846548985188e1be425b84b5089a121a654c9ad13421d64413855508de1b542c686c506b21f9a653c2ad0e51329626b872299471cfc4d44ca18ada1edc1af4c9f8f6e15ba5d9c6870da230d2413c98d1766209a5fec46517f9326664a87ac986f06143314c2d8d1e1d8c61548278f7e26b44d48af90116022420488270bb630b25d9c98d0f7e26b461b89a115f2022c04485eb131210241f58bb9133a2ecc3ee8c9906be1f9c191832b0ea625f44c087230bb62caa64ccaf91266027447887e70ea61db439187250bb6))) (q (q (ReplayFast.packedGroup 6 0x382e3d9856b0d4538263ac8a9e9c0f0fdc3f387530ed637745264e0589fa1312655c5351955380e2ac855b155538062ab8ac09bf32dbc65c4dab97321e9a4c8c10d06bd245648a899113ae36ac52b4bf1870e1f9c1458b56932326446fc8bf113d937f62b288289bf3264448a8dfd1bf137fe3a7806511a937f66c28bf1149537e64c88df397e227526f7c215187136263788a1a932324544c889fa98731a8c61c833e9323368c53549159b1237bc48a8a6112ae297c48b8993123226544eb8a4914ba27bc5cb86270c5237cc52c49159bde37e430989151322294c5cb8a4d1bf71d8c54f4df99bde36244988a7d125e25bc4d589ad13c629fc52a89fb172e184430a8a731be71b6c6f94df78d2a37d62b187b89be70c9434787b90aca158c6f886c10ece212c4148293041207f26f8c241047a2a626f7cd65126229844d68a7f14aa27ec5cb832514e61a3c3dc85650ac6278c192896f125e15a41d28bad18220cf41048aab10a6037c6f6c1d90cc537ae0e88de9907622626f3c2071759379629786609b8b10cc3534b99973215321d6c3ad1b7b084419d4d898f7a36226ccc311178d2e5e66587df05ae0b4435787250e52114c28e8b969b1336f46e286991b063624530892f12de291c51b8a551b3227ea6eec7230fbe13cc6ee4de3984628526f0c44701ba216c44f4ddf87ea36026eec19b0c05376e6b28a7e9bb31aa43ef82d71995375e10386a89bab090c6c04dd3840e374637986a89b9f0c442094dcd87ea0d7a6e5c85301bd372629387530f4d371e22c86f90d4d37166de8dc513f627bc5ba89ea9b8b360c6c48a4714aa15742c48bad040e11bc35784591449370e22984309b7b360c6de8d6514d537064fc8d8513c136f66dd8dbd13f62dd44f74dbf87f20fdc5594dbd9b7a2dd46d14dbd9b0a275a6ddc9d31b0a27aa6dcc1210cc536de06f882b10b136d60ab8aa49b67037c19e4db190ae20fa6d7c535093136b605280a10ccd36ae6c289ee9b53295c51e860f149536764c880150022004c4614d99864a36626cac2151b29122e2238009113d109e213856f0ada034c24584e91b39369e19287b89b4b1fa452a4da39b0a278a6d0c72d14ed367e0d080b902fa05626ccc55d0f7215b45fa85cd0846034c2728d991b3b111c44c8d9b8d262aaa6ccccbb0b11365e430884a9b2b0c943dc833f19721a2c34680db01a60eb45558bab1b27110c2b64d918d0e1ee26c7c60f140136364f6860f13d5362e5158a290c1e289a6c4cd831ac9361e2ae858a9b0b0e944aa4d839b06361452486231475361630986191471360e5308a470c1e29526c0c32b06b935fe14f87268a3f145428f84b49afb0f7c1d584129af714cc2968ab29af328241ef83889aef236c39a88e89aeb04142c74d73808a099a6b8ca6b0dce278a6b7c2fd060208126b6c73514dd35ae15687248a37147c28d84309ad3071408d4be58d1e2f926b3ca730e6a29aa6aecd5d14da1cd45324d6587ea1fa25e8ca6b17a2278a6b1c5230f0e195e04a86588ca7195c04b86529ac3071408e4d5f8eaa2962371c6e30dda299a029c0a700a53576397873f14c5356e08289ba9ab3181c6abc1990af93556166872492bb005c4ae4d53904a1cfc4f84d4d8d0e34261218b518f721b0c4b8c58506c125b639289698d5e2536100894c92cb085457349618bae1c8a4aec0eb12b30d341a582d7046925561928ac892a3135c218494d859e08ca4a2c32b12830f7c55f493d8d962d4249cc6cd16050076492801c926f24444a24935921a2502496c92d127924a648c8938924324a449b48f5926224d2474c92111d1239648488e491c7240447148e191f2238246dc91d11b5233e47e88ce9193241446448c3922a230a04dc8f50135230647a88c0917f23cc45f403b805200ea018c8eb0061225e00f8896929300b468448ed85e23532029c02900a5013e014804e80a300a40284049813e0122023c09f008d012e04f804a809300cc02440478066011a025c0330095026e476809a802b005404d40138026026a008c011013500764b2801c928b254400e4941929a007249ec96d003924e64ac801c926f25a400e493592e20072474c961003923964a4801c91c7250400e48e19272007246dc95d0039233e49e801c9193251400e48c392aa0072460c937003922fe49a801c8123024400e408f811e0072020c041003900fe01f801c807700ec00e40318062007244bc8e90039024e049801c807b00f400e4065912e0192004c8970011216e44b885a810f2324043484191b62102417c8db105d20ae46d882a9173236c45c48af91b622ba445c8db111520e646d8838908b2384422482991c220a243cc8e110f12186470886090af238442b483791c220da427c8e5109d22f647288ce91572394455487d91ca21f243bc8e510ed2156472885490f7238c43d485d91c621722b3c8c10acd213e45e8566909b230c2b34845917e159a043c84f010d2106426808680cb2114032483f907e0192417c84100c900264178008905720ac004482990520022568c03515a12a6e01b8a9a9a9f00946a74cc58d0e3312586c75516192ce63478b389a1b0db46864d0386da340a086c03502190c4e051831283bb02840ee40df8046037a070c02301c10876012821c8433009410c421b804a086a23bc03908ed111e0138446888b) (ReplayFast.packedGroup 6 0x2f8e5f18e929de31a4c11e86c09ddf10b4278845e9ddb1d0c5584eeb87ca32ca774c73f14d53b9e34a874c9dcb11bc2494ee38f7a291a770c837107d3b7e0ed80de9dbb19840d286689db734b435786a90f2e1bd476cca9308b93b5e2ab856c97c70e044f18325074a2f8c5d64ed588ce3b2a757c109105137ce3968a729ba702c40864cd185c2099248ac3f3152d0e061c089151be6275c6688a5f1ba63aba709ce1303b9374e6c28ae71ba6295a757cdf3070224546688a5f14b60fd43f3875714b21d4c39f8a570e4a381c7574ed3864a2e72768c73f14ad33461bb880f074a3342767c6a90d5e1be422e4df3904a37ca766c4590af93b2e2af85889d931cfc4df4ec78a5e124a6bdc0a51af5389e39f8a1a9be724546f98e269d8315743dc4df3922a0e047608df29d8b15542c44ec1901e3b02761c2391b013b0675f83e5166238a275fc3e51d7b0e946e74ebb8a26154248ac381122a1f6440c4eb990ae037a75bc2d10e493ad629684c49d671abc758c94d0e513abe4a686a89d5b036c5fa4eab83420d7a754c8d30ea13a9e3968a6e922b2454752ce9113ad38e60a985ce922b24546b24e1b808a125a709c84110e536be0c680c501e9245670d86131c2624542f589d4922b187430f86131c2615a42f58953131e2452019c039006636bc4a34e139c2638e46b24b33864a0cf41c4838701a606ac5994e3993ae28ac4c9891712ae2adc1d68e1f064a0f941d28bad0fce2cd41c3838904120ba40d58e449c27384c6b2861312a6263c4ea8e391451384e6b283250c3e187430c8e1312ee23ec49d89d107ea2a7c55b8d971b0234a406c8ba1152e0cfc0f78e4c9ce30fd47244e138c3a187c709898712962452709cea10b920c941fa8e711c252ed619283af17693a8e1c3828b0e493a8605280a10cd10afe1d982bf070d3a7e1fc83f7152d3a76295846b09313a6e07e8dcd8656373274cc3e51d190e061c08e939d2627ea74bc6f50d513a562758ab29d27272c748c3f51ba93a3e277854c9d1b0eac6594e8b887a126a744c97d0022005400988e29d0f1ef46c14e85832a053a741c6c90d513a063ac8a309cff20bc435835f1cfb069c05c815a9cf706c430b8a969cf31a1c36886a29cef219c0ad4e758026233a739c013124139c601a835e9cdf36c406f4e6d816215842c5412b8a56199a02dc0230042016c0954e6b899e1532734ccb9075a08245524e678ac202e42c54e6590d6056a72cc1a30cc50e0641283808e3b1c7414b4b2f8c562cba5f0c50d0b112ae63158b5a905b1874416438187022f844fd89f9157217ac4f44ab993de2ae44fb83e51cb21fa2731c75913e9398606b812e9cbf149c3304e598c321ef44f54ab993f225ec49f88ff13de272c1bb83e51cb21b9c3f387e90a1e187c55c820b042639741768d809cbb20ec54b8e4d0ade15b4221843b175603445e44ab992f624fc47f8e3d10762a5c4198e411cba26c40ed841507520e9c71a80cf1c162ae272ec11f0092090c1314e5b9c9a15b272cc97d1202272c4f887e70ea61f7c1d18cc7156a104c16882d5062227d43d487ad0dea153428887630e4e27ca55cce570f721a8c1988ab89caf1a343458bc89c5b18646064be187022f8452f8e2d0bd628aa72ac76314b138b653083e50fd21f9c4c989570a1e0e9471681a50829394e0d7835e9ca3296c3ab8a589c9f2e84726c5590ab62f22725c4330d59391641d884b105210e45d54e3987ca384e71c8bac97c3384c1c08be11c8939261d28cb29c8b39144f14e478aaa291a722c9ab12de24bc19285c91c3e0eb41d28bad067a08240698e4507be388c0ad83889c8b21a44358829087220ba721c09f0146099a720c4410dd238fe2b687b315bd38f617182ed04c138e63f4861d0c3e1f9c70f8209004a0c9471c4e2d8b9238b271ccab71c7215642b68e3b88461ee271cc82b105221ac425815b05d20e3a71bc3a302a20e2271ac83b1756110c2ba4e2f9076212c5d58439156e20a2716ce1f064a1f7c1d18e2c956f156c55b44398ab210e42b64be1874a32e471783e5064a0e945f04d9786be34a46cb810c9c6715b4718c4330d5d20b641686609c5f0c942e4897712760f941d287e70fd2187c30e8e1f1c5b0cf41c4838701a62cca715c0d30ae122060ad8881052d38a63de8a409c4f359430c87bd13a5389615187249c470e94710c1d30829387e19283af1c3b036c19e4e138702384c70e8a7e807f0054008803e9c3b359470dc325153e1f8c70ccabf13c1385e273871e9c2b25343924e139b2a17ac4e8894b130e359430f861d122b0c941f283a51229384642a80de9be7359430c87bd148937763ac8a769b2b17ac51b4cf58f7a289a599c2e91665245619e8389082632cc20a80b302fa0c2438dc0df10ae212a1c0c91519ea27ec4fc89e913de27b42ab86130b9e17343f487e507021d4c3dc8ddd0e3627ca67ac9151be6297c5248a2b13ae365452b855719e9383e3498a9899eb0c942b684330fbe33d43574d958aae264c48b89571b29381e3798df98eb2296a6f9c9151be624bc4b789ab13c629fc51b8a550aae15b46ca8a6b1bf210cc5484df3864a24546f98d650c26187c30e8a291226254c4c78a531c0e212c70787b90ada15bc21180d3105207d45d643ad864a0eb2707ca2912a6244c2ac855b105208245d64e0d867e)) (q (ReplayFast.packedGroup 6 0x24342aa806f00da00340058fd9074610541ee83eb126220242f28175074219cc40182fd01361df41584673805e00a430686730b121194257846f12113f6669188f903c2072c7e8890d064601b40058fdd082a0d7c1ae8fa1082e0edc084810b1a263f7c7ec8fda9fc31d5c3f34fd980da002c20482fb1fb20e7a7efc8f311d601b400f800b0bca05d41cd83ff013613ec1248e449fbb01b400583dd1fb70e6c7ecc5e502e93f5e7e8890d0aaa348c47c8323066a23cc475806f00da00ac014800f001a007c005892d07b60eec19e833b01b6034c7ea81470396105420c8bbf07ce0fa47b68d4f15ee2a5c41d8ab1110a1d141894fd58afe0c8c007800d001603f408e81bd06be070c1ef8fd3873623227e8cd2311f216b46584fcf805600a4005814b029e3f360db811c9f5723cc4758f0d8fd22cd44184d23801e00340058f0d121a03647d58d231232002c006800f06463c344868fcd0bca24b2786c00b001e003469189190bea3f2a691c00f001a002c7868335023e0dcc1918029005a076c691835d082e08e4183827f0486233a691c00b001a003c691892d07d624c46088fcf126a17ac461860f1d293f3e1f388f311d60fa460881db0cd2140442088c707d63f1c5d085570c693a563df89369a47076c19183bb1a460cec6598bbf07ce0fa40ed88f311d6007c60886690a023a527e6c3bb17393c36005800d001e3c347e5cb9f125904ae30b812a9e1b002c007800d1e1a1ef449b4f0d9e1a2464007800d001604147e389350bd6230c7e4c55d0c1e162a7e3c1051f8b076c06c81289e1b3f1478680d91f593f16191800f001a002c49683bb1f8e16ac7e24fc78016003400787bd122200bc0158ba70afa24d27e2cb9d12193f0e1218d1a9f83085419f4fbf9c9a2a5a3b4c76910750ff61fe835f1f7b06bc3f44fbb816605627dcc3fd02020d7a7dbc6fd0d613ed6017802d1f671bdc3584893905e224a7d8c72f0039396630d8e589f5f042c2c54f6d805e00b47b64e2387c6388a692c3f91a493eb6007800d001617947d5c8c31f53155c2b74b558ebe2d527d3c75f0c561faa7d2c417030a104a7d1c4e918053e867cf841503062fd27cfc18717e9103e3ca840f0cd13e761078e4c9f370fac3a987ea9f3314d43344f9781a60cf27b7c02f005a3dba7cac217076e0cea7c9c3fb1a521f9a7c8c2ab0e493db63668f6c8d3b1a742b84f8f8f721a6c2b64f8d81fa072c0a24f8b9c063e2643a82189f0f1a2c3468aaa9f0b0c441304f8386223e0612182609eff025c2404f7d88de31127bdc14f029606dc0f34ebb89663aec25b4f798132100a7bbc6c3020637c27bac73f00393dce221843b15493dc65cf88e29edf1cfc7b6c6af12393dae0df84029ed306ec0f34eaf84861a4475783609ecf0dac76cc0f1069537661d1834e98a71bfc25b4c1388e611d454c43d1879e0f4403b4ae18fbe0f3c1e88ae08b231ef452387cd0f9226b44988c13086616447b389c906da278c1218dd918a629ac76c8a2508ae2dce3ef86a903362dca76cc48908de1b7436186c50d1e1d4c5398d351db1376621989ad1262314c6ec8a6a9ecf164460987bd148e1f24082843306463d9c58f8a369ecf26b44988bd714221f7c1e58cca9ecb155c5d04f538d52081c7a945918b2229ac3e68f5b8d52081c7ad4f6381b215c27b0c54b0969164653f87bd148e304c2198c5306da272419183bb1eb6164419e4f5f8856121a2c8c217041e0c8c06a80cd020a26ac4b7892f0b2135d630b8d748b231a1c3a4883f175620a42af84730b2210a42838f4c9eb729fc7a9c3bb1885314e5d989e298270c8c3e68c1314fe314c1b689e31ea60eec19d4d43860e350a609c7cd0f92304c4f18f5306461f7c1d1833a98271f243e7836d18253d4e10382151eb5304e19189c91ea6304a7aec32317ad3d6e3568a6a98a71f3c4e48f5318a629fa7acc3df14213d5e1cd83a105a20f6a629c32318a53d561cd82d107413d4e06580d90afa28da172c2e503ee0a527a8c3110dda1e527a7c3bf03aa10627a6c35f1e760fa441d4f4b932a004c00889289547083c5514f498d1a3d1e19387b89e8b00e45588f3e9e871ee41af835d0d2203fc7a0c1011535045e0de81169e7f142c79ec1b1152d3cee1af82eb06c13ce62af84670b192c862be819b16413cde02684b2955f1a3c5574f358026005401e4f338dea2c22798c62716b53cbe2af8bc89e5b1bcc3534f2b8f620b4c3544f29814a027c24d89829e4f189c3f24f258c4628f2791c5570b9d3c862af87b89e3f0e1c15dc1f105760a5a78ec6df13b13c6e06988289e331cbc5374f1782ae054c06f4f158616104a789c49d0856117a788c72d147d20c6418862e875b0c941d689dd07ca0e943f387530eae3a8c4ed4f0f814a028c3ca4e439c8608544cb4f09887a124a335c66b1e113c362fa890c9e171a243dc4f09815202b43424f07807200d42c64f059066012275fc06511750eb66b28ebf07593c0e4208a97118e18bc2ab8ab11e0310f42b643ad864a258c491899f07ca0e941d68bad067a0e241c38b350fce08240d580b302fe0ba40438841152e2f24441886b052e37dc0ad4eff88de3bf635f87b30b1138867108a969df71d1c77c874517553be61da87da9def33546f28baa9deb10cc6014ef383b6105a749c32b06be365c2ad80b10add) (ReplayFast.packedGroup 6 0x37627b7c6690a0214e2658c00f001a002c658806d001e00340058f6f123200bc4808baf120a0cac7b6835f005600b41a6834f0746104c18888fd06ce238408289370b36243420a81211f593dbe7b6802f120200ac016834d069e0e8c20984150622076c47e836711f13db60178901005600b46ec800f00160034017890107be03026dec6690f2610626d9c06d005e2404015802d0f9e0d32691c55518e533761d18cb280db00bc480802b005a0d3c1d1800b001a003c036832b018323245d780c099633dbc4964baf805600b4498c3c9069d20e64708359820a0d8a095c43b0ad901b6007800d001601b41ef88c9005e2404015802d069e0e8c1e480c18fb624b2036c35f01fa00bc480802b0052003c006800b005a0d3c1d184150826072c0d08d13028e2384082812103b632c4486800b001e003449b8fa90f7e3eac498402f805e3f3c488806d12622dac48c406d8f7601b2037c5350f2901b6037800b001e00340368cb1126901b641c806f00da2ebc0608fcf1222002c007800d005e2464490806f00da2ebc69188f9005600a407e810906b2051c09581cb0cc501b60178d2311f20c8c036802b00520d7c07e8fd3028d2ebe69188f9064600ac01483e71a263cec20b80fd175d24261db8dbc80df0c8c037846b87ce0576125835c80df0c8c7e78911005e2464037890d1c3a3a2c0ae835f06ba042416082490aaa23cc475801f1c5e185c609858885830edc19d825d8582104a0aecfcf005e01bc19189111232003c006800b124224342aa8e8b107223cc475801f018204241ac812b0b12304c34987b8825723cc47585871cf6300c475801f02561a4c2118bc882573db436140c186463f3c488802f123238742aa8e8b11e623ac00f8361181a16343078e7b0c2e219c0ae80c11806107454d40c181a60302037cfcf122200bc48c8e8b1a4623e419185b1121209741f3806f025615840848c74825723cc475812b1cf62a5c2958660825715a447988eb10aa36cc0958cdd08d536ce0ec840d1b6511ae42a856911e6003c006801f001611ac06f833d07760edc4968ab10bd614bc461860f0ccd11ae02f83b908323e64189406f84ba0f9c7e78911005e24647458d2311f20cd447988eb005600a412b837100de39ec54b846b02563e342c7406f866a095c1b8800b001e003441c88c904ba0f742b48fcf122200bc48c8d2311f201bc036802b005221547ed80fd1faa05140f381b5073637b41ed860f0bd6230a7edc3231fb3090c1b04fd59f9e2444017800b001e003441c88c91a4623e4191806d005600a407e8109028a037c0f381b5067a0e8c1cd425d805e246469188f906460cd4036802b00520d7c07e8aed04ba095c1b881451fa7072c0f381b9036a3f4a576c3b908cf076420a425d9f9e2444191802f12320d7c084835d0ad23a2c47988eb001e003400f800b04ba0eec1db892d0bd6230c2ae860f1bca1624558883f08d6119c54b8245105109767e78911064600bc48c835f02120d747458d2311e623ac19e825d082520e67e78911005e246469188f9064623cc475800f001a002c1ef83a515da24d47ea85b1121210540ec81d319720cf46c0835f082602c412c825d84ba344c06f885310b220ec41c80471d393f5e40287de9fab0cd4037806d06ee0f4c1d283df1f9e244469188f9005600a420a81cb1faa051a576c3a519723f3c48883df1b0207bc74583231c3a00bc48c855511e623ac00f84130582344c717861715d93f4e007800d0016105433983a31fa53f462cf857c9f9f348c47c800f001a002c7e78c7112693f3e3df893107d600bc48c8d230afe0c8c47988eb156e349c3f38b351b2d3b86770804698e3167c658467f90f2086a106c50b0d7d00be017820d126100be005800d001e19fc49683bb1a4623e401789370b4a0c8c015802907d60d7c07e81470396105233fc20d12620fac69188f90016003c006802f126e1694191802b005231c41af80fd0cfe051a638c20d12620fac69188f90016003c006802f126e1694191802b00520d7c07e8147039631c274ac30308110836005800f001a3a54017c02f041a1eec4984b8f85560ffc1d0420d87d6003c006800b1a4623e4017857f0b723f3c1b688cf01370c8c55f402f9fa2243432e8d2311f20c8c007800d0016248404d85b7121200bc70e8e8b041a0f9c689841703ba21bc4388837171d3a2e19183e902160d7a106cfd1121a003c006800b1242348c47c809b0b6e00bc4848555066a23cc475802b0052083441a8a9708d616242c6850101fa1264023825706e219ec0a2420d86463f44486800f001a002c4908d2311f2026c2db802f1c3a24242aa88f311d6007c5c78833106e20ec23585890b1a14040848493087a10d441f8bc9076e083419d4e1d877238725c7c8f3003e3a2c1db8fd7156100be484802f005a1b243728b8e9d170cf419d80d311e623ac00f8fd91792082410680471d153f6621a8c0284bb0c1c11c8029005a1b2412e828311f93f5e21e8c029d172ac47d18e8a975f072c0a3409b866a348c47c857f1f9e0dc4007800d0016248412b8fd1121a15542bf8d2311f20c8c47988eb005600a400f800b1fae026c0a380fd023a3f5479d83610b1a06741d1833d0676034c0f78c128137003c006800b039619cc04d88c88ce70f7c5d7409b9a4623e40f081cb1fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9a0d9c1030c5a00a41f781b28247209c2aa8975207a26a404e88f10ade15b45d387db01ae10cc276897d05961cfc0328999113e1abc3538207045e1b244bc83111ae6099c2238123083a16320fcc8270aaa25d481e89a9013a23c482289ad101a268439f89990ade033c06b856d0fb62c7449284ed0596019441781f9113e21ac2238159083e174a822cbed104d230626b88c083f3155c2b780d912fa15b43ed8433087a10d416586a70d5e2f343648207045e25e4022826303f607e43dc5043877a104a820c3eb158540fe3b08a96a07b179457c48c183da230281dceed152d40e61958bd6a06f0b1420950358bd62be2819cad1181940c60b8839ea05f215c06e502d84aa09fa815c1831d7f3afc29c5027916a14e2812c2550505301605680ab0e6a3012811c7731339093e683824e99130cb411d8c1a98cf3e7c5584b0f829a053c061811c80bb15fc05680a7204e409402e8353130a2c3c4c485550b12119425a86f519110d4e49980ad01560274478846f1746163c77e87b30ac2157c3a987590eda1fa436189a1035a37c463387aa80bb26641a9805d132a408c4d44b0f8afe2c3c37a84591342301c814c7591df940962bf9025204f02b4053808d0d921b648108984a04b18644ca8089011602343118d9d0bc226242aa85e5135218ac3168933013a23c42b68433180e15bc3ed818709da0b2c5588a970ede1b1417587e6a0471864499809d11e233545f48ab916621d2c3a4876f1cb22aca1a9d01f13521cfc366857f015a029c04e88f1011a2be42f08735131226742aa856f0ada0d4c21984410ea6261468c84aea04312d47af84b69a333464243501f8d32017280ec4510e461484218501b87920e624b8c7b712e140665088c2d1411405e0cc8b95003203da80ac34920270f141e38076a023125446f500f85561dfc392500d87360e840cd82d100ed3dde77e85890b1e1db43d9855f0ac23dda805c36906d6013a6fec5631bf9402619887b8a00f3324802c3cb0fbd400e2ab87b8a003379433086630a5606145594fff8fce2cd401482e3152d3ff665e8a0e9ff730fc19688289ff3019446a874c915f1314457886a9fef25d40098015002223827fac3231b213fce191835c9fe314cc7c64fef8eaa27ca7f6c9cb128a27927f5cdd514013fa62538b949d970c3c5594ae1883a3b2a005c00b15c10f4600583d09e6b002c79a4b7380162dca590c00b164100fe005803e96a7002c5a94b9780162e5a048c00b0121023e005808e807b002c01e40938016024a020c00b0081332e0058cca9993002c6644cc38016330a55ac00b156901de00580769fcf15546c84e4f81b2076c638812f1c9e20d40254fe58336063c1ce4fe38c461f927efc74117553f762d881469fab13c426c4fd385aa0c7a7e7c2cf055d3ed60c781749e7b140479e4fad86960d3c1b482349f5718b41f787ea9f1b18643304aa3888610ec55143538fb61f9c0c382cb0ada13b442188d30e9a3e3c3da83530d813db626384289bb31a1c6588db31bb1382e2c6850b0b1537666f88a9704c20b145584db3848238f43604cdf834a04a2658c21304162a92638c20f064e0cfa482c10502511ba606c86e912092ebe1db821706812496081862518192476186821304c124661df87da922318a43f4490d849e0c0466f48eb8aba23aa482c2151f821ed456f49018ec61f9a47ec52711f30c1c3d548f38a4e12c2475c6230b1520e60ed8128824b20cc02340c19556011c234849680db0fbc559402f8c461fa2016c5550b1900ae29187228053068c0d287e8803f0ca43dc400d85d60032007c1f903de0cea006c2df0825002e6588925001624740068fb511f900360178901005600b41a783a304860302005c00f001a002c65889251eda00bc4808029005a37642098415060e04944728f8d1222007c3818905051208e41b38838803f3db4007800d001601b46ec8415024a23947c689111c16104c16288f311d6007c4678baf061224346388fab11f216dc48c81d31b66212c41f861709d619826d9c00f001a002c6d989211eda376420a8413058a04944728e0b1f1a24444678309175e24346388fab0aaa1b9c01788eb003e20dc42b804901ba15c4350843b04c608ec4144fab8aaa3db447988eb003e04140e78bf906c61634285823b1c893e36036800f001a002c2d385a111c2076c48c4e0b9eda003c006800b00da0cbc1af80ff021223e42d3893698e3003c006800b00da3db40ec8fa11232168449b4c3f865e156c3dc4baf9b6601b40178901005600b42d88c3e920b00a40168703050514ee27f853a824b3db4007800d001636cc4908dd908260b143728415005e2404015802d018231c421f84eb0e92126c496825b175e23f41a6890506ce0cac470812506bd31c6007800d001636cc4908dd901821b947b684150826382c63889348183003c006800b1eda00bc4808d81018131c6479801f1f1a2ac4443802b005a00bc480834d196236cc03682df0626095c1ba85ad18e2074c48c4f8d80da07640ea89190b5a23e2638c02b005a00bc480834d196236cc47988eb003e2eac558883b10de221c189825704b60dd408f8c7103ba3a744884e0b801e00340058db312421b947b68dd9082a23cc475801f088215d42b681830f6e156c2ac8e0b107e0d740f788289bb300bc480802b005a) (ReplayFast.packedGroup 6 0x41de2aa8bcaa0eb070c0645059a0b209de02e8277009d41ce2888e8ea0e3043c047506f8f5241b6166831ca0d702fc0ac50358e7e27e2814c2d7073140763b1903c9ff71cd44f94fef865627927e7c4f309b53cfe503821513993cf60e184029e6b177c0c781729d9701c43054e3d941637c639f8a069b43031c0b94d4d8dc2320e2208c8299871b3c3658a1e99631cfc4fa4ca980ba004479a4c99842a310a62fc68718bd31e67f789f498bf1afc36886cb13b931662ac820f154d315628884ef0aa1311e1eb85df031e13e430541e983ce07a40c8804d029530be2aa87b898270bec3924c0b80ba004c00a801112592fee25984b509ea11825f5c2f5050d2f160268286968b0c0401fc05d007d2cb64c08a688f071b446a644278f66109a1c0c33507011e0602e818d00ed18163c080990f05180630080730c092a8e3da8ffa935b009465849a9804a2a8a4d2c6db1855268601c8c1287031f841c0499d806e37c2264c4c9203926663478bea932b1b547be498d814a3cf24c4c0391e7d16463dd859089031464240498584023f3a08bc0c7022d26066d08a7092f3039c064482780ba2d1201fc013007d02b600d823281571bb404ec68f185502361ee87e680d30cac578405d904e0274034899900ba261436486fd0dea25e44d083110486098410386af08661164046409d80ba261403489990d4e027422c8988813b01a44cc806b9b8a300a033c0170452330a02ec05d134a311c035405d813a26343df805d00ce1f0c03580ad015626b440c8c98813b019c3e1805d132a01ac05680ab013a26b440c8ca90f59027636c8067135201ac05680ab163a260462f8c790f59019e0338433104e40d4046cc031311022e1f5809a80d7022c81a806a811726844d487470e8a017459689ad132a14d4765809c80d701ac4ce8c2f13422694586882680d7022c0468067165a01ac244845d0f0e2a4a596cc5913421bac02e89950a6a019c21987bf1dca263257cc1d3178925d63ed8663059600a48004933819a0cfa478c94d0731019e03380691815019e03489990d922cb44c68067134a1bcc4d08c5508de01744ca83538c3240a2044c61917f5019e03489990d5e01744ca8b2d131a1b242378353134214d403489990f861224387822f0932081c046808b01123a243e18c4306460cfc03383bb1351019e02e899515f217ac3348067024e25d21a9cb2d131a11bc364806913321e2c37b897906a61abc1038243126623c436186c50f661ed43478693036638f43b88eaf11b10d4e02e899500d2266430c8352a07f1ed460d4b2d8afe209a04ec05d132a2cb4499809d11e2335433387e5156200a481f4b2d8c3a2cb2033c0691332017435386af0dfa09d42de8066a0d303c480fc36706993b2e02e89950c32209a651c3eb1fe5301616382c304c101a66178068970f080411a4069a03e01a2449c8930785230623886be80d326a439f8b87134226a48348c050e961d2439a899d1d9630cc46087970e4a1a6403487db163a0e8c4c082ad046a0d3a460cca312ea24cc04e808b011223c404680cb01e203944c489190ade3ea45d58e0311823672834cca312ea2e1c4d489a11d9641a43818367130a1a1c3ed83a31db22624811cadf0882081c2ba80cb06a12e1e5c389a89d973b2c4d680ad01561cd481187aaa0d31b344d24c05a03e3012833c3670b6203c469d4c0593523b2c4d6873f180a2682651c05d132a407c4d48ca3130241961ef8e8c99473b2c4d6901f1946268462f89a91d9630144d65063907611d46ba5061882a106417083129947407c651505f86460d8282ec76f0fce0bac827505b86462b0a82ccc531ebe12d282bc2c50596106282ac4eb0cd1414e5589051906a0122827c6870d8141363a0883b1f4a2b1a81ec6870da230aa765c05d132a2dac4134481885e12025c6c60d1861170e5c68312824715743118ba280bb01744c485e115f1029e3f481ad0b15017681e89a9024601742d285b7131a26142aa89191e02048c02e85a5131a15542e189ad014e3b2c499809d165e35cc41d4ecb8246029c81e89a9023e197404e88f110da2eac054c1dd077a0b1420c405d8b8626b461789a500ba209a053c5c3135a0fbc76587e880cf02a40538067029e053406180f89d97170c4d6862d104d315e4398c0783ba105a5e6c30b1d95170e4138c030aaa170a335c0dd03ba069473645c3824610cc2e188270152029c6038bf50b1a032c07e81468b87170c40589a5101a26843698123207a26a404e88f10b4a16dc4c6898508de10f421a85890b1a15bc0d780b10cd62bdc5d4ca9b0d8519ae499809d11e21a4c3ed874715563e7c5d545c3824602a4053866b104e16e42db8555130a170c2b68433088226642b780cb08de163407e81450d4e1abc13a870e8b8702b405587ad024619ac2db8985104e11bc5d486c90ea6315c35f4123985e40f44d48123104e15544ba856d020a163420e856f01ae19ac2bf8569013a23c42e184890fb613b41658065179a227c196904b9f1e111a824d0411d11411e3e4834aa0830c8c82050458ec234f25f0cfff082907e624a88cb0c6106ce2878be082bf08a41a7412383f2209c2aa8975207a26a404e88f10246268440689ad0ade033c06b856d0fb62c7427682cb105e2ac4435815f036624cc04e8ab9152e35ce1f6897d8ede)) (q (ReplayFast.packedGroup 6 0x27c28dfc3dd237d47e65118a71148a2c3453b42ff85fe47de1538204a3eb0ffc2008012930346948f98d5d130147ce4808a62a3e328bc5168a3113a21d5c81e51ef8fd21f9c3ac9192a3db27fc5ce89b298270c0c60951eb957e278a8f4ca7f23cb479453551e794fe479639f8a78a3c7281c39a8a08a3bb47745f18e3ca3c306340b951df8d921bec5f189fd142228048dc8a08a3b347644fa51dd97c6283a8edca4717ce28928ecc9eb13e626544f351d78132025c2014d15945e345451850f3a1e629128eac72f14f5474e0a5814d032203e28e8c68f0d81473e50589f514b639244e151cd9462155452051cb8d1e28ba8e4ca7b14ee29c44f091c78eaa02aa8e2c72f14b1470e12189d6a38328042aa89fea37f18348da51bda31a46da8ddca63147a286c8dcc46f133146de351873513e608544ed51b58fd246928d9c7e723521cd48d8cb9f13e546be5378a670e6a29ea8d6c7e70d4646a28d5c76314dd46a63b18a62a34f15b451b4c35986a27ea8d2cd6714fd468e3518a68a3431a8c5354c3593c630d4535519f863a467640c87aca33735748c8510186d244028c8ca23232229da8ccc3690691465e53489e1176627e28caca7f148a186452f5181a30228f28c9ca791482186452d5191948a2654538518f88de287a8c6c6870d1e298a8c5c099012e10228c4c2530409461e8c38a469e333c6453a5187980628da8c2c2050dfa094a8c1ca430c3229728c0c61914ad45fe1a4834f06ce03da8bec6890d4545ee5168a2f0e5a28c2788ca3d1e2229028bcc9eb13ee27d44f98b0d13cd45de4fc9081a10227d2596cd5d165945d64fa9085a10a27ca8b9ca6714ea45c639f8a7aa2db0f3403b507d8022005483e916b963a232283ec0150022066c0c7807102f601cc01888bf112e40341cf83dd056245ac89087bf126e45b42f6893518062fd42aa87db173e0ef4276883f1756215c83e8005083a45be5e080dca2db1364855516b80e2066c0c7839f056201cc80683dd002a1f9c3a9872309b21f840398169081240328b4ca9b06b9459e204839aa2cb3dd446d516380ee45862678722a2bf404c84841bd837a031c08e515d8d9a413a48ac3f11229456e0e88663035e04b28acc24122af1d9c36051558c8618fc890c0132241454e220873718b32b7c55b857518b215b28a8c7ad0f4e0bc416686f70639453e601856d0aae28e28a6c2a30e512e262a58b88a297451c07884f919960f448a4c22b06a13b860ec81db1dc1451e0788fd09b6b054c6da514587ae12c28a1c807220d450687f8a3ea27f1aa4534513d941244ee3978a0aa27321940ac513788a61a9a89ac88d20c103d62be8d5701e944ce7888a3ca2631cb451e512f946a44b667e8a2ca25729048748a3ca2530eec20a51278e7e29fa892c6a914d5448e88f8a78a243004400a88f49cc30754730511f94e644763968a6aa2370c1c3d6511989ae42ba7d8cfb111d1445e00a8011002624da29dc3a91af5125e24b853b09350c7e143828505a60c7a88ac7351439437e86f8a3ca2272914888d103147d443e11886ae8d03014c0a581450d0216f2886c77706321eaa3b4c76b0ed13c267d18f08a21703b41a551098f420b62697c3cb1a5d441e3ef91058bfa0f42881c72f14810ace16882b29de70c44779510184420d2287fc73514791d7e3af8f26a1fb1cfc51e50fb87be0e1a154c2a900253b0e1ef8ec2a1f31a3c6d350f7873e06fc0ba50f581321022879c72f147d43c61918af0a1df0f341e58076a1db1bf458450eb8eae2dc2874c73f1489439e40390e58fbe438e1e58ccaa1c31cd45224c3b869230ec1a750df8e5a290286ec735147d436e4099006a1b311bc3118a16a06f0b2c81b425d858e097286bc17500ee06fc1e582a1073143563ba87770021434e36686db13b1402e53486e713c1017602e900aa01b0174806501580ba4052803c05d200d002e02e800a87a301741e84b7380ba2dca590c05d16412d4e02e8b52972f01745cb401380ba004a008c05d0021005602e8014999701746654cc980ba3322027c05d009d014602e805095b7017456d407780ba01da868c39f0732433e0df8fb4a19b15642ad8a9aa19701742f685e900ed43260c98ed8846f0b5c11b50a580ba4292739c05d002a39ca423c05d0c9e194442350c787d629e2862d09d0f6a0d82861c3eb06bd153e34284f70a9d404e02e9012a1833b641a690bf85ae066c1ec50bd90aa21ba85dc6611bda3afa55ac05d156942e602e83cb156939d602e80151ce937ae0c78da09a67071c6994449889237ac33350b788da14ac24c50b580ba17cc2fb8076a1672a8c41f50b18c322fe2857c7290e460bf415750ad80ba004c0088015119142ae3fe8722a1530f7c63d50a780ba17bc852c3d10fbd428e0cc834aa14301746708b72a13f1864624509d84861b74361509b8a3210bc26c50998036134c158509780ba133c2f38076a12b088c6b74e2d81fa045471689ea9b4306f46d04cb58dca32d2849c187156142460b4839ea11f0a94392508d86fe173a845d03513e942263b189f2978b1c0c5e25035a06a27c2843c5571f1d421639689f0a107090c12482188a630ef41878412887f14c421f8492a1031cbc4f9507f809a170283ecaa306ba0d7c3dc80b103f62aaa7ddc5d30b9a06ac7dd507b85160b6283cc3170f59) (ReplayFast.packedGroup 6 0x53c2f592bb21954b164fb92c3973e29ea960ca4513f2416c4e352bb9ef20ffc12986a507ba49cc1d192bb0ffe48543d18511257a0b6295dc3dd0fe61ff48a88205073e05c4941c8cf0136238a400c1390bc23de42f6840103ce0ffc86585eb0af63fa427c83dd08663c4c22f84a909461efc95d82d7059e2004960870904ea2cb40a78d3f1fee3d2c744928318154b0616782d704564b02400c70310024b061a5839f06ea06f47ee52bba4ba4aea69fc64f0efa34fa400c6c90e06465c40082a50ee61c9c26a8011257f3a2404d8e74a57710041ff83dd25762cb415287250efa3d2c6548e89181649f61dd814724f94aee3648703232e200495bc2a5251b1dcc3924801a37a276404d89f082733fa47bc84f917262e54352849d09461bf437a8801251a179c03b8139255b304c15287250e524a6e26a87868273179495685e52026405494d834f102e04e41ba528da51a4adc60992a72576135439492bd872e177a95dcc130f8216640e18ca8a57341f460552b7a55a4ad655a83cb256320743ef52ada3924a8e5cf9080a51b13e48f6860b24c320740055005a00a2ad2400cb93172a1bd437e84a309521a947f48f7909f210cc3df92ad1002179c930807690030ffc190880125624a8c1b8928ca5632ad485c82a505b14a3620083ff07ba182c0b481950bbe2c3c26a91f50022445c49a855525194ab627c92ad0c7617941ee92b10fe61a140e591c922524202958d013202a0d3c1ba87f3027304e434252ad880213e41ee8433255a4ac455a83cb25671fcc3ef52b186e2182c9588195161d4ac68e4928d0f6e473439792af957e276a956c4f923da182c3f9800a9f8727344f28a011f8626ca923d247148d4a9e2eb87230a461e1a7f4c5771fd13de67bc8404a4332fa45004f799ef24864400c5d710021c8a90ccf7924ce48642f08b951fd2128c60992a6a557283441289f6a5532c7491352a7880606e43f98684a50b0f742018f3d250a06e40a3827d029149f66598ff6a4333de4933927d24314a56168834ea4331efc90c86a509f22e5437e86f525464a52952cc0312694a561ee8433252a27fc4e88a311d7a27a2951c7f323da429c30552678032135c93352a1946e27ec5d089c8a53f18e4337866d1092005294ec5e700ed4a566018feaa4df4a5489e4f79a4de3de294dd2750f814a6651a8555148949d631b91ed0c153de693a8f78a52f28bc4808a36a52b20948405291983e29c44808a7ea3db06640cd834ea277282489d8a0e9ef310148f68f790f76432c2f5857b243211642f086a50e1e49c41ee840305f60bd416c83a307aa0d341b392729ef347b493885e125223de490a52939dca2862948d27108060c0c17a87f30f5947b690c86a5172a3fa425486fd0dea47b4202528f97c6489e4ff91c10ad9480e4ff8a37075a27a28f6c4f924062ad42f285f1244e49c41ee81e70806026417d82f510460b642ef83a307a205446d08fed028e0c8c1c491eca51b15b45188a2b2517274477989b6a40713e47679202a44f49c48f092270bbd480e27c87bf2406179c03b92712392100c17d82f524d3307c16c520389f20f74219860b0332066c8e487db069e3fac6019203076227fa92dc5230029486690c92690bae496c0e38402a4d349a4202528994be29145ba8a7ea4d738f45074d49854635240095269a43249a4935844b24fb15ec93e5281a5021df4943c01324fd49f686587fd24f94a16942923f941e297c91f89f8a50b2c7450289b313ca4a0e1dd8cb2a4fb38948558c130bb6100c79e927ca50334fc712927f981600448b2527d8192023a93dcb1d141949e658e8a06a4d313e4934484986062122934ceef24d2117a931ced114bd486690c8404a43716646d085dea433498c2f585e12432193c90a921aa4ef283c4a289e0a437193c40087f9038e486c6bbcc0b002a004c0088d76a433486493ac019085a499a90cd27109f2117c90c8402a4e71f6c52f8cb3138d49c604b81bf1046177a90cd263094617ac18182f50fe64862931c3d71726006493185df24df1ffc202526d980628b2935cb9307ae49a600c9267a4c6177a932ca3518062912931c18f037e05ca930c2a50ffa1c9292fcb0700394976809834ea4b70c0c391525991ea495e30687e8a4ab00547d88c0a9c3728744ed8a3f1c362702929ca71185a2782928ca0923822bc2901c9e513e6480c4f4523da47a29ea927d22d14fd406680c89cca49b13c4216845ca497283453e83ad13ed3fae7f589d2a493283c53f83ad13f1491e50083ad13d549163978a30a4872894920cc25148d48fe72489c6a47b1cbc53a4e1b88de386a919d23314f9016e02d88f6a477470450089fd247331cc4d95237945e289c5098995146148d67d8892c98530c946145233920229ba918ca37142229cc52389fb064a4802917cbe3142148b6539872f14f148ae1d28b9ca4532bf448152279ef2208a912c8190f5a1c1a911c01524094886411842d01253cfe79f89e4a43f2d7c535521d8ec629c290dc2f524331eb4596521786ce0d2a90ac4a309ea153261aca6b14e61a2461a521380220072908d1651259483e18e87aca41b090c557520b97c648265049207940e1cb450552059aee302a8f0c0c523c1480e19592018aaa2bc28ffcf1914f537066e08a0ea3fb128c27a846285ff1a9417f51fb8776))) (q (q (ReplayFast.packedGroup 6 0x128c24e84330d921efc2bd90cb22e64c4c940819d23461d4c5c28df114d224ac4d38a4513f21a1c351915d040e083c11c824b0d7e2684057808f054608125c2c22b069e0d341d183670fb6283c52f8b85138d468e0ce82b70e4a38940b182d1059e023c064834f015e03f40878fef234600946f88a0f14d225ac4d38a77148a297c4fc89c71e76083c5da874113422eac6ba883a9be34c546a98df0a62b282c41289f4a6271dfc14f8724a62305b404751a3a622468c3438a68a6232bfc5038d5314c94c3e605916580264592986d17326164574534530b963a38f2984d2d70e114c1e96b8b2ca60b08ac1a45303869609d41a75301952a295a97ac51d10454b5e96c92d6a5e73adc1e942a985521c9296bd2f525ae10cc27c8b930af6432c95d845f25a2128c980809526064c142ed872125e6462404780c912b2043c1ba5189844a4622982d14d011e05b42ef81c501914c0e40c92fca603206497e877721aa1dd400992ffa2d624b297ecd550f59058e0b1816d25e201da97dc64d0f814be62cc87c0a5ef090c8ae52f397c64bca97ad2d709f21dcc968927712c24b5c27c8f1308be128c69f81390ee62e4c8658e2525a215ec219880318661c942ed829f059e0b441a792f7011e032407e92f4a5ef004473a90ad1d12259446d52f59fde2f5c979ca07139a3cfc73c52f19c4a023a977ca451746288a976c2491def2aac77b4fef86463fba975ca3f14b24b9459851e3935624bc4b78a6b1422278c51b832b04861ee4351855917a2413c1ae820b1792143448a51b592e21b0a86eca3d21ba29127e6d1a50c1a46d497383f523c525760a7895d1f9a052a974c3e5140d4b9e1f28a0ea5cb0f9450452e386ea0d2a970c21513f14b5e96b92d98bd62e4a96bcf79253f1c0c94f52d38c9e19446bb52c9802205ca95dc5e117254a7e17f9276a4e328b46018a3ca4af33043ed4f7989f2117a6a4c7f10f5920065348a2314f629142378cc485ff49e43ed8735198104e627c8f7902720bfc21681c724e22004352844d0de61eec6a49257081149f63ac876314d9495e96e83a307961ef43ed91909a930f7455a807702d2177c92b924e90033de417f81c7100217ac5968f7902720bfc40085e1038e49c43dd84090f8a4b22400cf7905fe071c09c84f908c61bfc3dd880113022cb263fc6390a4926061e58c7e90030f7455a898085ff04e47bc84f907260bfc40086a51d9e432c3dd92ac90030bfc27c813907263de4789846108be17ac86584a3255a0ffc2008d3f1a910bfe09c92710f7610247bc813909f220043528ecf0f7615ec2f082ff25a5200627c81390726496c23043938de61bfc22f41399ef213e409c842d0856071c93888010d4a11341c98ab50bca0f2c3ef92dd002a49f42a9881d25761fdc292527d82723de40e3927110021a941c98ab507964b745f78408872704e44008453089a1a947bc81c724e210b427c843324fa4a7c2f3807725ae4b642f380770726102496ec2fb05ea0b621c9c3dd0726177c30687e9230d4b6631b85df072e0e4c16c82f508114b5e2f3801907fe4aec2ef839707260b6419087bf22fe45e45cf9190a53f0f7430581690bbe183495d87e9249d49f640086a51ef204e40e39271085610b427c92d70bce01dc94f85df072e0e4c16c87a324f94b5e40084f91ef204e4216842b038e49c422992d707fe165400a85150a86177c0c7860a90033de409c81c710024b6492dc5eb1659071e216872918262a4c1cb85df038e496a96cd1fd100204e4215842d1ef249c496c8ab507964b7496fcab507964ac62f292b0a5bb0ffc00a864f0a4a1fdc3ef52dba2f6300c78852d990022cb295dc3ff0c9e0052400c139085a3de440090cb234220042f584331ef204e4216842b0bc2432c225927125764b5e40c92c908114aee36483ff0b2a00543d185150bbe1c348c6839707260b64103822b235b468c3518f7f973e27c2400c139085a3de44008ab51efe468615287289eff20047bc8ab523fa04e4215842d086649c41e585950d9210241ee82fb05ea0b64103918d235a4682400c4f908c63de409c842d085647f42ca84a708661b244008c470bbe179c1cb807715523dfa93ed10905b221243cd91bf8a4a00527bfc393072e1f048d2918d07ba49f48f982f505b2081c35148019ef204e4216842b23fa16540e391bf18262a4c3ba80148b2b0ffc20080150c9e1de429241399ef213e41ee8fe9027217842bd85eb2196200495d92d125ae116495692d91efe0bfe7bc84f901320bfc04881710192165462e52d9a3de493a96bc139100213e495d92d11ef217ac86592d5a55a2cb2968c6f70e06117a93fca3f0c3229626a4cd4924fd4aee95d813925a211643875271838e49c2969c099012a0bfc32c8c5d01214b4695d8708a59f1f9c966d0891202026c4ed52cb93f60c8c8f552bb827217ac95d84590bc220047f4881925921f047bfd27d1efe1022964c099242a212295dc4f908be128c7898801027217ac2f08fe9103221243e0927d8812070c0e38598900304e486585eb0af617b42f08fe91ef213e41ee83ff0802079c40086a508b2497495d86f70aa61efc24192c71a9234fc0088f4b19523a24605803b24f94b1e8c88b9f23b14aee09c880108b21c3c7bc8fe902721004400845900a617842f681e70af613e4352925d06e2) (ReplayFast.packedGroup 6 0x1bdc226875327e218ec31b860d0d921f949a74d49a7e24fbc22985eb165a4fc42f593f927de114c2f090cb1f9a193c96992151a913f362298fcca7f304e49fac5d91eaa432a400c7db10014fc69f785d708662a4c01592d70ea64f9400a93f127e94fde61987dea7eb194430687e5230d4fc69f785d725ae00ac00a86510bd62aa486582a515261d4c30693f116be4fce58e8a10a7e31f9453f53ef8bb213e409c900d01854fb615083a0a7d7283c522907714694fa639a8a58a7cf03dc4ac53e58c92193400a53e38c7218f400a5115a22a286a9f0c2d507311ba650e89db13e628bc37489c0a7bf1f948d253dd943a276c64d89c0a7b7391c5d153d98e6a33049ae53d787be281a9add35b0fc94f564f4821513a13c6e41f8f1b06792b261dd8ac8a75b4eb451e89bf1a3627c26a4c77b1a914f4e51893d1980629029e7c01504a20c129e6ca1d145e309451f53cb93e24f267fd89f884d30a7413482d88a2b145429187aca78f46ec53553c594e6287451f927d16154f0e7fd89f0a7831d9c55953bf832e3d5a9c9d3912726458a9dec19701912ece47188db1766233a9ddc1d920c14e663b189daa36f46349cc91b727734b8435153b7a3e6465c39a93aa9a930c5c6a44d6fa42a35ba9dad359276727ec9d8cb9f14fd4ebe306934a9e5f2a5c2b08f2ea75b45f439a92e0a757298c4f98c9913b54ea61508204a74f29ac4f18bb313f54e965128a47274731cc4e453a194da427c52c426984d20c12970d2e113c14e7e86387e6a73b0ab41d04f79818604e47bc84f90af6432c67fd01319fe49728f9c3eb23e53de6061813909f22e4c5ca90130df21bd41cd81711ef14e6e1a7813f069146e653f8a4514e246e45115399a3521f926b7c01323ee35bc17987aca33f1e248cf5397a0ba2aca80ec9d3203a28fa9cac9d1203a28ba8fbd1f700254e4e3a987e5224148ce1f59232a7231dcc8b1538b8e5e4d829c4cca70126471e39192d70f0d3de635286fd08ae404c92e839907361e0415282a11242233c47491c70039030e0618fed25b1030e0618f7909f20e4a32bc0990cad492e8d49172a3bb469490c876325d53de67f68f7901861c14925938b1fda477406193890af64e0c865538f94d229dc4f0938d8eb240f29c1c7cd27060b5c1a5538b9fda4aea9c4cfed17254e1e93e8a9ea4c7490c51b4fed81861a9492592630af64e0c7f64353a45e491c5f189fd140a282c23783529fdb1bcc2f086fb1fda48bc1d6938590a2282a9c1c7cd06994e0661589caa6ff494c53f537d928a272a9bdc94513b54de65089367928a278a931c0c30df22e52930c5552221492e3dd80c2a40725144ec4b85a4c6296a4a0c34f06920dac07b40c3970a030c2f58b950dfa1bd44a0920324c2492a901c5e50bd610cc930922f26a2480c5f189cd0eb215b43d989a4a4c317949304941970a030c2f58b950dfa1a9421987bf156a17ac91393671fde4cec601894113a14d9e1e7834f019615d440bc94513a1030e9b38b850d4a030c37a86f7172a15ec40b5377963a29ea40bc5e1102e49d65f19249a6e6283a40bc34f07461f6c93b40c3a6ce2e1435280c3172a15ec86588171fd34dcc98f4817a6aa0d3c16893590e4a307c09ac753262d030e352843308b21bf49b684a3093a3fa427c8817249249d409a85990332030c30580f702621a12924d373249104d6251849d1fd213e493a859923da0d343058375026a1a129b6d2a924c94da650c8a3b159e29629b3cb8526ce4da42bd86a526da1bdc93b8c1f26e94db65c2936726d211643df857b0d4a10cc364870f26da4d0c9bac34f26e71f6c9b8c3ab077627929b6c3a326da0f529b7d36523214db680f936b8fb6283c52289c717b30cac5ec536989f21a94219860b0f7e489c932882523da4d029b3cb850bc22e543df86fd26cd49ee93d8a7aa6cf178421992652662300c99d53658fb633043978ccf963a282a5b4d351199e2da44e64ccf875a333c4e55019933a1b0a6fdd0191bf6282474889daa6c737ec5025361947e4d7e6018a2ea6bb1f6c538535b8fd21d8c9725359a4fa2dc29abca9f14154d565088b1d14fd4d4e93e87e4a6a3282c1d689f4a69f278c1218a730d1e476a9a6d18314f94d2e5af924e9c8f391c51b4845908a212a9a4c819268f45443925219953e4864502402b89aa00aa9a2c61914010e365af912083530e341c381a902b509fe028837304fd0b9e1628794852f0e341c482e7052d4d0e53b8a5f148a3214511534193d6300c4f44afb95f623fa0a2c37102894cfe347933d88de427299dca0107be3faa99cca271746284a99bc07102ce024415753359b5a264a999cb1d14094cc658e89fea65f2834996c94513bd4cae18889d8970b4b645c2532982122682984cb5f14f94c1e1ba895899df33bc5164b85a5762e1296bc72305fa1ca28b9ca9f140d2e1696b91730c1a2e145af91e89be30a7c9928090970b4b5c98393090e0e45cc24e84a31a7e2e4c3288b852196175c9938df118154c9e3bf8d7ea64b09341025323867a27c2987d30f26431dfc98cc2a901212e162bd8b85219545ce96b9307261245cc623857b21964c646f8931f94ee29fc98ed2e7160d4c6e10f8204a63308ac1a783a305a21c943a987db262f283c54f8a7ea503079c7ee51a3812a1e1a8b9d2d7260e4c243838c4708aa)) (q (ReplayFast.packedGroup 6 0xf2c3ef879f0f2e4ebc884413f8d4a497480a80f7027e04cc97c4497818613e437a924d0cda11742ef818f0c16197403b91a102de10ac00d86f70f161a9409c84330d921724470857f04a212a43a9879b26fe1f6c1d182d9056e106c145829d092e13ec00a44978fb646c434791d11c2e1afc38f84c3115a22a445287a308ee22cc79484970aea00840c38baa8f47090c4e844a98bbe05bc25487a31a6e0052470c0c30dea493427c866d08ba177c0c7807723421a9421986c924ca23843a98d6f1c372e7c4f54d6fa6be2b3c6018a1298ff4744362846f1439238606184f90cda177c0c7860b00ee05bc21584a90f46005414e92688f47150c63f44a98f460c5c8df40c389521eec061439384560d32061c4a90cda23843de83930bd617b46b780c3003210b422585df02e6025c8e3919a9adf23841c985eb02724eda470c4a90bc20e4c2f590cb0cda13e409c86c90df2114c2a980c3236e3d540b885db02de1ef48c888e1053a4f4a470c605090614948908013222e49f44728acf11d10e4e25484f90de61ef438085e10bd6432c2bd813908660e4c8ee8cff234a47cc80e919716be18649f4439389521bcc37f8eef09f21c041c985e10bd6432c2bd8aa923420b44167834f24e920063438b0a895317ac27c813911c212a4383844b0186386c59644a99ade23842f585e1219615ec2f6866d0952006400d842d0896177c386880102e602549d682b5235a08ac80f834f074649cc17f83df141d46b68c6870d063610cc36483d505b2081c8d653c7a7d2295a9d6c7731525200609c866d1ade13e44708f13095210b45d990cb08961c3418d87bf0bbe17ac0b780150ef60a741348305074608e44004bb38ef2200c3cf8524895335bc09c857709f223843df85eb0bc2432c2bd85ed08661b240618f7908be4b4480684a902e2176c0b781bd2342079c0a38bb305420e641d182d72756081411c93ac91c335bc2f085eb219613e409c84330d92116422987bf0186238470d93431eaa05c47d891b985424f4a70dd0cb23724682470c5eb08a611642f081391ade15dc3df80c30d4a432c2bd85ed09f210cc36486f7201a014c0de81710bb605bc8d081e7028e23841508205073208e41d18e1b0fb62914511846f27731a3c36148e1919e24dc47288e12433090c2378105218935be2f581391ade4864383844b01864ede9e38b2ca637093498d52199ade17ac865813908a6030c7bc93b5236f4f148d04d6f8bd6432c2bd85ed0aee19b427c91b71ade3c4c90c842d0896486c8d0870d276e08ac92e53b7a34a46cc5dc8a70a3670fac8d953af853a46fa90cd1b70cda15dc27c8d6f0bd6432c09c843301863de4968900d02e2176c8dd91a1054246941cc83a3276d35be8db85e10bd6432c2bb866d09f204e435286f708a6030c8dc85df02e205bc8dd82a1040a094c40c80991add46ee020803d0b3146e62ed900ca36f17ac9d785e1219615ec27c84330d9246dc2259219231a46948dc82ff23761cd43518a59147e081c5f48b9f24ba422290cc42d152646843a9931724324fca8dbc5eb275e178427c813908661b240618f7925a24f1c8c691a5236e46048de93b8a78f432c15293c6a75f17ac09c86c908b2114c06193af278e46e49e9cc1f07314f1e8658729278b176c7aa53af88a6178486584f905420a948068171126e23a449488f52717186467c53538de61bfc2314d6385a21ca2336c66d0f7a358a8f1c9e3241a29ca6b1c66d0f76358a891c72d1459358e891866d0bb213e409c8d63156a17942f5865723c6118c38292a71eaa4d2e90587c50015478e6b185eb224619b430686f90bca195c95391e29ac7448c3068d630cae4a9c9a550e9a1d229029a0d18d23224f1439a93c69ac7358c89185d725764f8c96b8b2c9ac7448c2eb860d2682358c391934aa68319b437c91230bae18342f08639238e478e9a99262a24719b43dd87bd0cda1bcc27c86ff08c617842f590cb0bb204e48918f5523b9448e33686f309f21bfc23185e121961c041c98a9315521d4c152921926f1378e4fe8945139d35269998a5e8cdb4fc46a4864b0cda4fbc8f185e50c1a378c3068b5f22452ab652b8aad14b5378e2268de326a629846118a249bc74d4c53c4d499a92478c9f8843325b6478c33685e51a924fc49f7860d086611346f18a5d14ea308c5104de3a42a300c5208de3147548565188a2f14262c3451351e3a7e2485409c85d90cda2ad49f7934127ca2b5c6a484f90d924e2c2318703231a1834219935b146e15b42ad91e2a71718345af92150cda1bdc09c85d9156a4fbc9a093e526f22b5e1e58ad6a68348543368ab51a924fc42ec81392681485633685e5156a4fbc3278651100e485400a877b20f14d06306843326824d6c8c3534187960e6a336cd4927e21834219866d0cde192c9a5466fa4ca4e2c9e9466d8cda19bc32492150c964fbc9f284f91a92182c0cd85d90c1a04e49a08b5f26a94d06325839d05e20bf48ce466f89f23524336860b033606540cc93f127de176409c84330cde4994938839b27b119be00c84330d4a113437b85bd00a64994337937306a235847e6c14706e919be932925d173e4d02336c66d27e218ec9d7466d89f2179c03b866d0cde4fbc9f193f1062e1eb43a98fcd0c7618349ef4fcd89f2179c03b93ef27c60c5c337866d0f5a) (ReplayFast.packedGroup 6 0x296209fc6f50dee030c364813f094e4d3c4f18a730d1e456451285690b9215fc121909d08da11a4422914713022722422c9e3048625bc4d589fb25960c8c82f8af1035a02f44224d37835a1ecc2b09018999b1dbc41d4c9d802e05c407585970bd22ece118925c93032a4464d44a7894e04fc061866d8d5e181611890ca894f1bdc06186c9094d171e16b90ca8a9f2adc234899c895301d476544a78d5e253492987db07460e6415ac3dd259d04fe37a86f70d9204fc9a786f70dea04fc231424f999a454209fc2b50dea1bdc06186c900a6093c3578207027e08a42cb854f0952129a2cbc5df09e6404c2c9c39b073e0bec158454f82e2063c2ed816f00ee079c27b854f0b2610c40488093233d153e8dd84310b2e051c1a2814c89530dd492987db07460d2c0cc807701ee13cc5b1413f8d5e352c09f894d2121129e4f18a25193a272224ec9db04864f72231c3eb1202287451f89db08de2afc3da909c827f1abc4a68321027d11864f0809b13f10c8616b83da856b030c37b85e30bce093c03b426985ae0e72127c6af0462253416b813f87320f7496592cd0fce4b2a09cc01502de177a098ca2514c201bc53c4117a36229c2061c1310f76045c098866d018613e409f846308c21c149a983d70bbe17942f88019027205cc04b91c7269504e6098811713022ad2098c0c3027e13e4230866d022e2ad409c843302621efc12785c725b5093e231846108661b249d688070e06200c0058753049d04c6061813f07ae13e4230866d022e177c2f8801908c6129c78984330262486c0b9809704d2471c96d4269818604fc1eb84f908c219b408b85df003217c40988173012a17947898463094e486c55a826915520b449fb426988c61c0c230801b08661b248c682b5251e002c1e89109040e1a8c9384131818604fc1eb84f908c219b408b85df156a47f47898139079646840b781310e1218142928015062a09a2098c0c3027e0f5c27c84610cda045c2ef816f156a0f2c8fe8f13027204c43ef424fa31a125c9368c0327aa1a8a098c7971ef1045e0618433022e1efc9b6813909f2030c09f84610cda311c78981170bce01dc1eb85df02de46845968bb3101a00543bd8802822f13e4061813f0cda311c2f383d708c6129c7898433022e486c9b6411789f2030c09f866d188e179c03b83d723422cb406184f9027e118c381811707ae19b462385e700ee468421991a523e64e54601901c822f13e4061813f07ae11843368c470bce01dc8d08463094e3c4c09c84330b322cb42ef811700361b2438191a504a247cc2548797171204c467f91bd232d04fe12787bb093a1794061813f1fda1134336824f0be210b42ef8da10f7a13e49a986fb003205cc04a8321003606d404b8ab50d4a471c15a82d907a203e491780530f96051c9c38fc2893b093c3dd84f90cda030c09f8fed085a093c9a986fb00321b242ef818f02e6025c8e3937926ca494a13dc7cb0f8a153a127c49d049e2ad409f8fed04f6171e5498aa905a22aea13dc49d027e3fb422681390cda030c12785f10bca10b42ef8da1003205cc0da87bf0b8e1c3c2de8095012e054455a801b0d4a10cc15a878510061f748bf82d901f209ec0a38d37107a28344e289f707be416a69bd215244e0f7c6018c2913d5171e22684330d921bdc9d6880710061d4c6b78496893b1f0427c86a5027e3fb4216844d049e00642f8866d0bbe05cc04b81b51b4205442f2842b0186486c2e3849d01f23fbc0a286f7238e20743ef83a309460e2433cc3f51eb1128e5048bb9142105160298144893b0f449cd424f827e030c12787bf08664db224bc9d3013a28fa127c13f1fda10b433685df0032063c0b9809701861134352824f0e1e471c0c7924f1fd245fc9b292e72521093e09f8fed085a19b42ef8019031e05cc0da80c309f2182c03b844d08561a9421986f7049e3b6c5498aa90f320b44342936d09f2063c30585a5202e4dd493b424f8bbe063c0b98095012e10cc3c4936d09f2063c30580771b42166433c86770b4a1eb480b927705aa4dd209fc13f0f7604e469b8ab51a5e04e469b8ab51eaa176c09f84971a6e030c251849d156a0f2c33684f902722aec1cc8525053a093a24bcd37156a04fc2f28497018619b427c8139249a11742a9842b0bbe05bc1e58abb1ef34ebc1cc4d37827e125c06184f9027210cc8bc844d0f7e3de469b91b92336182a8dcc5e7236e01da8bcc13f092e1a94061866d09f210cc926845d0e1e00642ef818f00ee46843df9179202645fa8bcd179173e499209fc4970d4a030c33684f9027e1be4767924d0032177c0c78077234246b44c091b8a37f391c9d251b98f7a4b1a8d6d013128104fe24b92df027d093e226843318ba46b437e844d094e1a948dd824f275104fe27c8139027e01dc8cdc169201904fe24b866d027204fc24e84a3236e18148cd93c50a49466e09c8497027e11348db8f79018619b427c843318ba466c69b51ada35a05bc9f6808ea35b004c9529116a3371bf422684a7237646e48e44d37a546499209fc66d018613e4038924d08ba125c8d08019085604fc9da48e190a229da24bc0c30cda13e409c86f30dee1bd424b924d08ba006c215900d176609440c7816f002a01dc3bd83171a6d125e35280c30cda13e437a924d08ba006421585df031e05bc03b813f092e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d644d287b515e5377693e938719a3282c4e680ab1411306662d85950186306263fc74515612bce4a1897f139a1d644d28243208a0ff43f2869106c21b142c3850b15e5316e2ca8c5b027e31fc7f783f50fce398c6ee83b117e132062378c8119c531fe09f85952709316e9ac8595827e030c37b859507f628444f18c7f0d5e08c411490af099e135c03b88f502ce03a406480fd18b531fe53f8a11018627ec19283b10d5e33cc4fd4c5b86563f621fdc0c307f616543578231027e08a437a86f70d92081c85784d7099e01dc63f8cd1119e37340b380e918b5334685784cf00ee135c1038e9118ff27f44e688c902ce03a412180c90f820444131804513652a465488ae687f704fc2ca86f701861b241fd4597835e165a593c84b15b71a4c757496d848233421fdc3fb12da2a7a1fdcfef15f6250c4bf89cd13ca090c55f836107f62b6c4b6c75312d92b6e3f286c11de21b144c48691179202c4340ca91067d165e0d2812c8b2b04fc37b9379027e1bdc3648dfa86f70ecc1da837b1c2e36fa289c4e100ed127693e87e6872b0fac53e434388de2e8c36185550f45093e20083ff0022093a15aca9d0741093e1ee83ff08024afa04ec6f50dee04fc06186c90d5e081c04e824f046208a486582b507460d1c1a183950fe60e843df81bd0d0212743ed85130a7b288c2378a448a271f6c4f08a230d1e42721cac3950fe2165a15ac59302e2176c3df87f307320ac404c8091090a10c2127c80d0dee253412790cb1a961fcc1cc424f8dee0b5c3f988f0813b030c35786f7027e1b2415a82310452144c80984f709e6093c29e83ff08020c743d6875315b61de42ca801111d20274467453d8dea1bdc36483a102e217640b788030f7e1d4c3bd8779092e39d41218c7e8a27164c0b485d900ee13dc28983ff0ffa483a289c39910061dec15842b58dee04fc4a682b50a2608cc8658d4b073e0e640b483ff23ea01dc18e87790a7a1eb2289c6f7129a04fc16982d7044e12a481888f107ba0ffc2009283002a1de426887ad0a26370a15ac6f7129a25d416982d720620e641ee83ff08022c9c95f413f818604fc15a86af08c640144868e15956a4ab48db490d8dee1e5c70a42b5827e030c35782b50a3708b455a42b5827e030c35782b51db61abc231823305ae4ac215ac13f01861abc15a8a730d1e3b6c364813f21b61bdc06186af08c627ec37a8a2514c2278c4a6823305ae1f7c81885eb0f3e1e5c47a8a37156e243428d9018921b253411982d7206223d47e1890ca033106c49789ab09f61344292846508fe1b0c5238e47133a186c5d142b5818604fc35782b51db7089c55a454f8fd2240493f42b58dee04fc06186af08c6253411982d720622e0c15a446384622ad215ac0c3027e1abc86d86f50dee1b2411982d70fbe17ac3cf8797056a23a447288bf112e233c49488e3126a26645f2890107de20b42a742b588c60ad4486c23305a62534134816f279d118e268852508fe118a09fc0c3027e40648bc890d212223d48ce8edaa2f3329c1569029099e1354392822700ee1e1c0b48c132739243680c813f018645e4357822f046208a4486919d21223b6c8cd93890126023c04889752196133c83e860aa2f3406409f9179233b00ac2eb91c6a337424476d9389125a133c26a82ad233608128bcd019027e030c35790911db645e4496938914ee0ab411384cf0eb201dc3f383dd1fc945e6061813f20321abc8488edb271245e426784d5055a466e113872500ee1e1c6098fe49db705c47f485df255a304c26784d500ee3b6c008517981863dc4848c4d708621c8c29091c6a053329c156820509aa1c941808786a033406409f924ea03304fc9ac4fed845a1aba7f4c1711eaa0e6c2ef90cb12ea066c7bcc4f30c152a760b4832088932a74049413f81861b2437b86f5027e129c69b8449224228947bc860d0c9a291c2378efd0ea625827bcc4a71a6e44840b78f790d5e08c411485df099e135c03b900d1db623d27bcc4a71a6e44840b78fc3273a3de27e1c3dd25953de63578269929a09a41194449889204fc37b80c31ef21abc118822925f6183469b84a7002a004492c83dd272605a41e3839a9ef325a43928f138ea62e3276dc1c31db539ce0cd839e930300447394449827e1bd437b80c30d9211243578207046208a43e08d37094e26044f08a23181605bc12185df1936133c26b89c700ee023c0898edb83320322765c55518e91126224813e9adf1c9415289749a6f1ddc7c8498192ea129c34c87db05960e8c688898102de177c1cf84cf0e4215349a44d11982634424c0c97521961c443c5801500223d2c83e88bf006220b4693860b22c613843a9874d0fce23341fd883a92eb178c94e44498dee030c2244845a05208ca253c4d50eea1c8a224c6af129a3254392413f894e1bd451286f714e604fc06186c912ea4d3c2b4868f13c625bc49789ab0c1a1a642e4857f0c6e19243268a6122420b6c6f28243213a474428684690ea621148a389c9008a11241328527060e46724bac60d12ea4f6c52349758d92278c347915914fe25bc49789ab0c1a18dc53087db0cc61cf40e99000894f129c09f86f50dee1b2430687e50fd22d6c3b1899b123e287451f89db1daa11bc66b8d371745129e37a813f0c1a18dc3f287630fd21f94177933512be247c5388a1d12ea) (q (ReplayFast.packedGroup 6 0x1b61f6806ca5471db423a86bea53b129c00a528f952e14e40e9866495e7329c0b8892092771e0404689a312ce249c3b78a97156205ec305401f803e17ac09f893b15e64a0e4f88fd9973e29a2579c13f12762bcc00f85e101861c3454489bf14ae29a42f48e99140e1e041ee92829277007c2f58b5f003e17843648fd913c2275c4bb893b11f6485293ac33313413f66061813f0e1a2bcc00f85e10f161b2494783eb206e49647ec9274a5232e7c4f24fd98e222a247ec52598142028c20b4fd9a4b21a1c9138b032522297c4e391b71fb14a463a48b1d0c562812947c3eb25072bcc00f87e70ea649fe84790caa4e7004473a526d9f2a37fa934c4ff0d7d40ae55a856f0cc6198415b902aa2db02a4697916c9b7f3be46df479f8f3e12ba90dc0c5069d007e00f8b5e8f03404c054c39b073205a48cf401f827e2bcc38680a9003e17943c5878111f624ec4bb89d113ae486c4e6838107d62a7c3b790371c6b187c30e8a9710aa46ec8cd8061000646dc06e8e34a4372ad415283cb2062129c688839f02de39d28ddc7e70ede2a5c41d8ab1110a0c4c7d247818d9217943c08a2b130e1f64388878b07d640dc7ec8a2b0c32289c343860d236e26dc2d391baa36f076c82a4fd98c3e496434392270c3a2a5c5e3c8bd0e9d1e062f28e430d92179424487810d0e489c5819037178e46da3c0c5e50d9212247ec91b7166a1e028dbc3dd07ca28146978ab48f031b2492c8687244e2c0c8db401f81521b2400f88fb127625dc4f0878113ae48563a4905d0e9618aa3c0c9d10cba25dc49d88fb0f161b242e48213a0ba1d2448c874b233a210c5588b35111a2a5c18981a5082d007e00f80a9027e084c38642c58a7219a2109c6c909121e2c3c089a7146a297c7ec8213058a3e023c0ce430e961d2436492590d0e489c58184890f0228ac30e861f152e20ec55888b30a721f6c0c286688f031d2c36492590d0e489c58184890b921e047ecd2590d0e489c58186190c3a187c8cd92151095390e05280a10cd2264a3c0d19d1fb118ae30e861f2435007e09f870d01522bcc364801f0bc649a472192590f0218aa92cc2410ede413a3c0c3dd25ce404c1cc8cf707360a9411a8781069d18ae34392271606183481b9259148a18ac51a8a451f8618b47d08ab29f8728d422192649c871b247e18e42a4d3028c04f86c904cb090c1324fc38d9241743a5865d0b92467459a874b0d921a1c9138fc2a33f0a9403b4e438e9241743a58b030d0e390c59a8987244e467c513862d24372a5c48c8ab0a33f183492c4e438d0e467a00fc6c90d0e489c58187110f16390c90d89f9003e28d290dc6c90d0e489c90d8caca44f00e401b86c2a437172432e874b233a2cd482e8fc396063f0a8cec6870e92417458187e30362413c35f80370a16424a721ce4312f5424e8ce8830995b2e7c4f440a9827e2bcc38689d901520d94452c945140d0d9655a82a507962aa481888db19ee129c69b839f037e004a054ca69145a256c4cb891b0d9222943d98d730152295c30e861f0fb615b42b78a97059613b484940a99ae61a4c34887b30b920d94054850f19590d963da81b1035e1f9c35c836481531974516895b132e246c244883110962104913889d105221cc02f8063088e15c406780a8914b28b44ad899712361c44244878b0d92486c52b86190c3a187c3ed82cb18561dbc043884b152e234c452874d203213b472d521b8b921b2448d899712b628b432e921b0fce1dbc59a9269244e410e1869042a4d3183451e92598b4246ea913ca2d12b6265c48d919d09da49b290dc7e303623bc436086bf0482142c4c488311c9a26843dc80b517e932b62858caca42b229480c4af395e62d7a710cab111263882907c2cf170d47763a5874900db24640364af39772276c09f8a63123e257c4cd918d0e1a12243648af30bca29642f58a2f0c3e187430c8bc70fce1dbc42588a5203240dc72e51b7848624747e14bc78c3e18743f183ed1de2466c4258213058a0b2c41b8267178e0122579ca7113b61b24579860d0bc2296430c8a3f13b646dc4ed86c90b3a46ee12186c306c646e623280fd0b3146de364919f8fc630aa8cec62d152e45e4558519b8c3e39727e1cabf04860cb47e151799f3e1f6a579ca2f20ba1d2c48f895f13362bcc7eccb351fb14066003823d08ee1b0a7ecc24319123f0e1b181af1cb92bce517891f12be266c3f18af29db707643344e9b8a1616042128476933b030c544401f842a1a8c21d84ed1b66007c3b68e9b07de267274dc83b119a1d3c02f8f95065237624ced0370e9e2334469883b108600a41dc8414803f0854351843b1b663bc435f86c10fca1f9c28581b113122674726801e9c2f036c1dc83409bbb1ce41724b6985ca1c7a579c7e50d7e3bc43f3850b036239722cacc2b13b10fee3b18a08827f0fec2ca80c3027e1abc508820708c62eb44fd43fb81861654357851b0186165457986af07f604fc95883a316d20b5c11483d1099e42ba62dca9f13fd30661958c2917ae069c05c8a9a95e70fec09f927d153e128a2cac13f26aa2bcc2ca8a750eb204fc54f8a0c951316c45444af398b604fc2ca80c30d92306424486fd15e6377454f8b5f0fc61d4c19590910d5e1c94391823104520a2c4c284cf071e024403b815101d23a6c0644dfb8d221afa579ca0b139a) (ReplayFast.packedGroup 6 0x83c24d812701b937765028993145620c42208bf7035615b410387b707120e3c1d1907a9b7f18343438ccd0e22286450989fd156a2a7c15b861f0c3a260c343922716061f643c5876f092a2a5c45388d51b7e279c19287b91d3639345a681ef0d4613b43a74dbf8ede1f8c15b898304ae1e2c19a8e34999b1e6c55a83cb06360a949a492f9206224d249dcad10d850296052809f131611bc24c4351867215c209acb5f027e04d45338a7b1ada04d49628351219604d400f8351199a283453d813f14ce0adc2f08a5d0e92268c4b38927127533f6125904e999b4b3c8654351826a49ec09a8a7b06a2333262cc44118b133365cf89f695e715d42b680db179d0d4600f8135027e299c53d87490e960d4249dc61d0c3e3be46df8bab199a1f9a1bdc2a520624d2449043518c1a1e6c96f8a5d0c3a187c49d84cf15e6177a09ac13f003e1c0c36485c9026a46341bd8135027e463400f87030d9217241a889a714e2288c90e84c397ca266448082eb0a162624234887d11562eec1fa8ddc86a30d4409a84c3003d337e1e293048987130c39a874b0d92266c4af891f14121d2482e85e127d2187430f8ef91565130e86587350f1646c403a82b704ae08ac92e80cb01e21cd44cd895f123e0fac4e08749166a46ec0d78cde86a304d409f918d003e1c0c36485c906a20dee48d899712b646a450d8a6314d22f944cc890105d6142c234898910fa22ac3ed873d0e760dec2618b6886a304d409f918d003e1c0c12b878b0d920d44495896b134e29c45118a3517ca26644808bf70882396a1a8ccfd06a24fa439a88e71336257c90a43518cba0d4272dc2eb03de396c4c44e73845645fa494c2eb0a1606c441843518b921cd44cd895f123e084c5174135826a0d4409f8cdc826b04d41a88711003e1c0c12b878b0d92432c4948a23146a1a1c5fb82c91ce60cd44684e73946a288c3438bf70592110450789a712d624ac2e48e7314be187430f856d1ccb1edc2ad8f8b03de07c482787e30ede0e3c1c3884103023992739ca3514461a1c5fb82c90b92197490d492986a204d4364892912ea1f6c1658e729d8f129c76380129253007c1a881352126183449487db07464464267807704eb066413a91eca233177c062930284eb09d41a5509380364462494c3510fb61b2400f8703026a25d484983b50e920b2c1d189290c3a187c9a9822123da08848bf5353806222fc44b93969253286448b8a2b1326255c4948441175607b4701856ca1272814481894312fe4852763c777055104d61a8813f026a337693c8a68826b0adc0618351003e1c0c36490930bc24d4c5118a5f232a1a1c30c861d0c3e2ff409a89f919ba24b40578a0f064a269c4b5892b25ce2a7c1ae8d970ede2ed435e8a9b152e10dc7638ab099bb38943a992e70fcd04d61159147138e04d449680eb069e4b9c66e4bfd89ae2ff42184135826a38929a9c3512126178415b801f0d924d4c739c7db0e924d7c30e861f1ce620941da897b11fe24fc9cb4e73920639ca9afca05104a27ba739c9e5128625fc73953538456307c620831b01861b249a984d708621c8c2328753169d424e84984a8a6a7307c8b59349843e0a8c16c5093856e0d44388801f0e06095c3c586c921264dcc468c92b12d6288c51a89f90d0e11045fb856d041e156c2ac88291c06234441985750e9e03649a4534b808e126a8cec0e5203d424e2e486c9003e095c3818351056e197419a921b04560c6c60f919d05b20a7c25390930029486e495896b134e288c51a8a0f0d0e11045fb8c030ada1edc7c581ef03e2413c3f1850f0ede0e3c0d58830a33b08ac32e831b056e18342e48c1f05b20a8c14f916b2436177c26a80112127067499892250d0e489c82e8b030e9211047949093233a2cd2912cb1d13f90d4609f835114d2007c9128f7ea5f7133c653522594d218343cd92cf25be46043ed83a326a60ab415588db02e2177c58d9075099e238e0cc807686a3007c38186c906a2178486582a52696183486592cf06360a9403a82b70f36238c0b88fe92062177c16b84d510321534424907501ce095413f48e39252238c0188897117e24b430e861f0e9239ce695939686a31b2400f870325f60d443439227160618343cd8e73055a0aac912860b099e177c0b888e3126a24a447288bf125a187430f8bf720ba1d2c1078e5ca44b06640b485df09aa41d47e5cfcb11c541d67f49075002139ce739935f0c1539ce0b48e7286a318341a8879b89ae129c69b813886a3007c97d84a9244a1e6c138827906a201cc8b1435180ee404c0cc8350a147428c03b5353a2be0e6426783dd16ba1c9a912d2fb09524db415582ad25f62064364801f0e061a1c9138b030c1a12a491284cf09ee177c3d6877526a5489603b922502d2177a912c13f09aa1c842a69224a6db457c9afc4cf0e514d4e0b8816f1e96302c45f9214a2bf457c03b52fb803e1c0c36492df12ea1a1c18d92faa697087c71282050ea608e48ae52fb854a2aa497d82b704ae24ac4b589a7144628d44fc8bf708824be4107856d07461edc7018e1d173a20cc5d59349808e13ac24d52fb995a307c97cc2d92062081c10f8bf711c94b7e2f192df04e209e480a52cf878a0c6c96752dfa02625d4967c2a504560b62966cded257f198455884ff116a4a3a952cd6b194a2482553c329154d))) (q (q (ReplayFast.packedGroup 6 0x269c4fc8327154d24a62bf86870cba1724913821314ee269c3ac893d16961f9c49487e484271cfc3ed83bb13e9030609f80c1042633720c9d31d14ed06460c881930695084e2e486c9003e04fc384865d018233ac12b8b5f042629dc3ac931684271a1c9138b030e7e267c1094b1b93662c744e340c1827e007c38480c10bba178c24e9013202a49741ee83671fd20e6c0b480f68bbb08ac4ba40c18bce178c4ba901304560a94818917e803f17742f5801f1ce61c0c51282570bba2c6c306813f14d61a1c53e896f125e26ac3648a37088217945308bf71bda37941648bab107e20dc61a89fb041e380c2b880d301b2030261ac5dd0bca30d471a4e738bba17ac2ee85e51ce638d671a85dc9ce7007c09f86c9146e30d473989fa986b177458d83c9156a175c8d08c348bbb007c53f85dd27e53d2e05b80de8bbb1b2400f813f14d62c6c30685dd0e0628947a58a6114fe1a1c40c896f125e26ac7df89fb07761d2c85c8a4723b62e8c76a800f0ac23bda85cc73514e61924326912106321ddc15587ad1d1e1c9a7dfca6b0c1a1c0c5128a7f0e923efc86592cf2349406660889c89f7f298453f892f135628dc6f68441173e30443a5883f234e15d442b8f798ab603727a5c01f0bba1c0c5128b1b0c1a18dc5238c250bc228da794c76515a1177600f9355027e1c34244801f14fe2c6c535878b0d921d2c2ee8a610c1a1a1c49789ab0e9237b43308ab1116a14e428192688bbb29fc31c863d2242359c2f18e9320261772749cb9f13f517762f182ab073e457c2ee83649ce729ac4f182150d0e0c8c1724e1797562f4e7018bd315552d8e11a820126d92c6e00f813f14d61a1c5b18e171ce617ac2f78ab50bca0f4415b8b1a9ce72d8c85c8e1796c6179470b8e35803e04fc53586870bd62ad415b8e35163539965d58ab1107622d40e982c4963729843648a37142225bc49789ab13f648bc1d28325156e36145d68e1f0e062e744d4820f144a2c6c7498af29c6b29f451b82b7142229ac343896f125e0cd4732870d144a095c2208bf70ada3d647c581ef1b01385e5b1801f1c6a30d600f8a73027e29ac343896f125e26ac3c586c90bd617bc55a85f10bca28dc15b8a610e6e39cc4fd8ab722a6289438189e3186a08548ac843b1e96385c3438bab156237644508aab116a4a3c30d90189ce7007c51b813f14d61f64739839b073e0f74167925d019615bc2ba87b70882289438191ea9ce7007c09f8a6b06ee28dc15b8737066a3ca4343815102e23de4739870c9ef30cd436482b706ee25bc49789ab0f16122438189e322b23d2c7bc81d90312105406583dd19fd3de65d58ab11c4220ec45a81b1251d3d2e3b286bf0a164b32794c68712de24bc4d5878b0d92224c6f68f9f030e07642b785750cd211042808539144a22cc38188a11c0640644f14e35956a38d474fc7970fbd2d8e00f8a7f183e007c09f8b629ccb1c0c9b34b6394fe469458e8a111cca1e6c7948ec71d3e23d426a8b629e5305bc79490cb1e870a941cf4f2982de0e6c1cf81c3055a23d406485df03323de274fcec7224223d415590309ccb25d471a82a50eea1ddc890816f073d38d6152879b1c4a40c447a4e0d85f60e6a62cc29d0731130e10a82e486f700547a543658eee35fa172ce0d0f71007e1b2801f246504d643d82e4803f04d4364813f003e1c0c1b2918d04ae17242f78ab50bca17ac15b8c5924961f6412b878b0b92489c261933519f21fa45ad8a1d14b228bc504837b1d3d130e9138e351f7e11045fb8f290ada130c3db9227160629645048f430c3a187c19a8e6498b346341bb8c59132e46a450d8a6314ae1f9c8e886bf19f218741758469131221f44558f9d85ca2eea62ccb03244e3e7499a8cf9143a29645178de508822fdc62c8575040e27cc065925c9f3b489c71a8f9d1f7f28bc4c384c29f3b489c581844117ee3ca42ba856d040e032c3db89311e86130e3b184c29e8711042ba8a5913e6316406c8b1b1d2714bc41a934a9c6b260c50e8a19142624044cc8be50c32187430f82eb092a229c23b8e9b025537762eb91a08acf2ac44438a9706262eda1b2c36516bd0dee42a88bd1c690d9609a836506f617948c1437b827e0d945338135003e183455a837b141a2a7c3068ab50bca297430f861d0bde1a1c4d189670ea61f8c3b78e2510822a5c435837b141a1c0c51085eb146611044b389270d92159c4fb832516371ee47ce86a28acf0dec50685c907a22c54115910905160a7c195838f070e05441d48b1b0bbe056c4c084d7015e023a1bdc31b0f360f2c1bd4365827e04d42f5801f0ace28b41b285e523010d962f28365140e15fc8b98a570c3e18743f18ddc9cb70e942094ddd92b6265c48d832b183643347a18e928acf17ac2b34dbf94020c944f54ccd940a0c944f745678bca030c38186c90ace36fc30c8a2b0882300a2b3cdbf0c1a1a1c666922716062ff42b387e70d7e413c0d882eb0a16316c2208bf71e5215b40f78fbe8acf2ad418d8687244e1c442e487530fc6143c3b78e251bba187c7508ab5056e1a1c9138b030fb21e2c2e48841092a2a5c42c88d51c6a27fc49a80af1cb627a419287b90ace10dc23484930a5e1d3a72dcab5056e17bc12b878b07a208ac1a48367237646dc4db4e358d0e489c581844117ee15b42ba874f0ab63934030852f20aa) (ReplayFast.packedGroup 6 0x266c4af891f14b244a43a48ff304962be21eac7a10bca3974381801f07aa1e842f586c904ea463455a8b150f7e3fbc99d84c3185e425e5168ec793d236144e844c39fde281c4ff89cd0986279272ec01f07aa1e84364870d0f7e39743278651212e3b1a87dca2d184a28f2860ca13142a43a44f350978ea61dec0098011002a445c472880111b5397600f83d50f7e1c343d085eb0d9209d48c68ab5056e2c547f78bf31d8e1d4c72e8a1b161628f272ecafb17fa30bc4c5894f147e27ac8a98a1497fb289c4008a1297e7025c04c87790806200a468d2c9002a2fca3d0c275253e007c1ea88d10f7e2ff431d8275231a1b2484b8a69141e28d45118a450aaa2bdc40087530f412ff62f088d184ea007c46882ff0f7e4ac45fe8e5c91a3425c5fe8275231a425c364801f07aa1efc5228a71141e1c345118b0b0ea61d9486585e906361e8432788d08f43269c4b5892b10060f743d04f2f864a0e9471187b9001e3cba452c8a513b1425e13a82fea0fb296460889c09cbb28d42aa8a691582288a5e9ca59138224160ed890487ab09d400f8807101a46343c586c907aa0bfc495896b134e29a45078a5f14e228d439b8f21148a49942aa844108761ee457b8a2306620ccc3818bd31792278445991590e724a3c30d8e5c9e431efc00f4bfd8e0649da1eac3d504ea007c40382ff141e1efc93b8a4506560f7c56189c701e20d9c86047a186563c8463d43d5803e201c3d08275231a0f5436482ff125625ac4d38a69141e27e453883a51b0a2eb4192873913c2081c38191dd22a628d486582d9051643ea4b0c01320f90e5e6b5809084eb425c13a427f8ee6258213ac01f04fe3cf43b9839704ea17ac39285e121960b343d691a71cd509fe3649097242a09d400f870d100e1e841cb80c30ee6432c2f48e2522124adc9668a69141e27e434383a5064a2eb45fe833d040e4bfc0b180cb04fd4b3613a909726e509fe0648255021e09fa95bc4a7250b004400a92fea2130e5c865909704ea007c40383d52212081c9b98a0f175a27e2884c29f2211485600f880704ea425c8d3c703263942ae3b9927ea12f0e5c90a90ca99330eec64c4e6b9cd6193c2a64f3d80e64be2735c773100642ac2538e6a872f007c95c83969d8f2ad42f7831b11a315343d64397803e3b1c3df92b7259a1c0c13a839725624774468860d26e64d12468c7730f7e1c0c2de88031826469c0cc9284872f1b24966870304ea007c3b98ec70f7e4adc12b87110f1618ec2f1880321561c9460984d7072e3cf484b82b71c4a4bfc06480cb25be234453452df9c362fd49984ec7a56e4b343818275003e201c40691dd25be1fc47635345984a28d2763c7730f7e1c8c95884d7099e176c3058199032a4d1407e80c903923b1c97f5345a6e63b2c51a52df8fe6007a95bc01f256e4ae696f8ab4a56f09d400f877326a64adc401864f0ca234dc9a252b787fe100476392b7094e4ae49c85353901a1fcc3b98d6b1a960e6415593530c9e194400a80111f954d4e3b98d6b0f363fa47e553459d124bf65cf8c0aa59b4b3455a827525fa4c769b99276a5fb4b3455a8275259a007c4ba8d4b0ee6129c391824f09e602a2966c01f259a4b7e3b9872505a22fba966c01f0e1a12a43b9880d0a964bf213ac275259a4b7c98bc07121954b7e00f92df25f301d49c852df80ee4b3c3b98cdd1d6e08ac7128723069e135c07592fea59b09d4865801f04ea1dcc75b8725059e30ea958d24b148949a640b89fea4972c745005233907e486e5518c7aa42b4adc00f4275803e09d466ec807214d2e1e20091f5002a004449a427599ba007c5c382750e1947769128a2284eb469c0cd8274a3b7044401e51bb8b8212ba5c3c70319ba007c2548773234e06640cd8725170e0d3a8d3c4a927213b761d187db181524e66d689390e962bdc85d4cdd803e20343b9863b0f7e200c2f2872512ea33741528d95a66228d21cbc163072e100a66ec28b07ba17944ba82d1054a0b3c1a780cb0ade1edc2aa91c1070e0eac5224bb5976a2eaa5aac75d0f1a3b7454b413f854a0be4060caa911e9007e5aa8cdd027e007c060881d1b29466e06989a89b2b36545358a79214e27ec4b7892f13562ad48028ab7056e284470f8bad230726a4107874115e544660d081dc96ab04fc00f80c116aa17945328759103a2a7c8028a06a1d315546d350b987d231ea7dfcbb9138138d662a85510a2e1c8a17cc2a52061080e17c820304a92f862398ad096ab38d4060801f0d9217ac55a85e5056e3efc1d183cb17c23fbc57d8b550eb22f864cf892312c627d45188a0b0d0e0f9419282e50f72083c7268be11cb53efe00f92b101812d567878a9f128628144ff904f07d633ec618824b16a90c5647683150e4a1ca428e87869ce70f941d2832517e12d565aa919a9c6b030400f8cdd186933ae9a2936299bb17940604c35903a429a5a5c551095d2c0e1158076818304fc00f80c123d12a9e2c6847315360d82494c3390d45084e15682048183030400f813f0426246c4cb895b14ca29a452b87590e8e1f9c3f2874507da18aa109c6c911c21cfc4cf892312c6296c90a8b5b042503062f08b830181084e58187e50fd21d643b7899f23ba29da060c0c1027e4a0c060801f0d9233ac3438975056e24a487485551806009c221843b17ea489c34382130f72)) (q (ReplayFast.packedGroup 6 0x3a406480fd23ba4ac476592689f8709d437b80c3003e1b243df8ea31f86454e5078a7113c24b7c5224fc3803e09d471091531f854b7e347891ca2a7454c0619264a54b06bc0fc52719fd6378c3ed8cc10d1e11bc58e86c304862732932d10f12e9454e37b80c30f7e0f74751933b1fde41f683e920121653f0e710801f1f8609d2870c4f30bbd42ce4ff87a31b0141f65a889db0f6a2afa7e1c0c31d461b243df86f512721bdc8ee92b10fb64aa499982cb1982009c2768acf0d1e1d9c3b292270686246430d8ab29d471dcc5e94e2184ea1bdc93b8275018635b6865910f26e52f4e6098b918e4a26143574275803e2e4477b8275003e2e445e988471a6e46ba5e9c275003e2e4453d8a671c423fa45e98797254a35b2710c01f04ea2e441ff8401130229ec53384a71ad9385e3438bca972309d45c88a67003e1efc2f586871a13290c5198555179628325e9c8030ee635b25c8c27514f6299c39a827514f6283400f8a6f0ee60f7c19583ab1d452d465178a3f20ee28224b8c3311c2d2476121832b16a116563b286c30acf0cac3dc855f0ac22b4454d861b19ad130e39a8c0a87ab2e44401427584ea463400f86c9123a1efc2618567214e0f542ca89711236265c4ad8a2d147a29a4617891925f21c0c4ec897504860adc361873b08e642ca4b8c595003e0f5431d891d0986429c2b387bf04ea4634364897112ea0adc39a892b12d6269c51a8a4513c23f0c9328c2b08761d4c401878307ba2a8c7d0883e92e3165400f891d0986429c2b387bf0e064b7a49cc0a51305165600f891d0986429c2b387bf04ea4634531899b12be247c5178a3f14e21d243a59361087624648598c2e87ab007c48e84c3214e159c3df8275231a1b244b8870312720f54306933517a6246c4ad89d9145a28f42ca927122b21554606876515c22bc40858aa310952f4e3068735266a4384495896b146a297c4f08fc30aaa30346f691590e722bdc0858ab287ab24e44b887030912159c364891d09860cd41ea8275231a1e2c8538bd31236265c4ad89d914ae165453491590eca1f6c48c82cb27252f4e00f86c90f7e0ddc39a90e1125625ac4d38a3514be27847e1855522b21ce46158af70ea6200c1ee8fa11c4124e64b887030912159c364801f123a130c3df82750f16429c49c49718ace1b2400f87bf04ea463497c8275003e24743df85671a12130c85392de8acf178400f85eb07aa130c3df8275231a1b245e985670c1a454c381933520fa246c4ec8a3d04864564361897115e2162c196832f253d454e364870d22a64cd448d92ec8acf2f4c00f891d0bd60f5426187bf04ea46343c586c90ace1c0c83e891b132e276451e9159048630ac361875312e2200c57883dd065a0cbc1b1929f8216268283ec0c315120dd49aa873520f9159e364870d04ae454c48d899712b6286c5348a57147a2b3c3b3876512321f6c165873b0acd454e86585e90e6a08ac66f925d06ce41f6065921497a7007c2f584c30f7e0f5413a878b14c6266c4af891f14b228fc53880c317a612243818a8913b641f44e0861b0c2e076c3a591b70cd214e445988b510762ac41848f4e97a728fc38690cb0bd208ac66f925d06ce032c5e951098026005446d4f7f8e722ac2261c01f0f7e0f5413a84c30e063dfc9ba81169eff3bdc00f44c3803e0f542618ef7956a0f2c5f74d0994c628bc50e844126c1130e36484c304ea454a261c6c909861c0c00f85eb04ea3422261c5e1003e1efc2f58275231a1b24261860d266a442494f860d266a489c39a891b1436295c51e89f11daa11bc5d183bb0d86158439e800f1ded130e364801f123a17ac3df8275231a3dfc5318a7114b2287451f88010ea61d2c40183dd2212185c26150fba1f6286a976ca1b147a24ee585846f1daa335c3b2893aa53f24ac51189f9148a4bbc77f846f1d163b542b087651751442699a918d14c629c44af891f14b2287451f846f0e963b545d186c30ac24bb248ec01f100e203413a918d0f161b2488484890e064d4c94f87bf1272247448d899712b627645348a2d14ae28f42ca9159048615543ed81b3180a24649c9c73b1cc9247600f880d0e06201c3648735125625ac4d38a3514be29147e189e122b2090c361891d08e630bc61f832d1546268441f861b1bd924e68c68a6314e2266c48f8a59145e276c51f87490aaa1d2c12189390d86161c1b1891907ce3d1294fc703018620344038a8906ea1efc94f935592b20d3411290caa6a74424381801f100e09d43648d09a6a646343df935513b228f44f883231a114dd694193558e6a27e452289e106461e0a9a9ca7113e64bfe1dd93aaa5f3286c5168a3d08de155476592b78d860d5c3dc5109803e201c4068275231a1b2488492b70f7e4b7c48d899712b6286c5348a2d14ae49c451e90fb0fb6246421e8b0b0c36185c16593c0a5bf1cd451a8a2308824992966c24906b94ade5318a2f143a11043df9360a2a7463494181170e6a24ac4b589a7146a288c4fc873922a54426386801f101a201c1ea8275219617a479091090456337c92e8367253f032c8d392150e6a4a3e52b8a3d120a26fa90aca5f148a24144e351a797a628fa884c807231a1b2408b8f7fa5061cd449589a7144627e4522880108de0c8c74587650d8639763dc855f0ac22a6a3d0c7351efd130e5318a7113e6) (ReplayFast.packedGroup 6 0x28da757c7bb04e93a9e9f48a5e9bd71cd452b43d59bd6177a13ac27501860f545068ea71d6e4cb2753c3d524f509d613a8ea7003e45fc1ea827513ee3c845218a0d064a299c2f58fe714653a9e1ea8a67013a29d47578ea6a5db036c8cd4eaf84ea2ad471283d5003e17ac5198a67141a02744d189670e46135c49087bf015e3abc52189f7074a2fd406d8c031352310a757c01f0bd617943838eaf0e114b8e8878ab4a5bf473453690f913e94b6e5d689f2a4e3276c34789d113a643a44e55265940a27fc4f28fc5136546ee28e84da99a325144ee4b51947e2b0c4e04971941627f45048f7d14010f561ea8b5101862ad4887809d07aa25c45a880c323763344357820724c948260068f2ea2631d54520507d940a280448289b296a302741ea85eb12e2007c36487bf25b646349048b5104fe0cac013907d0f7210849388555226149c651392712593252c4c38c7b144d4aa661789ea96a346345a8527188ea3112268c097003213440b985de92e30f5404e89710e12030c357820708c61b248a99265975a4df28a9ca0b139a0c448a9497187aa25c48ddc0c31d6f3fb455a497187aa179400f897107aa3adc8bfc7ef214d459614592649d6f0f5455a82b70bd6007c38885c922ca1efc3ef83a31fde41ec83e8389070e3adc19d833d03e202cc0bf88818826105416e819f1101459600f87ef12e144f634389f092e3007c1ea85eb013a1c1c757801f07aa17ac7f787bf20f641f44b84eb793e227a47f389ea92e32ad475b8970a0fb0f7c83dca0713fe3f9c5004971856e49647cf89f1127e27a447f89eb0d0e15546018fa1185e364c21d89709f3f0c945d683a51cb6081c1c3830720f53abe3df90a7003e2ad42f785f10fba08ac0618e251d5e025c2a88d1912a2023c1a7834901ca09f48dd4eaf84564c4c6a3801122fd243675b87de87ab02741ea890d2392027448683d5003e44f436487bf20fa1cbc9bd4a918a42147421880928cdf282c4fe8a01161a28221eac90d24ee007c757875307aa09d404e890d0bc2030c36487bf12ea1abc15b82311fde2a4498a8f0f0e8a1f6c1d5866e9d5f0f5413a80c30d5e1c9416789749927177c8a69310921b0f5413a80c31fda25d2063c0c721c2324a1eac09d121a0f549b291c89ceb1abc114926e921b007c3df82750dfa0f5404e936e8cdf2d644a189cd13fe3bc46178f9f22c90f5613a890d0dfa19bc00f877f0efa1d4c3648e75125625ac4d38a0f181627840ce8ef10f7e1fbc3fe8a4507aa0cac1218abf1d5e1b141f88475109539d613a890d0dfa19bc00f877f0efa1d4c061809d0d921efc73a86af130a2aa439484cf26e608a4118808f00ee05b407480c90336043c9714e75a15a005400991170022225c73a88bf0062007477c87471de21d1419589a522cb3abc41f51539f022732548ca01152227aa486c2750186027438790a90d92095c790890d0186027438786af045e4dca854cfed219519be13a809d0cde454c85486fd239142a604e866f14ee288c8a98a711e422c345224d9b8d221a4c5e489a11cf61622486ca23148a11bc53b8a5f0a6a269c4b5892b146a00b4085810502124d0c24c9345086a011c30b8a9b1066366c361466f813a09d436490a922ca1bf48a98cd11e421f6c77c866f121a0ecc01384ed06f241f4397899b12be276c51f8b5115b620fa486cfeb121a33466688a0b0eaa2822932c151071d459604e91531e424dba8a9c2750186007c04e881f17a6200a854c09d04ea030c7359364a0fb290453692df13b939ae86586af059e1c9213ac01f1cd629a413a86870f7e4faa13ace6b141e007c13a875314d21a1c4d3896b12561b2435f87bf148a3f0e23a84731e7909d67358a0f04ea0274383801f0f7e200c52283dd0656030c56189c70b622a242be89f901960e9419e4e6b813a4c2a6b6c77d1a8d2f8623a8be084eb35b45348687003e09d451a8a0f134e25ac49586c90f7e29142aa8af71cd63cf619590a89cd710ec6014d6d803e09d404e87bf1ad90f6639282d107b138860dc81c3029935b693c8c678d0e38f41a1c73f04ff47345e542758bc2027440f4117802a00448b2409d84ea007c08b8ef70686007c77b827f01390d0e364801f04ea1bdc37a8117068602743b9900f0f361c9425382ad0f7e1e5c88b8011117e00c447288cf112e24d423782430aaa00b45d181af213a1b143da86931d5e34a4287884a8f2f10047f4808e8687007c77b801f2156027208bc2750dea007c36481170c1a193c328864b0c760d0c4038bef156a17bc16a854d1c421eb21a1c01f022e18ec13a86f50c96183437b80c30d921e5c63383430ee63cf4735934698cf192c13f8d6d18cd38863a9877b222e004400980151dfe23921a1d3cd23ba4ac4347834298cf29c44f08a23267e291208bc2750186007c08b8bef156a0b5c357411784ea1bd437b80c3003e1b247e187bf0f2e200c3b98e2122a6200c3b987530f7e319c24b8de324ca045a0c5c1b503164b2208bcacf022d319e24b893918ce378a710cd6d22a51e5e00f87bf04ea1bd437b86c9101a1e5c710927723ba4ac449c8c67a4e24aa499987db004e11bc27682cb19821a3c56792270d860d0c3b387a318ce39ea486c32b20f91e5e13a80c3003e1abc3cb87bf0dea1bdc3928723121a2614167820109ae4e4404893372196)))) (q (q (q (ReplayFast.packedGroup 6 0x31f61218c7d185541060b381931ce225943dd8d4320822c449bc832b07ea4e326a1c7bb02ce20549ba8e1b247646fc1f283ab0826350c3f34e1b8b720dac3eb4b1f946e2c7c4e449659c361eec9488b9f12ca27d2820d04126ae2a7c927504194f2431c4808a6c9c3739c470d81929d631a9c354924d1d61386e0b387bb26ea410470d539186da1f5a820cdc51a1606f482088150b721f5c1b68053028e078c0f081730d4e00645ca4dc59b8a177a820d3911422279482089b2a7232f645cf89b0a6eb20542a58f2b12e939c673887bb26a729fc8ca8b5ea68b0e9476952bb8d4e1aa49268231045242ba944c6a70d5249341168223215d371692686a6963f371458f5239845e407a901c6a90d4e493482cd2d71d1b26143944e718f762c749a24dc99456289c5ba8a36959328ac51b89e91ce226da1a1c3df14563a344db41938f7a0d0c51a928902ce1eec53f8193148a29a440a880b1b92288a405c8150b6a1f5c95d905886871ef49449203068628f42aa937515924a2491c880b26a548e60b387d7140e229419593d706da4e421a1cac91c7a1a1c5648342a4072b2466c4ec788ca149c2564ac98f7a4a2491c8ec7140e4704901836b06da27947f78ac91399480e5008167136631cc4fe85b520b13b1e91c8ec707be0cac9d2836d24054e9651e9391958626fa9bac5b50b724dd450d4ec7a4723b1c3dd93a5148d3b1e9c88ec6a57720542a58b890282314c25a842b2575416640a854b0d0a06540f2809720b21ec29d2d3a5173e0da44f54ec78f7a27fc5f38a2d13fe0dac1b68ec6a4734a2440a81670fae168c58e91c1102a1f5c2da89fd0b4628042dc9238a74b3a444e94be7936e0f7c5f38a26a5131eec94453a185ae01da9cdcb6b14014e5e5b58a369b93110436788011b923b929c9c0c5031a03da944cd490f7a4a22565c7b715960d2a944d28927254d16500934514214e565608a24a72728045b58a10a7231a1c83b5289963a4a229c6c3ab17e14dfe27b87b0a6a31b744ec416782ce17ac13a493d940228ec72489b884eb09d43dd893c9acb11bc6a64cd199a2282a675c0192376177a49ec1670bca059c13a893d0f7a0d4e37986fb0df21b241a987c5214d064693e819116be2a7c675493d82ce179413a87bd127a09d43648d650e0a1c04923cfef248e4d1e5188a650d0e4d426b2cd65268d4d466178a40a68f24f413a93470dfe282c53289f51b0a27729a3c1670bca24f49a3534f944a391c5605347a45e2f8c9a3493d82ce09d4364893d0e0a4d3c757ceaf214e2044923cc8314d646046244c83a48e291c5128a3714c211bc64152478eb23824500880113f93abe40b8a0b14ca1a1c40b827e927b09d40b38817269e24f46b2cd651422281c9c689cc9acb2514657ce0913c5319e53591811ac924f65058a650d0e09fa40bc80f214d059e13a87bb04ea1ef40b38275127a1bec37c88170d924de48d192470eb2319c1d689cd195e27f2633c9e512cb38244fd493d84ea1ef413a893d0e0a49dc13a893d0e0a229440b816704ea24f4382873f141627744b289f498330f7c60c493d9d5e205c6338a7714d2288c53f8a4508de24f2633c81718ce17849a9873f26833a6453c529b8022236a8d1d35114f140b653b875914fd37c6532875914d51c2e4a4829f11da40b2336c09723450e4e51b8a47174e27220b3c393018619b40b343939d5e09d4385870502ce205c36483930f7a4d021c9c0c304ea1c143de8369102e4c5c9bf83932422088488090cb1be2453494d83d8872703ac1c990caa6ff254426884848e1709d43dd870a969701040498b4aa2e745cc535470b82ce205c3858b2ca6af49f43aa8a728e17030c40b934f04ea1c2c2d785e1151215f402785e9219603ac3e6935706920b4471a90910e5212bc26a8486a6af08948489210a42708a435741679d5e059a5c8c0132425059e13a8c670df61b240b3937f02ce09d463386fb102e493c93e93570e5e4dec5044191a74228fa0b3c27518ce205c3de82750df61be402980c30f9a1f2c848910f0d5e08a485784d5099e2e4403b8095012206440748167161e4e3e08d80c897231e1c5c8537d88822892633d34f18cd4d5616982d5069d319e13a8c67148a1eec534881714ee09d43648a7f0eb220045118705102e4e3c53f4c6784ea319c3dd9354a6eb11bc9b3cbc1137d4d5640b935394ca29ac3ac917298cf205c63351098022442274cd19316bd205e13a87bb102e28443809366902f205c13a870124ed205e13a87bb102e17843de87010de61bfc74c8a01268b2dac5024e9980a62f8c4ae934514763a644dc534587ea25144d78be786562b0a4aec0f106d616cc4ae481784ea1bcc40b8a070de61c049014817a6e609d434386ff0f7a1c043648817140227344fe824317cd205e13a8701268a4d4c37f87bd0d92378c40b894513a5205e343846f102e2c2c3a99355128a2f044d7535586d64d542f383d8a6ab11bc3439023213a27429a9c2750dfe4d3c58e9346902f155440b5347940227fc4fe934714094d3e3de8274a68f186461251bd888246f29a2ceaf04ea1c0437986ff0d921ef486e857f231a4d3c9a28b0b139e30b450e53459fce1d8c99fc46f213a276a99bc51907a94cb65238763147d4c468c68b0aa5f342244fd4fe7943a1d8c5124f21a35229aa75bca2f0ec6) (ReplayFast.packedGroup 6 0x9d453d8cad14ea15ac6a6920314cd32b60608a0d1d3228cc95c8cac9b371ecc6cd4dad804636b2640c6d919014a060269280a3df1f848f750d7802e435a770c0a11dc14a263788c9aa1431bd485048018d9e2002906c6d72419452e1b3914aa50f155c2e9526d8f164d5a5cbc5eb172d49464099169962a332285dc35f021604248b44dd98da23762797c0371e5d2cce2878b329b5b36b485d50019b5a4002923c90b2591477e37c91de923b1b6c48e507582e241d27ffc0a31ffd109e01c842699272aa46494b4b80762d2a86bd0d702f13a0e1178e82a46317949d74f8b804a3e2a905c015250d3b860108ee0a18b090c86252098d9a4172123c693048d466e4038bf299ff01d467f51598d1e456221fc6e1087d0e5e3bf83968cf30ddc33c51558c82455284cc0992131405e2bd90169fab10b47ea513f95622eac54b824715554496276844691832eb41038e23064a1b4c1d2833d01b6034c4a7898b121e39cc46086a9147923063698f95041e1d047178bab0eb623045554967874a252c4c3890b145e472c6228aaf08ea48220c8c1910182059c5198a5d148627dc19283a50ad63ab44b3868717e2299a7cbc61b19e7074c33142478eba091c36049678e220e9419285c912ce2fc667986a892cf29d41d283251466290c4d18967124e299c7cb8bf09ce71d7400686c097e30e941928555067a32e410b820f23361d045d588a9155611cc2634afd8eb62a5a263c4290b12185c263456b81822fc4519419182ce1e2c0c8856b25722bf4481897f13fe281450091c113ca284430c85891bda3724739832706522cc41f789a09ce725fc48187110fb21c2c0358a069b930fb43b787ea95fb06442b592b90f16059c6e48afd13de39cc5304afd95fa27ac88fcb6b13f52bf638887d90b920c945d68afd1c3e081c88f86a9224a387c1d2832507ca2d7c54f8c2f166a49644a78b32a24b26ac723870b14d5447e739868722493a6653e934d16bd15ae0c880c102ce15ac481897f141a27fc4a18a051402470450489e5271628444038fef1c3a3a2c74c8a070fbe2ad460182d71c953a6634786cd1b263e5457b8bab107625563b3824b23a115ae0c889550ad627cc3478fef255115ae19283a5175a0cf42b583e512024baa2b5cafd064a059c74c898b129e28fc523868f100e1ee42b5911f208228f288fcf95041e1cdc5794e99864a30bc918918d1c6b201c8204cad81822fc6537868f13ee26568748a4292ab06440b38a2b13d2472c19287b912aa28dc1f2929692ab289c19283a5067a252c485878b100e2f9c08f8955214228b24aac561175a0e9419289551f2a083c4b28853110a4eec06f4191a49206441a181930e221e2c0b38325104a24ac4d38a450aaa2eb470e8207227e1c2e6c9926c868732b451a41918322492408f834303260c944128a45240229c21a1ca351216261c51389e9145e0eac192873b0e7a2bc477c833d0ac239ba0c8c70b03220d0c51a470b93fe47044d98ba113c906460c8934503274dcc4fc4191938e20944d840c1832617943de80c10f762fc474c8191140a427c50041918cf247ba060c19303221c2c85387bb132a0dac55a87dd06960d2407282cf044a0302661c4630d5126563dd91ce8e171eec0c9819117e2059c9178cc3062a4a243dd8bf114f2059c0c98191245e330c18a8a250daa491a18ac3150a37146c354431586da16ec0268d0d0bde2ad43ee8315269238d438584b707ae1ca20c8c7bd032124f65238a7314f22654512419182ce064c5f887bb127a2044905819114f2447c58891e3a3c61b5c4f1520b9fde49443dd8bf1270e48c2479c46511e547c61179198a39f291c86aca1117b22722852c2310d51330e51b8bfd1421320e1f291ce97fb27249a289fa927b064c2f2819302ce17bc5b9819317e21eec49e90a71fde482c68687bd268e2ff4852927d153e3fbc9a38a071986320a852ca6b148e2984716cd6514492ff675b8a2d19862ff249ec1930bde429449e4ac9a3e228da49ed18d0f761ef47f7931f159219e4617893c97e31eec0c98167101e4e1482087cf901e1f7c55a82d1155217949d787bd05aa351424387a90eee0b5c96c87cf1a1a16ec12987d7096604dc09d8729040a176c064803a8f9f203c3ef8ab505a22aa496c88171fde17949d787bd05aa351424382d7074617c407d931f0cf21ca42ed8be30f521ec455493b50f9e12cc135820500764354064929117e227bc71689fa97e32fc41c953b58fae12ac1445385832617940c98817101e1eec0b39385275e41043de9391a31a3fbc9c889ff185e28029d7c5ef156a1f7c9d2c2d527194e466868be2a70b1ef49c2538d8f6235142a6538583261eec0b3931f0cf2205c4078be315922ad418d87a90ea64e144f589ef136227ec858c55521614e163f38392a63f281450091c1142242c44d9493d927a27aa948ca2b13d239244db50418bde2dca769c86502b534066808a2683271ef40c94e719ce21b7436a89dc9ce3287c36b89ce97b725144eb49658ac22f6a0c9c19302ce39c44b28a0f146a29142aa8ed30f7629fc820902d153d4106522881526ea386c5118c73138d3b4e4b28ed30f764c7a769ce71102a25944fc8a3502ce3b4a758d2891d613b4e50783a51da6271c93b8d438b724e424b2c1931ce225943dd8d4320824e14508523b8dae)) (q (ReplayFast.packedGroup 6 0x24bc7cb8a970e8e1d147568ab0a13f4c7c94d918114f2427c93e5181a5364c7c936909fa53638523f5c7eb16e23f163dd8a609b7b3d5415847eb8f763f140448dbd213e1fac5f493b08fd7122498f87eb1ce214d45f487950622278a84fcba501122fa451286f900d53f1e1f3830b082d3f165f489fa8fd74c7c53c9193218e1faa7d5c5351f5536f60448dbd17493eae5e687949bf711cc6fd4f8d90662eac024821104cd3b6e555889922493abe3978a59072e35b4874837a9c5b0f9c4d04dbd980610cc37d86a6974b28ac3dd939681133abc95d808912f624fc47f89eb13d227bc4f889f513f6398c30c921e81133abc95d808914d646046f887e495c7075c33140899d5e022495d8a3b15c629045d281d91b792e9651d8a470c3a187c52086cb0eb21d044a7898b121e2f343ca865f0e8635ec1f6841695c729046248a4681133abc95d808914c20c561f591ee81133e3484f8555257649a43e181911e0e0c5459480890c321d646f693351f5502262aa8f07125e26ac4f1808915c6185c30d8ba50eba2a5c3a087430f1a37ce76d8ab0974b0c4436587950cbe106420b83a307ba33dc09f8ab495c737b434385551e0e1d042c4874308e62eac3dc8f4917490c5684f85551f1a3c1c95d83151c5a18643ac8ded184a4cd44838faa862b427c2aa8f8d1e0e3abc95d92690f86022418a8df30c321d646f693351f562b8c7e288f69b7b0ee46de4df39f8e2722044c5550d963c1c9368f0f1be618640448ded123e3eaa7c6d2bb24d23abc52d91931bda267c4918a790fb24e2c86390371bfe13ac7c643158e0a0c5284fceaf2576289c5158a37213e28c295dd2690f86064494dc805200949a67579269211532c665889f8a4d33abc3dd8b85173e291451a892b12d6269c8168a6914ee29fc8ca921f9bda3eaa874c401223d2e3e874911f22120e5e1cb8171171d447e0b7939d207543a61ff91f50802005494d503b812a19443cb8ff189ae04e21cbc77f05560e5c26b872a970f0ffc5c34fab8aaa162423a8ff11b923eac81d4eaf8f860644757880f20093abe3dd8eaf13d6447c4f74eaf973e29a43438eaea1ab1f943a98d6aa1274bb419d4eb1944e28b475b8a130d9e4c42757ca45146a3a661918c2e9c130dec5b591169a9702540b785df09e6352c254860b073e066483a8caf09b6006c1584caf89ae0ab40474995a72e28aa251c10b26510306060863b132a279450884a30c1a4e12251c0c10c76382431c86f3195e4aec2514e09818227fc31c860d0bca28045078e3d268e32be37f8e98932b265465780c10c1a2d7c7044e99902a16d42a587d700ba4082704c0c10c764de4684c6fb162132be060863b0c1a4d24060863b0c1a32bc343921e995f41dc2f280c10c7a18e45fe912f19b620543bb92c324d12656060863b1d3106ee1178b77050906460dd819113ee26543438a6724f60bce2318cc301861aba142c289050a0bcc12a4c678bae4c9c55a49958376342232bc10b02121d0c89f458583b6076406e43538b0a1b0a154c4ff1b5906ee0dd80c10c1a1eec5af8a1083771eec060860d2692064406087bb1d320aa40dd8353198506ee0dd8191018226543dd86570c1a319c7588caf254e49b481e41bb832203044ca87bb1d320aa40dd83690182195c1a9822f16ee09541408fd3069106ee0c880c1132a1eec74c82a90c1a3ac40dd8eaf0daa382451241bb8376382486a4eb196be29e274cc60d12410aa63dd82a90181376e5688aae97031ee460f8aca932b030430687bb0552205c490cb5f13f50aa63068b1d1bb506463e78191055218ec306930885531f3c4ca868f14de28345198a430aaa268c49381910c1a3a643278651108e1dfc16d82a92626424c49080af07be2c7e7458ff30b1209244d04995932a1f3e0c8860d0f9e18f431c863b21d22c7c85686870d1e284419a938517023ac258fc60d0c7618e419a86870d1e2c7c7589263075a4ba437d86a7249a471c6248a6c9d634b2497486f31d624b943f452e9a5d21fa2964ca6b14e61bcc7584b1f8d0e183431d863d16be16d45238a6b0df22c7c9bc85911a1a013433a8b0ea1d306443e7863b0c7218f430690e9140242b450889ff268e2e049c2436f86de1f5a874c1910f9e18ec30692c921d24d229c8c5910fad2e0640a86ff0a962e02961c31925854e1e3ac89c2a70b312450553578d522614392534598922982975c7471af548c65fc89c897fb004400a92308f9f064430687cf17fa282c3dd8c4914212ff60c887cf25d6183419a87bb17c62ff40dd934526932d7c523534596be320e6128a24837716ec02687050a3e19640e281bb1a052ff619a8bfd1c12320a472c011002a004c47252eb8c1a1eec9645231802624d26dbcc43067a083c6db47cf83224bac30683352462280450789ff101e1eec9a289b30f9e4d1e61289fca68b27fc5d38a008f9f4c7c37f87cf272148c60c892eb0c1a0cd43dd8be30e024d149a3880f1a1a48c29a3cb5f14fd4d165af91cea63f203c3799040a5d70cd49b952d996be2982964cb5f146d4b0e38087a8a553417c35d858c832306442f280c1258535062db854b1a814a46406877310061e9c3918bd30a9649324caca33132a2832656c3e3185115ae6c98743156209d606d856e8323030450688250182290c5068335032228842378a5d1466) (ReplayFast.packedGroup 6 0xc6438092c3012a026417e8b4507420e6454e82829a172b2413d88150e02342c1b487d712ea19dc18d87b09a172b2413d88150e02350c6858dc524c5342e564827b1a160f7440a870112ea0c6c3d887a90cee1d4c3eb8ecf8fce16462c889fa9a1705bc40a87011a86436c0efcfe9023207240ef8f5696ff2b2413d88150de6342c31c863d1d9e4a9c691928b253a4b540b4939319fe01dc2a48b7f17354b561cd83a120260bc45cd528b8c7a1bcc40a836f0ce24a2c74a92bb85ea1eba953cecf1592342c31e86390c1a09ec37988151c361f3c945929d9d2a235a945d0db251605a4354832111e14a2e2f38f569d9f09ec5648d0b0c7a18e440a86f31a86014462892631d9e484674a92c29d9f09ec5648d0b102a1bcc6a1805118a218f431c926306322e6c9458169102a4b0c17e83a09a1709ec3798ac9102a3b3c6858099081225d46a29199859a4f826e2c97506363512685cac904f63b3c908929d1a16178c2f3897518ba4662691d11711ca2ff46918ff69a17342c37990db102a498c1b78dc502d21aa4190894d073219dc4244d0b80a61bcc86d88150b72386c6e28169037a342c3548147064225341cc8e9508120bd433e87aea53b2b2437988151a860144628926306322e6c2f3928b86321bcc03b92c3045a2d141415263a22e44848248ff6a4233cb43cd8b949d9f1bcc0b78dc48f9f2ff488b8c2511c909ee56487c304f603063e780c084f709ec3068b5f24c53b2676489c284f72b24880827b165a178c4ba82a5255a24f680685db0e5109ee564910104f63b3c9ac893ca33308c48d64ecfa33238545648fe901521e049088fcb273a05a41908ecea423135c8f7d1a112e946666098408a32f00a420a427b9592440404b816f0bbe178c4ba900d249a06e413d86a725a9447e7f8816f1fd24e740474ff1812a025c7f8510190224012851d393069d389e7138a1ea123247c4af899b156540a648d895b132e2aca5edcbdb14093836706839e85ef1ec43d382f70639408e50d8fe7207a273a7ebca3514d2288c22091969f9f22ec29c4fc5973e4f0a753c9c10e6a26fa704c239040e0a0a6f8c7e7120246c490e44f5896a12cc27a85509acf21d410d4c518df60da40dd4c27977a27a2564c7bd00550d161a28a5a832f3f3c2ef40fb832e03ea49bd20f07310e7634386cf20450d1e5358df117d10d168e28a5e838f177c0b4860a81132d8c81d911680571eec0158a4701122ee451f40898056291c04487c303220e7452281c7147a28ec4a7898b121e1d243a583eb0fce2d7c3b7862a838f00ac52387c3032202241ce83eb23de1bcc2538f2d132a34dc85286a9222e05bc0e38937068e23d41a28c26838f11440e38780902f31441ae439d902e0bcc95d82f3102e0e7209cc013244500ae3dd80890272205c0158fc5159234ce7538a5695932b245b58d6695932dac53f41399f8a00ac3e18191011204e45648b2c98430cbc4144ac987923f5a09cc02b1f8a2cb409c87c3032202241e480170be22ad41128940827300ac7e281391659256696487de82731f0c0c88089079200ac7e2813915921f7c3e48c2112b1311e8f98a6a82731f0c0c883c925164662015c7c30322022401589950f7604e24cac2ad1a6e1c943ba801302de0e7c97d90128723042c60641398f860644044802b1a6e205c09c81710722025c47a8c2701962fd44ca4391894e00421a3c171012e23d46138347206234cc1c84c2782e203246b4907491eb039408780c882731f0c0c8802b1a6e23d409c85551c8e2dac515413989ae022401587c303224a7404b81390c1a34cc80984f9184e254247ac8f50122024c0478e0880571eec0154b63872e004c8fa911e80573f143e18191005640a43e1819101123f140158221044a2d8a1cec2ad002e0f2480d9101073e05a44a092ad16c500ae3e1819101124aec1ce802b06920d3c1b59393073e0e6c15282ab0812311c04b808f0f0e03a48b1402ba026133c623921102e2177c01591c6873b1f0c0c89091046a483c16b839ca1231f0c0c883690456311c908936d072200ac32c91c71a66133c809439182e23fa42ef8391099e428a623c4d721224b5c9538c46a5770f2485392bb25931f241a452bba51608d49568d2ea51708ac55a4fc58f763f1284fce0714b5084e11482129f8b1f0c0c880891f8a427c3798b77214a4a2c94dd01300ee05a42c9528b89f21a9a934c5470961427e7e2808905e6493c5b583eb213d460634786d516153f163e1819101120bcc7e286f3094e3cb469b86a9045208c427c8781202601dc0e384091a66023c07490749f8b02243e181911a1238543c083dd1d5e427c7e2928b1461427e8f78a609f8b15547e2861917d22fe49c34fc594f2272477989e29d5f0dac6a54e15899e4b5c8e392a70992177c0b893889a97404c80a834b046203b403b47eb8d5e030c35440898f761fac4f58089174b2e7c52240898fd6291c04487c303224c7c1f58e15120228fa1ced1a1255a176c1ce406f8daa01ba3f5c0890f8606443f5909f174a352c7e24e079d5e297a6a5c7530eb2381c3b18a5b14b2129c3548d370e461c941bd82cf02de32bc8b18d4b1a6607149de4ba58f762e92808d0110ee12e965d287c3032202243f5909f23022dac53c86f300d5487e5fc89c6a3031e2c3ae875b0eb240b44fd89ab12de))) (q (q (ReplayFast.packedGroup 6 0x89c35450e182da065a83cc6eb14351b863708a66a0df29dc36f8a68a0772f64522502385fe37066e08a689ff729dc52f8c2314453fc66148a0e9faf03ac6f84fb1a3f63ac67588ffa9eeb1f6c5348ecf93f24b846214ec987fe4fd2758c73525fd394618d87aa8987130c8844e1594d247ec9914da18dca1b9c4e743d5862e15343d5407387aa136c0cb80731b4137c692e83c5059e0e7a3cbc01902e21e5c08d8dc58af2032231ec40102de18f2587ccdf161d36f62f580f527ea3fa26a2cf5f09e9348e32786510029326664c83971ada3a22683c011002a00ea66fc19503cd326604b903a98bb004400a801c988f1a1c99e4beb87be42b2413d1d70806209c5f54b8b81ce15f25bfc64f0ca2482a5bec36919bd2a760099204932b00440099254927b135c79a49379b02282a268c5df031e1342478c72d2211212627b855090170c743d547d5948247342c447cf9b7a0e823cdc9f1147a416c4df46e98282013a33ac1710ce91a0e150839e8ceb438462e463d823207ac0e44639864627c218fcf7522110ad67288a6081f71eec07d4287902a1c046a1427b8a3212b207dc7bd01832b243e180fb0181088e76489c681f72b2413d85b501f6205437f854b04460a1c31e81b90d09088e564827b01f61bfc15a822310150ad637f9374850f3a5495d84088447178c2ec900c81f72b241118287056a03ec2f28639249e311c93e873f207a277207dc0fb050e0ad413d86f90ce90ad615a8ac8850f088c07d8ac9063e0a1c3cd431f81f609ec37c831f0ceb1aa435382290462115c94d4639a6b229fa18fce150f01088e07d8ac904f616d438283690fae34244088223056a2cb2111c0fb159209ec2da8d090e0a0da43eb8811165a2b242f1878081f703ec1ee8ac904464b2c15a849c84472b2413d80fb07ba088c18f849d0bbb291c4fd905b13910c7e56480fb056b4ab44ba42238b6a01341b68e210812026415a41df802a004c0088fb081f7077c07d8ac904462cb415585e312790ad62da8705009a350c1b690210d062c3a111d1011591077e56485e501f62cb456485e501f6177490584d523de2b2207dc0fb1592440413d86f9056903ee18f827b0df2077c04a811b044605c406480fb1c19088e04a809919e20244126822323ed077e13d8ac9063e440437c81df24c618e47f48b7d0892113404941dfa20218f40b781de8bbb18f488f431f959209ec18f86f922020ad615a88f10d510ad6354894d05690c7e37c8ac90b6a01346a1836d10220c7c04a8b0f0cea3fa408e91d2863f0c7c12a82231a0e3f4c144427b95921f0c13d80c0873b2e2c9a88a1a871b0a2c1824303947a286c99e89d885f71ba4531427b95920e342ee827b05fa0c0c1cc82878bc6404a13dcac904f620545bf82870bba0e343e782f505f61ea43648d370faa1524809915f25ba081c1ce918d23e6408c56f8eb08fab09ec564838d0bba2dfc143881510921f3a1ceca37144a29ac8df836b07391f3e564879b202615243e7479b87360e640b48171241e25022eec28704f62b2486d8b7f0bba1d4c7eb8b71193117762ee860d050e09ec56490db16fe3f5c5af8c988bbb0e34143827b1592436c5bf85dd05f63f5c64c8725236517762ee838d01321214143827b1592436c5bf8fe90f9e47f43cd8fc51fad1f3e40a907912e917761c6828700a609ec564881511ae2b242ee809521b620547f4811d0bce19f433b80f9028e0dba3cdcd6b12a202422eec8150f5e0c5c4ba438d850e2dfc13d8ac921b61f3c54e838d0bba1e6c2048fe90bc6179c809893723591e6e0618097090a1e244ca85e312a2404c04782f912e91776564827b16fe0a1c1c687cf153a17742a485430f3610240088015002644843c083eb120223a23cdd01302de0e7c2f38975241e0a9462e89408bbb20542ee87d508121e6a3eac815012e1e6c0dc86850bc6179c4ba85b90faa31748d6822527cd1e6e5a287ac8bbb26542f190130f021eb43cd8409063a0be4047438d959209ec3e78a9d102a0e342ee8799081206e43e586848bbb0a1c5bf827b1592436c7eb8c99071a0f744ba908f1be10e36564827b21b62dfc14387cf153a1b246918753071a3f5c64c85dd0eea408c75891bd23e5348e564827b16fe0a1c3e78a9d0d92348c5a28d44993329ac4fd8c9913c535165648d450a4e150c884911711ca2ff42208ee49a8b2b2440a87ac9a472b24685c16f1eaa25d23e7c60d0c7218f43e74a9d850e09ec5648815153a342c204809702de348c3c48ff1132a023c2f1897520260be2691c7a70a92404c837839e9a172b2413d8815153a386c14390db168a1ea41c68d451a452a761438b7f04f62b2486d88151a160dbc54e8409012e05bc2ef89750cee1e9c3d887890e420b541cf4d0b850e014c13d8ac921b62dfc40a85b90fae2a741ee8409012e07840e181470bc6179c4ba80f918ba0be416a87a90ea63b3a54eca9d168b466418e4a9d8f521d4c1c68d450bbb49cc81e9108871b025c88f8788850f09ec56488150e02350c02885dd0c1a18e431e838d06322a741b487d7050e19c418087ae953b09ec56488150e02350c2ee860d0c7218f41c680512422436c40a8a9c8bbb2b2413d88150e02350c0288d0b06322d141b485dd05112d1613d8d0b012a2b2440a921104f6342c56488150e02350c02890db153b) (ReplayFast.packedGroup 6 0x260221fc7bb0066045c5068cd702ce10fc86585eb14f61aa4103823115ce27da241c753100110fe3dd803314ce29d42f59170822f00cc0de87bb072e35b42f580a9a1d22602019c5e1037a1eec0198773013a045c05481d7812e432c2f48e250a9a1eac16682d505a62aa4620808e8153045c01980a9037a1dcc66b90cb03ae0be6712809909aa1344049872701d6261494a41178f7e045c01980a926e5075e01980a9037a4ae43b990cb1c4a4a1498981bc822f1eec0de8033257202a404e8773144629142378117012a4d5c0de80332572288c36c87bb013a29a45a682f9012e06f466b92b90ee6075c12189e085f300cc0de877318c5075e2ef90cb1d1e394208bc7bb037a00cc95c80a9141e297c04e8773022e29a42538b990d521c94605910d1299045e95c8a2308de1b644b589a70f161c443f08801169a08e41768117181613ec3b888dd1f2e021a08bca230db225ac4d3892b13f22eb410392e106320a0c0218bdd1d3a3cf2054d0ab037900ce3df8eff0f7600cc7388e83150100ce77f81bd19ae02a40b38fcd0906075c08b819d0fc200cc9124125820a3cec83140338e221724092803308664642019c699127200cc520892314b6282c8c78ef9092614bc3ed83b31ff100ce49c82f9087e00cc54385351df6124c237846d10760fc45888fea887f24e448b8a3b25262ea42808631118a3bea17cca05190a2802092c93905f229044b1892314b6282c8c78a65169a1a1c1958567048609243dc90b71aea259409242f99c7a3b445438efb21fa00cc2378c230c2e20ec3ae824b0d89045e0b3911711ca0044009837b002a11bc00e85351cba124c21986a7022d075e0de8cd70152059c2f584831f9a302c49589a712d6297c5118a4514ee39740ce853508de347c9a184990ea61d6c3ae8433109620ec41b90cb1cd619a415b8a690d0e10fc84e8bab03ae011a054ceff1f9a06f48658075078a17ac05482f9080239746b68b63002a00743df81bd21960f1403a80a9080235b447282f9002a17ac5b18897181624e488b85951fee03c41a786050e7e2e3a68fca5f1446291453b846f100214d468f8a688907335c0de84d509a217a424185531a7d3bfe3df90310bd647748189373206217ac7fd8e5d0ea627e44958a45141e0c9477f83df1f953fee81885eb0f76207c66b88030f7e3fbc1ee8afb23ba4dcc7e58ffaa06306f42f58fcd1cba40c43a9877d16c643a464c801500220c8c01887bf11ca0dec49c911716323bfc6fd8c810c2e31ea818d27f0379409698990ca9f9b1eec66b81bd0efe17ac40f8c1310053f2e72e893912d6297c522934324ee185c21990a918f610dc5344f718bae4c9a79ccf290db21b6c58889ce99af06f4327863b19ae1dcc3dd809d219617a42eb854d1dab1c9c16687aa9aff1dfc86585d71afd335e31d860d0bd6335c8ee8ffb2666308c6674cd78c761944327860d037a0e5c5b18d2306f600444728c2300392ea636c846f19ae3b545d184931dfa02f408587b30a062ea272ec6d30db2287a0dec5e10379338e5208bd913851656237810517823ce467187b30f6e15843ad86c315860e761f48a9a860708c435841bd837a1eec2f591ff013a29ec53790cb258a1cd48528a66837b1efc1ce8303037a059c38d85948f430c6c11582888e37432c85282fe8b2b17ac0de8a2314e21a3c36c8a4508de283c52f89a712561654585439d8bd606f40efd3731256269c52f8a45144629c44fc8a0f0d1e1b642378acf0d861d9c1ce41bd8bd2432c2f687bb0e3615dc2bd81df202633fc6f8925d069610040de822b03ce014c7e641df8e361eec2f585e921960c0c0ef809d0f420f746d58453220239747b88ceb82e219d467585df0a221eac16682d52061397652289f9125a416c5de8171138e03f44bc47a18f7602741818fe91b56114c8808fca83bf17ac2b487a107ba0ffc20081de8f4317ac3dd881f0e36432c1818fe910061d4c3d080c308a6457a38dc7bb0bd617a4865871b013a40941ff84011cba404c89491918c0a1ac2894d18d056e46447949199231a28fc50e8a6308de46b48948cc4a3331f6c39a83bf147a286c52b91090e763e5c56784fb0ece40a28c8ca45144629a4237909d198a2784894c23906364c14115828306ce014272ec7bb013a3972812c7bb013a39748098cff073203c414e82cf059a0a840289025187539763538dab8f423f148c6892b134e29145118a7113f229a43b28e8b08de0c8c72e8cc48f4336ac3d08a3f143a20045314dab948a288c5388f29159d1c6e3dd90cb0bd617a42b4881f23320f741ff840103be443c59641df9b5600dc1a2919123b249641dd912906462ef40ef824b067a32cc0c181d3016213ec38d51998606200c7f492c720260e6414e82a115221e127f8c9f9141e0f7c7f84f298d9a1b6450d4dab9fe647623fdc1d317990e763b28f2e860717ac3dd8303235e1eec8cc809d07390c0e8cc87bb013a0c0c1cec7fb0fe2466431d864f1b550c0e8cc87bb013a1fc43fd87a90bd6192c306830306324b4a181c39d1272463418191b3231a24ac5228a2314e229a423786d919ae2c2c76a8f29169946ce39a91ad947e4cfc50e42a780260a9c8fa8398a333192c2f5936f0bb2432c327919923ea4fb28ccc64b0c9e121492d85d71b8617ac32892351d9200428afd2352203)) (q (ReplayFast.packedGroup 6 0x5247ee804d06e10496328864f0c1a039c2f58033024a348c1bd8c0b002623a40208d070e6a442437a8e5f09610496073803318ee00cc07387bb013a192c86585eb1d9246bc18b877b2046093c1b982050472049417f83dd247d09ae94083710291093e7f785b10afa032c70a9023009a12cc2328cc504720a0c4a487ff0609081617f8d1a824b0a044a48304822f4eac08a87351d9d045631c8e1481cf1784127803301ce049408b820501d617ac5d4816718be09ac04b816d219623d40648577022a351449e804e84d700443be82f9219508163dd803301ce1164092844b049e35b42f5831f0ea609ac874808f21960a8c112820504724c32135c0e704d600cc22c824f0bd635b4905431f81ce09ac1278033089617ac6b684592416023c71290ca84d7093c019844b1ada02549904117849e193c32881171afe0042092c7bf18be1eec07385d7086600cc22c85eb049e09ac5d481671502159c3a9877d0022067486582b70aee351418f804d0249159e62f85eb04d6176c3dd80e7006611642eb824f04d62ea42b345db849e351c39180110bb625e6087897898bf40941274ba9872e2ea25dac04d20412dfe37389dc8baf00cc073824f0c9e09ac328801108aa17b47b8807684d7093c6b687bb0066039c225824f0bd609ac874808f0bae1efc5bf45d7849e00cc073844b04d6023c2f590e9022e1eec3df85d696ff432c15b819d08b22a047128753024b2dfc01b812496ff3fbc8278d1b14ca246c4cb895b1a3d175e0b384591502115421985b10bda351403b804d1c4a1d4c18fcddd0d0e4e0435182151e7e4b846a989dc84d717ac01980e708b2112c987824e822f093c073803308b2112c2f586510c9e4c845bf40e7849e00cc3dd85d7219617a42f580e7151209ac00c80eb0afa167418f81670d4e24f408b877d05f1045e2a88487022d24f61158c4107464daa1d8d03b141d0c7e1cb8d6d20e909ae3df803301ce2a2412785d70bd617a486587bb063e059c62f86a70aa20ec464c819d1b861d4c49e84ad0af209aa49eca8108ca24f2135c6a712a212c408b808f04560a8c1a6826b040924f622486c50d7e00dc3da86871a7d11265a78a688763025449e848719ae045a18fc5eb049e0e5c6b68b6321d2112418f40e78bae039c12785eb07622ea40b386a70f7e2ed43dd824f0bae2a0401983b1078217ac0738ba921960adc3a9877d1c7a004401c819d02492ed63dd824f0bae00cc1d883c10bd6039c5d48567976a0f742b34bb59fde2ed498a8d5313ca280482d89b2976b291456189c6975335b48748010878316c45c543b18bae00cc1d880f50b3a2ea40b386a7049e175c1d880f5006616745d48c5f0f76039c2f590cb056e2a0464c819d1b8a1d4c71e8039024b3fbc5da935f262a1f6c6a98f0f1206279450089b3140e04941e08fde976b3fbc53b892b134e297c5348a0f148a271c4fc81250e822ed271eca810d7e1a1c6eeca65140e354c5344dc58bd6175c0738ba9049e317c64c8dc3a19632949784d1b948a271c68d89f89933004c18fcc0b002a0c7a5d4c7bb049e175c07390cb056e17ac6b68b6321d23fdc64c898118160dec00a91170646225c018801d020a1b4c6958ac31e760f7472c85671af61d4c20743b18bae039c12785eb0bd200cc3dd85b10afa2ea40b38a8b18be1efc1d84c5f812e135479a43b19502059c0658551204212b40268465090e135c39187531fde1afc62f913d140e29a41d893229753093c0198d6d16c643a45d440e7849e17a40198099012a0e5c3bf855102ce039c6e180190f7e1c8c08d84870bb637142564dc3849e026404a83970efe24f498c4d7586e60a02073c167006616c42be84ad01ce24f43df84869a7f299448d89971a3f295c50389bf147a049477d4c9d890e12b22ebc24f193a175c68f8e6b0d5e1dfc7464d1f8bd6175c865824f264e2dfa66bc091053e4c6a355c6fd0d5532761278ddd21950d163f89004849f17842f58033049e1164596424f868a496c12781670d4d318e28c842f032d093e1a2824f24b63274224c03308b2432c2f48231078a18145cc844924ba0a9c00a857916952e661ff8c58849f1eec2f591ff0066496c22c824f0afa032c5cc908106461a025d4c0151695093e1a2925b006611642f590cb0f2e112454586af0dfa253416b824f07311e5e019859d0b62005c3cb4449813200cc22c84490d4e089c1509184973317ac865803308b229c453b868f0eaa26544d289e0932b08b47db4605880205bc7aa4567903e200a250cc7b0eaa37ea1a2c03324b6116430685eb068a2a242509365163613466088a5e894317642f490cb006637c47eb83c51c1a15e42b3434589a217ac2eb85d90066496c328864f0c960d1430284a1132a032c9379214932b35a406444a188b2128407a460598163a2441290ac8943116435386fd0942370c0488e7524ed0d1626885eb0bd200cc92d84590c9618342d8857d01ce0d142b3c6510c9e348c0098b4a868b0b6c54586c9068a49bc99a866114e229dc4958a4513f2283c557852d0d1e3cba268c5eb0ca2193c7648994887f4efc1cd43d5a0260a9a0ebc4e90cc106f6538868914d1045e384804f096100ce2f087bb006606f466b843f257229ec3b9811702ce0f540eb92aa87ab1eec01981bd19ae10fc3b9811702ce432c2f484a707aa) (ReplayFast.packedGroup 6 0x192c306917b165215540928489266a463417c8a5b14ca1cd457b8737205629da181c27f14150be654080330c1a45ec6068ec51652155499a918d05672bdc2398dda85372bdc6ed427b8ff6199a126ccbf1409062e3448bca82c7058c5378a750e5e29ec3258033068a06420b9c47308ea15547a682491d1622644d091251c55058e0b18a6d13ea0c8c325868f006647343dc4163806618343258163020e05cc126818b121e262c4a78a3b147e28044f5868f074a43e42ad85591bda230433086fd0a6639a4938418b8da605cc019864b049a15543068b291d8a3c1c99a818b1f8628220c5c60d031509365158a2713d22a0c4b389fe82e71b4c019864b0c1a4cd40b989e913e623fc63c89eb1bf63bf48e88475206505ce019860d0c964cd416d8173145e247c4af8a59147e3b14606824d0f6a1aec1ae8e8b0212366a135c6611f2e4baa126c64b147e00cc74c8a2e82e7192c0b9872f068a29120b9c24d0c1a30347628b29266a05ca126c03307fe1cbc09c8a34840b2b442c54197860e0e32083ca81266a463416d81071462258c49191cd148229b44fa8a651d5a364c57b873917563a2c41d4107a10a4cd40cb8a2f123e257c51f8a631d5a15547628c0d0e8611d46c98473175642440838f491555065e99a91230e5a246c51e8ec5031730340b9cbe1155d058e019864b0c1a058c0c8866f25be4f340638c230d1e43020b1c3ff0c961834019813922ee34548ff832323f244442aa8af1279904e655a85d915ad04969e690fb01ce1cb46128a1e81cf289c5188f7d1425031e5158073943200f66128a3a8067178486580e7007a1dcc2f68e25194a01cc2f580c7024a00cc04783d90e4a261462040c7a196039c01e87731c4a329403987bb013a17a42f580c70066023c0b1872504aa2614166897906e60a0498e4033807a1eec01980e7013a01cc06385eb0ee6432c09c8e25250904e62a084d51da9049601e80c7a156039a039d025007b031c2f690cb0bd200cc09c844b0af600f42f58459063e049406385ed219617a40198139089615ec01e87bb01ce17ac04e807325ea1dec3bc85df0316419c38d927680e7031c8658033027215ec3dd80e7013a01cc2a093550f5501ce09280c70bda432c2f480330272112c2bd803d0f76039c04e819700e602540b681b5011e419c112918905660d3a039c44b00e615ec2f490cb0bda079c4688fdd062e081201ec0330f76404c92e8df10c0a0d2c115822502e2079c1ba803b007a3f7209cd0cb018e1eec073809d060617ac09c8033018e2a2418f41398066031c54485e9219604943dd80e7013a17ac8098605173209ec18181390ef2404c5cc81390a8205cc92e82d30f5505ce2bc8305096d04e61ea9222822f0c6c16c4115809a3f72063c1150066031c22c8117018e15dc2f681150af600cc2258459024a1eec073809d0bd6408c0268139012e15041359337096904e60cb807304d606d47ee41158066031c2258459024a039c2f5811525ea1dec3bc85df0cea05bc54e41158066031c22a845908661eec07385eb024a02742f690cb0af605cc17c826b0f7e04e41ee8115258904e63dd803308aa05cc865844b08b2039c04e85eb1fd2093409c854101260a847288320849b0dcc048824d05360c8217cc0e70f7e33ac08e4115a31a1e6c96086cd0e6a1a8c4f991a706722d42063c7bb01ce027435380c7022a045e2f5831e818f1eec073809d0d4e00cc2f485ed022a031c09287bb01ce02742f58117012e408c17c85eb022a04943df8487085e177c0a882ff1fe1045e01985b101ce234408b83c11e69045608a87bb01ce00cc04e8a8a822b031c09287bb01ce02742f581150bda1efc13d83b10ef218f409c43b18f7600cc073809d024a09ec08a85e9018e17ac0b983b084f7039c2f580330f2e09ea1d8d0cb013a04e42a08e51009e12c423c804105420c867ba83a31f620e641ee8460860b39440274115824a1eec01980e7013a16c42f4827b02e6045213dc67502e2045c2ef411581ce00cc3dd809d018e17b42f5811482e705bc200900c822b16c40f381390a8212dc02681150f7e0dc4065811d0291045608a8eb113f24b8457241178a8209ea063c7bb01ce17ac0928033013a026404a85ed2196045c0b98019018e065c8f0826b0f7e0c14358822d263909ae0f385b104d505ce3dd80e7013a1a9c3dd803301ce027404a8125022e3cd42f6817318c617ac81182f9063f1efc182cb1b05fe0ec217cc5b11e6d045e07390cb062e17b43bd87bb006602742f583ff053a0c1411c86a717320e8c19087ab022e0dcc6de84ab05123dd208bc5b10afa032c8d78117009a12cc08a84651989049607381250c9e194400890cb062e1dec3dd809d0fe21ea2127c04d0505081625287aa824b194432785eb0066093c22c8d770066093c22a844b08b20494328864f0c96183407385eb0ef602441ea857b0bda432c18b80c30f563da46b084a51fba0812127c1250ca2193c07380330f764c5c1278d230026010468388e9013a12c42a380770606193c32885eb0985093e073803318ee04940198a890c1a17ac764820596360bfc26841258ca2193c2f58033024a11646bb8033024a112c22c87bb01ce17ac32580910bda432c2ec857b049e3da410283732046093618b8703049a087c140424f87fe4fb2102c5b11ac2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa606384ab02ce0aa43bd84a5900e235c25242a98956031c0b382a9006627fc66186a91bce27a22c0cdfb1e79159e3aa8c451bf616045dd87b9052649d2154c03314662a0c25589ff018e059c51582a90c2e261c16d894b0c36212c41b890b0afe0264516917b0efe2f9c1ef894517b23cf4859804708362f742438a13009a1c8c268cc55228912ae0198a33018e0e5c1ff91cb094a2a0c255917a89872e6455a44ab80660e5c51783ff094a28c43aa8b0d14261b0401987a306431bf428d42a9864200cc519857f05b6077c063816700661dec40382a8864300cc51980c707fe12945418a31072e28bc3aa8efd07fe12941908a30840b11cc23a831f040912963bd88071005128e2aa8d93085f3e841ea43738c2e186c2aa8b291e0e3e8492c8841152e20ec435815b06e60cac6c0838517b2018c5d54385874e104c15c838480c7210442c80630ade391406e81ef17590f5692c8bcd15620e9c20943739416281c6c98eec86e30e9c55840c78f76194432780c71a460dec32591170c1a211c182c03317fa004c0088041117e225c0188555007615bc6018c0d184a3b147368ded0cc23e5c2198ae103ae239423a852709621b2404e801d060a122c22382471bd10c1623a86d30aaa1a1c18242f98aaa30445cf856f19aa300c3ed8e6d0cc2037427483bd1b610ace76284730aaa1b4c57b8c0d05f20dca135c5550f721a4c76284a31819031e019864b056618340638397032209ac2e482be85f720a446c42bf8e220afc958878b05b60dc417d803908ea11cc59493351e790dc6502894312fe0bec23a846f18063e5c330849503ae3f3a15fca27146a27fc1d583df0656246415f8387071236040fb8e67110109ae16d81df05f600e4958847508e62ca499a8f3d165228145058a0f1bda09aa18cc0391f850ace63380c6841347044818a010b12162c084810b13421a4c1968c2e83bf289c5188a8313fe04e64a5898712160f7c1958d8106be0924084810b13423bf42c4875b0abe3cf2092cb290aaa1a3c15940c78f760494325809d018e04e40ef92b10066289c5008cdd13d63fbc1d283df173a2afc4dc9271009a2eb47f983191c11077e3258033027218342e481df04120bec99a837114122c74538437188ea2ca401c82db0d1e35249f58c030fb6075c6f68f9710760ef45d542099216261c4a58a2b145e472c4ff8a350756335439e873b175606a43dc858906660cc410441a990ca1edc2b08965052606a20efc0330272049404e877b05b618344038cdd055215540ef891f133628244f98c0d07be042458f41df80661834092877b013a04e44038cdd0552155434781df085d0aa651581df9cbe1e9a09cc1250272031c04e864b03be28fc5228b9f13d60aa487f41df8066049409c80c7091202743c5860d03be0aa4897855505b62ca47628c0d1e0e4cd41b88475076229645318ded0e921d2c95f43b18e6a295c48c8c030fb63e5c0eb83bd20510dc616d8a7114be29a46f6873708ea042c7bf8a96855319443278ce1214a0f5494d41df80661834092878b0272077c2aa80c709120b6c5948ec5181a3c1c99a82a91806198433181d709fe14e40d08aa08553155452c89ef14be11cc5788d2b0e7a1cec19483271549077e4858987129628ac51791cb13d228d41dd873d0e76335441788431756216444681df0f7216241948327041311cc55541df8f6e15844b2833b067a082406f81db20c1058e36c8a18818f04940b18cdd0c960b6c30680c7121e253c51d8a15148a1f6c33183bd03a64002063c1df02c600cc0928cdd0c961e2c3068555279a031c76292ef180619845fa81d719761cf415441df8066192c306837082c7192c01983b10322058c0ef442f999a1ee20b1c3b1024a02743bd88070f520c648208162876304e432583c1024a0ec4019860d0c960dc404e806a87832e944f543b1827246bc09c864b1b5504e61ff813886e328cc4858987144e28bc8e58a130db224ea17dcec525610a1617f81bd27d5058e0198163050a192c7f7837107620bec1e089f1245626fa1e0c68920ee36ea1d8c0530c9600cc2de8651161d0a165068a09140e27f479f868917ed058e84b89fe824b1eec3258033024a064453a8a6f0fe240148ea41258c96058c019860d024a0a14487898b129e289c51d8a3f148244c43698c451bda09ec1ceca150da6253c4c5890f092e33ec11783450dfa392c2b6427b9bda14d46f2806f08da09ea1a2c5591c063934451834508ee14b433043458a6a37941738baa850b04940b1803305b618341a286c915061b4c72e86db13ba08bc491899f0aaa162c7628bf9021604244e189a106ce01340f68284868b058c0928699066a00cc16d860d068a28bc4af899b14b215542c58ec5174637b423a839c868b049434c864b02c60cd401982db0c1a0d14518899f12c6296c8e6868f15ee162c7628ba31bda0e76239837397f2042c0848a9710aa226c06e857103ae111a1a2c68f068a183499a8372871b11cc2aa8f0716521ee4199833115562684429889902060374892857086e73b142aa858b16520aca1a2c0330c1a1d5477e832188ea11cc4c3890b155e08144c3890b063f15843db839d217504963258f11006618345409335231a45ec2aa8b291d8a3034783812514da29645318ded15ee0c166c982f988e6195a092ca810066) (q (ReplayFast.packedGroup 6 0x1e2c8bd817309f62ca43c58aad161a1d547878aaf1bf61286622824b040a1cb42ed4173820e2362073c6d30942039c478879b16521a64083817309f61c4c7878b0d188a37ec557824b0c791c4e25080e70f1631e41918713185d05ce594855511a2004c00880151d1222fc1918b0d0eaa1a3c6228dfb155e2bdc125817291e327bc190c68f1d31039e3c5803315064834073832113a11286019878b150233bc019879b16b2041c46c84fb09421d54787872d0c7227c45868c451bf62abc1f3817395a205ca250d2590e5a18e425048d991e223460b784010bde4032423c20704c1208e41d8aab0212382a3fdc6171d890c6619583df0aaa34a40d983188fe328ec83b8a048f3700e401a802d129d19fe0ad88690e5a19fa3cbc53503b626d238dc40123ea3172371ca65143e1a24370c44117ee15c410384c3819624c21a2c9310692032c1b38905136d09ee13d8a7516fe299213dc6e31e3a277a0a1c14314ea29943728a1e8287130c3708a20820f1eec0a18107107908264858987146a27fc51783ab0656246439d873d1cfe0e220a1c27b0286041c3df92b08287031c10481430689195e1eb8c5509a241fc25645d787be28121a2c7bf0689130e36f9078868b09ec08380c7147628040b38344873b1a3c4604345947e29043698033144e2abc11c8c450d1e44c44a7890f092e0cac67d87b91c9a228c86f83df118227ac11782a7060e01bc7d28e9b07390a9e487894f1c9a228c4c5828105060d9c0218051137212247308e9b068909ee083809501320e5c13d84c3013a1efc51f8a45173e1cd44f587db147a42941d186a7054e13e494d44c384f6041c1cb87bf222509ee3df80c70986195c08382090cde0e5c16d890f1316253c51f89eb14821a3c89886d306461afc24b8e1d0e5a28f41908a150a6a09ec398846d05ce3d1472985d68cdf1efc51d46578066041c092c7bf144d041e019857f020e04940c88a33072e47fc04e806b235d06ee02681ba838f39f41c241258066031c08381251b2a071c0b3806a858b185c34886931792042476585da857f29c434793ea838f04942bf8033020e0b6c3f085c9038e0b143c582850e220afc32b85bd8b7a1b3493c45bd8aaa16f433792788d630cac7c7466f980610ec221844117ea1554783861b0c2e2ca458e874b12fe399424a884b01a222c413fcaa304fe2a9a32bc9a7125625ac52f8a0f14d2185c30d86cd20221602328c8dd0ee10b160e381250066041c16d82c524f215fc343873f060516f650284a39c2e295a162c55515023c1c53b89a714be283c534868705522bdc25141c7824a00cc0838d94824b00cc0838099018e0e5c2de8125013a0b14353882309f2071a162c78b072e0b6c8c682c50db21b34534899714ae246c4ad83b185f230bc30b861b065e0cb454b8bc90fb6246421c83bd1cc90b161cb918d0f1615542bf82db0066489c57b83b1133629649b08a7114c611042218f970e96125484888bb03b20b121d8c555072e463457b82db0ca20ec448c8deb0e6a186c3ed83bd0e7640a2328c55515ee489c3c582db134e297c1548495107622ec327ca690e6e269c59485550ada110429c866903b2303a092c107072e2cb409286d30db6277453b86c9173e2c444fa464b8da6296a092c107072e16f406383ff165a1a6416d881f10061d4c17e83990746427c092935c8c7b176c10241259bf615543478acf15ee1afc09287db14ed04962aa8f071e1e176c092858a8b7b041c1ff839700660b6c5158a35239644bc674809d05361b6436d8a1313a23384806816909571aa411680768537261c4858f5313d20a6c3dc832d065e0aa4252c9a1085f16341c6c3570d850aa630d8fae853746d458887a2820f031c104810684ff186c34385550b0e0424361842f153508263bd809d0949041e2bf84ab0286041c5058a6d0d1e00cc13f4143a6262ad2083c0330afe0aa42558191020e050c34c80c702ce0b6c104829b071a081c96d822f26f50e361548ef50d610a6e2aa8f070da61a3c3aa8b0d21f2311457b8dfb1e1e176c2c58ded07190826019857f055215540c88f0716521b4c34c82db12fe25c450484890d1e1d5457b8dfb0bb60a6c2c54143818e059c5028cc30d52379c4f741078b921f8416d82a909562a041598ea10b920b6c01982a909562a0408387e105661c442aa8f071652082430d8617092a212c45883730acd04f6019872318aa0f5c26b84cf090e0f4426884ad0b8204f40a1834a86e7185c1ef8f3d000a0dca2b3cb290aaa15fc50386871b2641ec61f84c7865a2a8c4d0842f8876131a104c2db006615fc15485551e0e2ca41044319965210bc54b42b38aaa3c1c5948993140a295c18c86870b1200b457b92a4841316247e18208820f00cc2bf84ab231a0c0c8c680330afe0aa42aa84ab03222a0478382db15ee159c4cd8a591412298c6c98d65020e0acc30d84a3952e2ca41ef84a285670cd44cd85551e0e2ca416d8ded0565041e2aa857f1502463457b8f0716520b6c2de81068acf0aa42aa84ab150246342e48af71e0e2ca416d87551e1e2b3431e861b092a22c42b392068c7b1d547878c45155e2ca410244c38792130a302ce5d0da61b6c19089dc8bb7186c24a889f224a300a2ebc7311f5512ae25590048b7b15544cd8a5914da298c4f9861b0ad62a5a255c7dd0985) (ReplayFast.packedGroup 6 0xcc4858987129628ac4ff832b02ce121c5418cbd06be42cc12582490212077c4d086170b06160456886b9085210cc5e9816c821f17243f08033011201bc06392b90e46059c26b8487020e018c0ce8803021e07b413f935715021e6c0ae8711027a0c1616282f987be4962162c0e716520acc6c0858104961af41b98ec4827b4ae4540872309ae121c0b380331416281c6b289fd027a195c79f915285670f7c1f38a97109622ac2b3415d940a175c159832b02b90a16195835f021220ac09c886b02b60e1213fc4b91216261c51589ff07be0cac6c090b306be092c08481df1342185c2c192470d2210a421986a702db28b432b84371425043e0b38255011e05b43ee8725130a23b413f8bf5019603241a780fd021e3fbc5eb926484ff27fc1ef8be72166043c140828302820722031cbeb215a2ff4008801306f60cac2aa801d112e00c445f86d31f422f6465e835f01ce0aa412581090b02018c18c408980de041c0638033011209fc17c80a8811301bc08380c700660a14162808905f31df426a85df095205a48b142c580de031c17c87fd058a135495e872a858b0be420083dd00660a14083806f170e302c008801500260dec2aa8305112e00c445f84c70c36185c38d856f0da6300c7d0853109421d745cf8a970762129416244c78802302c0198b87180610cc1ee8fa10aaa15bc0088013002a22fc0188897013a2e7c25286a7171d0be60378d6d050a031c7f4806f223e00cc0838bfd18160054009837b112e00c445f830505361d4c3b9801d24161a643698cfb1bf62fd4601874705f23e840688c811db50be63698dfb09da185c30d8fab09420f9c2ed429ba23e302c4b091610c150a16037827fa00a2ad43f98d2e83ff07fc12a4139907e2eac414882302123cea037c13900de290c53d8a6f006628cc601872f086646bc53a809d0d4d04e6019806f0b9204e417c809d04fe4ac4104806b050908264ff83df041109fe019806f02720be404e81070fc2172413f890f1316253c5138a3b148a28fc3478c3f0fb624641d183bd0e7620fc0328bab10c2232c14d911709f61de4263883b0c6a0f9c1258c11021a0d8a263c1d3176e23f4334429b82de10041cd427f806601bc09c82f9013a0a6c035827e87633e842aa82a901ce2a5c42a8b290aaa30bc61f832d064626848b7439d95aa1a9a13fd18d0b922ca43cd839d04fe1b643668a6314ae265c3ed83b112320ef4263427f9652155457b8d330552300c2b7856b1336298c5cf8d930e9611046d6827f0c7b3e84252427f980610ec3a585551b26266c2b782a907ce39ec848884b1156034413f456b95e2255439a87db187e24641968997077a39121cec79b0aaa269c52f8a7114d2039c15486cd12aa20ec459864f14e10a6e04e8033073a0a6c36d89d10ad618165cf8a348ad72c444f4429b8066472c0198a2f146a255414d8a2a85f328c44cf89631246296c5208a6d14ee1a3c17c8c2f0c2e186c197832d0fb624641de8e45098f1cec41f824b07ce1d9c1a244a58aaa364c3a5843b105e20fc42c8aa306be2b0c08480dc873b00cc8974139806601bc3c586d3027205ce89d8b1d057d04e603790f3006601bc3c5881f027234543cd8b2902e6266c52c8a7126c2039c7cb8433073a0f747d0853109421d7442590910872486a250cdfb09da48ca1ceca71020e031c7f488030f0a2a443578229236105ce0b98e0682731e2c5964085859e0ac2037c03300de06440428ef714e902160378a6f1486021409c42a7845e06a61b38348827327dc3968a67006618f451940858066290c1908a3280df1f64019806f010a28bc48f899b147e29b42aa8cdd013a27cc1918ead1c6a1c2c531408580de00cc042890f1316253c5138a4119ba027434789eb0646387477b8a011c6a0f7c65e8da7147a0b041248737179d02160378139010a1a3c019830319ba3fbc617413980de021409c82a703510d16363835d08e62a8a153cef70c0a2a020d4c9551dee15541548b290d1e267c900832f065a129209cca5b19ba23c2042c0330b92242c4a58a2b239628c466e89e906463bdc4ff83df1b0225146d383a515da0b0472d824b062606a4442406f806601bc5178a59147e0214073c4750ff502160198a2f0da629642e4808519f637ec073824b07ce205a073c5550552266c4af891f152e212c4558bc91546039c61f826b0d320b12042ca59006628bc2aa82a91336257c48f878b0b921d7454b884b1156021463c863d01cf15544cd895f123e463453187b9187e364c26340858aaa0c8c2b58c2f058a09aa037c78b0066031c0738167010a243c4a78a2714762804898839d06561b4c4f5849715e2156467d8c45155e1cb47268239147a228c11782a7060e01bc3ca852d08ed021604286d30f3604e40b9c7551e1e15543478af71bf62abc5868b29094104e634787f0810b1e2c4858987129628ac4ff8a830eaa160404286170271039e3c58033020e039c487898b144e28ec89886d30d1e26944e98aaf04960d1427d817313d60f24899822f12620d2406583671372076c0948101219a15ba0b9c78b22621b4c51d8033144e1ccc67d894f1316243c1918e1d02e638ba1a2c8d1222d05ce0e983e9177a06bc33140e78da6039c0b98033068a18f677a92e2868b0f245158aaf0f4608bc1a241738f1600cc8bd879b0066))) (q (q (ReplayFast.packedGroup 6 0x15bc214c5570aaa28e2201c01b04422ddc5bd8013023a11f45fd43858c1e0e121d8c32912650e5e8538a54870b300c6468661086623ca1b9c5170a461a121a2c0b5030e2a9218cc4591aad053e079836b0b6643240a743058f664cf217ac31d05e20bd41cc42f38cba360c61142c58aae295215fc81122d10ace1b4859084ff1c14588402b8cba4ad432e857f0bd600aa104c6d50b29071e508857f07be17720d1c5eb01f505ce32e857f1b062fe20b3c6af046208a485780a989e601da04ec1a31d55018e51b937d14d500ce3dd809d1ada00cc13f927b006602741cb80a8806702746b6809d0412071c01980630c7605cc0b38ccf0ee625d40fccd550f5100ce031863b013a0824019827f02e6059c0e387bf0cba1f842e48a77146a269c4b58a0f148a49dc3b985550656200c9339291090e29a45ec8bd71ffa1a1c36689c70216092c57b8d4103f24bba0b9c27f00c605cc3b98d6e838f02743df827f0566018c01985c9038d0ace3c5827f02e5082604e8d6d04110a1600a8b908413018c404880d013a05cc1048ccf14ed08260198063101a20240b985c90f7e071e388865d0fc2071c998828506560822142c28507560f7c3a38cbd17ae24641c3838903ee02e44404285a6620826481894312fe05b450041c7948a28d44d3892b12d6283c369855507be0cac7d08ffd06be092c124810b0212268476281f9036637ec142819189da300a0b9c033072e2d8c8748c0b17fa005400888bf112e00c400e87bf222e05b63a38190813b02740b981c714ea05b43bc80630a860d1415f827f235d071e04e81c714dd05b604e816d13020c14506827f26ed05ce04e8a6f00c62034404923c813b1efc159809d24ae0acc04e82c5249600cc3ec81730b9208242aa80630c76059c39a82f315e2152c19587b1140e1fac1698974813b1efc18c82c502da0c1418182b3013a29b43a38a6d006628bc51f899b12be247c0c8c6d303210d164ba8062863305b41598033058a1cbc03183050cba1f842e483b109f602741a28a30813b018c04e8318868b267c4b1892314824734578868f06e62a8c23983850b1a232c0858355092a1d9c1a243b18066445c5fe80150022004c3478555117e225c0188c2f06460cbc48c837310ae2a8c239858d020a03745fa437392320d5e39d873d107d0d162aa8aa3068a11cc1ab858c858b1efc1598373058a495a181c0150022004c47442c585660dcc1628063101a00cc50583ab14160c0c1ef832b071b1c641c3437385660dcc0198a2f147e018c4068a6d0da6266c4af891f0e8e06463a289190aaa20fc0c88aa30f6a11cc21743738566018c406910300c6203401982b3248a15541b943858faa16340d7863086e7178c4ba87d90ade032c39787db165a0eec5d989f4858b1cbc159c7bf05650afe3f582d30f590ace13f8033057e05b4162827f00c60acc04e830518160c662a187790f4d0c1603184011a150b16031880d10121efc159ca7714e21d54369868f12d624ac4d38a450d7e11d41598581141d0ace53b8a710eaa1a3c36980330e66291451a86bf12d624ac2e483770d1e1b0423984750aaa1ee4551887f115a3e7211fc311047e384c20b41c784fe47520b6c7bf0066018c31d816d0566071c0b387d9058a05ca179c5550d1e2bc419589fd0db211bc1c68eca858b1dec46b8802838f05b415980630c760ffc401877b0fb22cb40e387ea856700cc159827f0f7e0afa159c16d00c618ec1ff88030f7e1dec13f91c914f61dec8fc8b2d00c618ec04c8675212a02444ba844d132909fe2f2806282db1efc0198063101220340b6817283bf2c74522416d82da1fac03181c792ea0b5c5cc41918aaa30bc34886930272020c85c416d80c620344048b2c82bb15547ca8ead1b26039c1548ab2821f0a4c1c341078dea1532031c7bb00c5031e8f6894080c71efc031408986463e52031c0890066018c0c8406fa12615b2031c06f1ada041c0318089256200cc063816700d63652083c03300c602240378711020e1f842e4810e827b1d7467e410fa562365409e8d95021e1554594879b01ce0aa419583df197a49647d0835f0496092454b810910ce071c722413d94ae1b340ae410f940a240c4a1897f141e42b4503819d1806110c3a580e7173e043c1f38a97156237b439f85bc821f1554481894312fe283c503856f0c7a300a031c06f1ada018c0448a01018e043c0b382f30d52379c4f5410f80c628f4063806f011228ec083911700664ae4520868702ce2804195819d144e262c48783df197a3fac0878487027a2854460865713d645fc391413d9a9a110423690cd0ad9043e26b8ab50bbe4594649406380de031c95c80890066041c087875302ce04f435492030d4e26142198f5f089a1ca4031819d18062a0c67d827e827b01bc95c810f150200cc044813d0f361d4c38887e10b922ca40ae816d0aaa0aa4182416d8aaa0aa44bf8a0701ce37ec82782b315360cbc63d413d80661d4c4858987129627fc51686870d7e11d42c0410f811201bc08380c7021e499c09e8167090e4d5c2e487e10066022403780c725722a040ae810708063dac594879b02ce177c0ce83dd0e223e8492c82c5150215545028a0b140e039c6b28d93179a27f432b84d1139a010c132413d818e01bc08781070112100c7b585df0972067493383dd2572) (ReplayFast.packedGroup 6 0xdec141870325a20cf447280cb18de32cc88b8fd11fed091600a801100261c5c464832b003e44840198d9d048a155c14488bf112e00c43dc856d0b9e17342118d81097213940fd868f1b6a0c0c15b90ae8e2f091400f9121006636742ab8257002a004c008889700620ddc38b8323065e0cb42b780cb0ada1f3c2e785cd11b605fc20f8441154620ac555886910b220cc0ac80dd0096073c0d3812c8e2f005438b801f224200cc6ce8557002600442b780cb0f9e421c46d47cf9d1208bc4988edd069d1c5e97e87d9003e44841bb8245006636742ab8289002a004c00888bf112e00c470e856d0f7217342118693058213943e78f1a8873155c578424580260054008801f224200cc6ce8557051222fc44b856f0ada09144649039065636040d780b10f72108c54d86210f49091600f9121006636742ab856f0196004c00a80110e2e24b41448377087210542098183034a091412e830f18860a1474483c924a2485c1bd81db1fed091600f9121006636742ab856d051200540098011117e225c0188817048a2eac41f886510763eec689841f1545205e00f9121006636742ab80150026004445f88970c42141c30891171f760dec43588f5105e10f4472443986ee007c89080331b3a155c2b780cb002600540088717125a10e400f9121006636742ab856f030e15b438b8289002a004c00888bf112e00c43e7843d048a23943108611222e23d41bd443987460a2415b83b705863a2420b92171fee076c664837a848b155c2b6843909ca174c7dd80b3035621a44338829152e2a8c122835c8f9f15bc0c3856d117e225c018889317560c8c7f98ab70f7207ec2118aaa8e2f007c89080331b3a155c00a8013002222fc44b80311f5215b448c8b1d0fb60b2c2768bab107e21944548fbb083e141c55184c50e2e1ee2144c01f22420a243d2c7bf222d0a261ee801f224200cc00a801300220a2449687a517d63a240088fb516551e961f383e9003e448400a801300220c8c0198d9d0aba22fc44b80310f721a443498aef152e2f2408492a885132fac1ee83e707d20a22157c01300223a243e7817500e20f1c6824289803e44840198d9d0aba004c00a8011117e225c0188aef10761f6c1d183bd077e0e6c5d5815109ce174a00fc3eb0026005400887e7003e1d6400e401f8512302c00a8013002245ac1448c0b173e3a245dc8303259e0a24605836d12321f9c3b787e90c1a2cd400f837b0fc2004c00a8011008222fc44b803119521f044ba857f11ea16646ce88e50b3618a449a87db05963c0a144c01f06f600540098011117e225c01883eb10a20a149288e8906463fcc5de82890eda1acc35c86bd0bca367440b802f07fa4adc2b28d96851300540098011153e1e9200fcb5f16e20a243a9836d0fc200540098011007600fc30988c3003e10245dc83030e461c94267916d055e2614166828285131d4c32e836d0fc200540098011181620645af860d0c26230c00f840917721d643ed8303050a0eac0fc8289119123d600980150022010401d8ca90b421664306915511e6312400e48f38a961c0c25a440395de1b4c2ae8ba308de31d4312840286db1eec89083eb0026004400a836d24bd233e1b08363065e0cb4716436d8f7a004c00a8011008200ec1b688e503c60dec88b87bb16d644821b6c0150026004401d88f30f7a23d47fb85b311fa233c143836c91fb1ef488b846f0f76448484e8243207d23d63de911711ea486493948f58e021eec89088f316d60dec40a85ab0fae0da4824436d86da2c3a479c8f30f764482479c0fb1b3a1ef4091911691e301d417b41e38b6a1bfc7b040ef81de078c0a343b18bea0ec2476c62318910ec663b8093011e024422c88ed222e00741bd88bf112e00c42f58ccb0bfa367415b86a71696183c36486af0b62081c1188ff71d12198c571866103a214cc1d88c8d1af62eac2398247155523b62ce85fd16951e9686d88c88537157c34a87b88513432c14d41ff8b660134686836d161e025c04a90210f4a2f140ff82888807042456886c50d861d7470741118b4e01341b381130222100c02048e98cea3b5c52948d981ae15ba468c73f14a5232e3db833c918313e41a791ed0af6180a411d231148d207e81080970a3e0796342819503c9205e19187b9177a0d742b285631e81131e0cd84c689a3066c35784c789f210b46b18076866f263c01989aa800b155c3ed856d0596061c2768bab105e019442c889f11aa205c00280dd066e131c26887b8800b001405a904a902f155c2b684ed088210d43a684c701ba02d405987b90e2e4a1a263c56d09da2adc2638aaa8ff7001405992871e461fc628384c48fab07640c084188f371f643de90dc8f0b01c4303429185220e1a1b8c3a906e105ce52a855d02e51cae4de8bd914091c6e18484168e33391c01986568e270e7c1cc81bf1d291c2e1ee83990d8d195e32b8429144d1b1e1f58f588cf3292c5298735149919d6511844114d1196668083628caf10a467246559372304451d464f8cf2360231ec099063918ee121846d0c631d6c36245dda02611548a345db992e27ba2dec5b3171516567c385818e822b1a2b5c3b7177e310a2b3c46908da2a62291d34514b5145e408900689a33e1c77344c79e920c9c3a684a98d2e1ee2252c73f149d128632a80330cb110de019801e885f)) (q (ReplayFast.packedGroup 6 0x184c51240918dbe293a047c08f0121024e6ad858c8123024c04880108e13188c5294655945a1b7c518424f849e35d231dd2f713b9148e1958a0089df16dc02688f289431bd485282f687e7152c17b411188f604421f8c20f000631c419d81871cdd0ec65e48e4d083a15c21bec87d1792055c14b437b8dfa2a2a1b6ce1b01e24e0c85a42fb8d4e13e45b94237943e270c68689dc806300c466580751ece154411b9305009e1f7c3e29020846f332c03a855100ba1f348104031846e332c07582fb006208944ac4303a3c629e217dcf67089611e466582fb260a013c3ef87c509650bee225805d09661f443ef42379ece031c1a5834f0bd615f402e8ccb0bfe112c58a82250fa200c46a2809702ee4e3a063c3c916262044402880f018e005c00c830305f608dc07587bd06963eb402e87d10fa601d42be8fd708be05ac87a8d44846f0c0c17d83dd1626068c40788051022075c3de823706d90c0e06380191626203c402881103ae0f248f88303009e1ef41bd8e0d07361f143e384090d4e025c6a28b9486f72c4c1e480c7018a411a1b6cd830ca90c0e06383c9188208c466542fb818e005c1e48b2b018a33fc7d642af989e270a142c55d0b9d08de6c186570a4648c411b8a291a0223aa11bd0b101ef00bc4dd40c79626075c1e481a321a2031c66582cf2591031e0638201059e03dc0cc904681ef03dc03b834b1f5a13e43e886a683af0f243ef83c906d60d2c0768ed901f6039400a834904020b3c4028041012a0ac40188077012e203c2668c4c808305d470691668063024c048808f06d900561e48014803f28a45fa8a38802b43dc80d401383ae15b2008c36d1302007c93986db003a448400980150022010445f8897006232a412183eb19120d8c60d87b50f6e0cbc5af803f0fce1b0c3068587035e1dbc88b8a970b322f24234841d11ca16742b68934807f2d6c3b6850b0d8900ee3db87b30db630ac3f18abe803b00cc6ce801d0aba1e9200ec015002600441b68981007e236c343801d18161ee43f0801f24e6225c018803b0e6a39e439f86870db6090c615832f065a36cc5a6850d083a0bec3b8403b802a004c008836d007e236c343801d18161ee41918e89003e081c5ea8935183e30ea00ec0150026004401f88db06da260400f92730db600747448323042a0cec1218ff30816098200ec01d00750866404916880770db400f927300220054009894511920f244988c3b019615bc49a401d802a004c008803f11b6007c939836d130200cc36d80410076081c90782351cf201d41e7843309b22fbc3ef801d0e122024396837b0aa20c0c258872711ca1d4c655403f8066367400f927306da260436d80150026004401f89350aae08644968237048615bc06582af079224c4103826106222fbc14242af80260054008803f126a00cc6ce8557003e15b42198e8906462bc41818eb30d5e136403a8232848b20248034237802a004400988c9003e25149394219803e49cc0098015002200fc49a80331b3a155c45f889700623ea43ed856d030e0b2c2768ab1043223241218d8106fa245494385070b9d08660098015002200fc49a80331b3a0db44c0801f24e61b6c3ed8fa9030e0b2c44b88bf0aae15b4276884311a62eac4548865107e227434c803106ee3eec20f8aa3088e2bc43a6863b098900fe01f8c0b046e086400f836d0fb60e8c12283bb040e30ec7444245877e007c939824306da260436d8c05002a004c00888bf112e00c4130826306220c242058411050a2afc40687b506f630ac36186690a1a41542478e64846f0054008801311920db44c080331b3a007c93988bf112e00c43d282431b020fc41f9832b15de2c9c48e421986da26040198d9d003e49cc36d80150026004445f88970062090c10c8237003a1e942ae82890ea61d7412283dd157e0d8c3da832d065e4a7c95b428984861b6c36087b506c20d740d686910d8a3bc46408105021226845558f0512d9091610c88030f7e423c85a84a0846f00cc00a87730e4a1c8c26c84ef22a1086601f8c0b00661f6c1d1801f06da004c00883bb1d120abc61d8231219e164a01fc01f24e600540098011128a232487280150022004c1d888e500663674404837b18de1e9200fc03f003e1e94890403f84320a247f9824904962ef400f9121002a004c0088323007e442412289350066367445f88971d162bbc08489a115a232345cf8df706f624b41818809172d086600980150022091449a803f2212007c89080331b3a3a2411787bf20d2445c7fb855d020a31d487688e4807f0a241b68981007e302c00f91210066367448c8011002600545cf8257117e225c0188749206e1cd439f883f17561b3410c832d25990866343828d10f208646fe86a30f720cbc555841d083e1b0c35f85cd0496143c3b8403f8026004400a801f2242091449a80331b3a332c2fa837b007e3a2411590691fee31a43d2403f802600540088245126a332c144803f046e3e7c4644237846e007c8908015002600440198245126a17fc0ba8ccb0fe63d5211bc7df007f0054009801106460db419a8245126a17d42ff837b0e2e1a64144803b195200fc1d182371fa60cf4659828301963fdc94087068e2f004c00a8011048a24d400f91210d320a240198d9d007600fc40391070fbe3a241d182370646332c2fa85fd05aa) (ReplayFast.packedGroup 6 0x29043dd8a7903af431c0174041808234340eb87d9006603ec2f0881a80831eec4ee824319a2431c02086f91fe627d46708eae8083075c6688b9f13ea0dac4b182370fb60e8c1a583490eee0394907804112db025442445dd8bba3b624b1c1d714f2431c3ec85bb0fae206c3de8a41005e293c402c5e101f508de4ce80fa83af38a453b8489023e075c40282370486258c4b5c7bb14f1258e65189f4900b15fc40241d78afe075c402c80510224d020ebc1d71a1a33424b0c0f11ef5256e72a8a6092b3076433345c786d203c490b85c7069925261f589fa81eb25242ef922101e9252600c809721c1250e1b48a8c92671cbc52648a59cc62dc2407c77d0efe0042039c61319f100f601e80730e0224cc37f8053101e1ef44ae88a51286068c99d87bb12c2188c4b1480f929200f44079106807b00f403986ff0e0224cc5168a1313a21a1c99e8cf4929300f44ac894912b6250c7fa89e892b725243438fef12b21ee24a4c0730dfe1c0449989d9143626fc3de9219147900f63dd80730dfe00f4380893312b6436c928894892b701cc37f81a3007a285c512871716bd00f60d1895b018e00f452a893b0f7a49444b3ca391662292201ec95b03461ef49288d832482324401e495b834601cc3808933114a258c3de8d8321b62584311895a92c7275452a808b13d925660d189590f7a195a4acc0730dfe1c044a181a3128e1ef499d49478f66157450b933d13a923d6523855d14a922963de80730dfe1c0447a89431bc623d44a180730e0224cc45288f5128601cc380895900e61c040d1846f0d0e42744ea89cb126b15747fa48f580e6068c37f86572672203c03986ff0346195c4998935128e286c4f38a1513060c8c47a493580e61bfc49990fb034624d24b0c9fb12bf29ac6d18a1092b728f44accdbb1401252650d89e713fa36144e74943901e43924a0c097012a1e2249dc3e514051fb601789ea81930324047467794220c944fd42c5858a28da039c7bd0f76203c3ef89330cee01d42fc85ef0bfa13dc32b87a700e60bdc3f6802b14d64e5451b47ed8f76031c36387530f7a17bc2fc8d830fd901ce407819b05ee01cc1e946778f7a1eec40787df033624cc03b83d121de0b543638fef0f621ea43a9893b0bea179433b86570fae16443f68d91127b3c94525493b901e1ea43a987bb0d8e1ef49c6893b0c06360c2d787d70fda164249dc5eb159124ce379880f05f506361e48931073e03140c68014925b1bd467048fd93b61cd44ec453b87c20f8c1d3853a91e71abc3f588c091d700cc61a48e5a342423c28e8fd491b727ac6c68619006627ea461c8111a8522be08288ea912f03b47424167957e2752005cb130fbe002c0cd816681d303a404746478c8a191a411c6ef19551dde1b5910a8c8f191c00845bf8b5620549c840e1825a04bc05880e089eb1dd43bb8010890f14c448c8c7e85e700bc520424f8e06093a13fc7250a3a1ca20f4c5b306d603c40a541c781f60bca018cc6f14a900ae382803113f6225c0f48a370f7a16bc9c8880f090e00ac0268b0f012e16fa015c1e9146e16bc382803113f64e4440787bd148e225c53089c904fe00ac0e344878062164213fca6102e6291a0f4c2b30ad203ec2b487bd0e321c1401889fb112e360c0f440318e0a0da406387bd142200c43eb85af0e3209fc24340318f7a204440784f5146e16bc3ee803089eb20443de856909ea2b246c144f58f7a291c2aa80c71422208c3de8a470aaa013462884879c2e29aa0f4c56901f61ef4523870513f6225c4578d0d101e07a407e858a83d316ec026870523a6340c00c81e9012e121c27a48af8ad2236a44bc8110b6a4e42300c73f14950e4e4688a4e80e71ef407d860100e62014063839313de27b4211cc9113f50e4e21180fb0c0201cc40283930e22195c47e4849873e0e640df84088b7f2124810442381f618040398805084628ac5148c91146d108e07d80730c0220141c9842314722dac52a442381f6180403988051b064d241bb80fb00e6180440286570726360c13a8ab718060c8c3dc8f230b9a108c272c4e51f2e19840ac84fd115d0e4e6c192d880e703ec30080c7112e1ef44618073147623946868c25143101ce46180730f7a1c0447980fb0c02031c32b839313d62e844dc439381f618040638393136242c43dd89fa872703ec300865706462e9c4dd8c9107264e442df892d1382428478589be925b1dcc3ef87a70a8e43ba479c8c301f6225c3de8d0d0f76490c6488a17184a28e2461c0fb112e1ef432b88c31a1a4ce2461ca2717f226da039c8c3112e03ec30088f31a1a1ef4039892d142e32443dd8a2491eb23d45fa492d925a24cc49ac441229d24ce6118a64925b1bec17d48fd86462bc45268c9114e523ce3de88c3112e03ec30080c70cae239447989b1137632443dd839291eb2dbc03748f397f22e844f548e593de28ec5d389bc91b729542ab92a0919310041ff8010918703ec44b88c314621ef45098a291456300451348c39a1a1ef44db8a270cae2fe244bc7bb112d22fe5308c6d14f1225e07d8e86902f17b407d437d86fa2a5a3e9c2ad073d1f462538d37211e1c8c392801122c632bc55a819920e90fde3b783f70fcd1f3e3488df48d57116435544ad889612b23d2c45f151e023a3a6c6a90d4e08c422d80768123024452547179432)))) (q (q (q (ReplayFast.packedGroup 6 0x20549e387bb234a2dac8a040a58fb201fc8d78d5d014a44543dd91a5023e1ef417f914116d64f1a17fc6ff0a9616d43d887d704ef09dc40f41f38fb201fc3dd91ae80ff02948c68b4916fe35743c587d911f246940198679123201fc47e90d3244e177417f912d0aae1f6c58e856d0ade1ee41658bab00ca2194146889f1f76107c0b8844703e63bc439a8db30a121dc217fc2ff0fb223e48d2807f21a623f448c80330cf21f0c8c68b7f0fb62e7c1d193c30f7e4504577810316c636cc1038c3a8207157431281030b150bfe48c85dd231a01fc86987d9244e23e48d280330cf22d246ae878b1d4e001417f912c8bbb2dfc03c807b00fa2d8a17fcfc501e21f6447c91a51aba0bfc9e3880d014a44542a5807f21a623f48c687db07460d3c1038c2b04861d4c88d826085ff1f6447c91a5006619e48c68b4916fe2e3a03fc7d911f246940198679132e4f1c48c80a5222a2d245bf8d5d0f162e7c9e1899b1d4e0d9c4138b690c1e1854308914116c601ec03f800505fe177489648278fb223e48d280330cf2265c9e38b9f2786266c7538367167a029488a804d1c423574381918d16922dfc41383ff171600448a0854108fa12d25b4c7d911f246940198679132e4f1c5cf93c313363a9c1b380a5222a46345a48b7f171645043ed82ff074617741cd912d02a23c8a59ec997278e266c59e8ea693371f6447c91a5006619e4608861513352cf63ec88f9234a00cc33c8997278e357405291150e0601342d885a7225a0e148a0499b8fb223e48d280330cf224640528b4916fe35743c581db182218445b1807b0cd2415c75f49979aba029488a87030fb223e48d280330cf2152c4068cb7167a1e9c3bc90b5002244b42ab8b9f278615bc06587db05fe0e8c20083991aa20d3a4b0c36712c123e63e180a5222a46346ae87d911f21b2421b8703041a19e447e8b2b1232266a47cc0a5222a35745b493c70a9646344cb88fd21a62464106899b07de00a43f384170ea623e25b4cd7316fe20b46938bb6932f35cc8c68b4916fe2ea43668a63132e46a439e890119f22a7c1f7891917562d8c7a2887b0a0e2da459c4ba984ae463410683eb1ae62d245bf8d5d0f16496448c903715622d8c443879b80522e1a256c47b095902965d487d9234a02943cd83ef0fce1fa479086290c3e19e49e385e1158244b23cdc7d90f3646bc5d491a51ae61224794918d16662dfc5dbc91916c52ea605284890fb21e6c8d78f29231a1efc8a08ba788de4adc63a4b8f97161efc8a040a5971e02925d2c6c305da1afa5c8c3ef232d029624487d90f3646bc794918d169245042ae8679006602949138b0b234a3c845998cd30e9624645524b8f8fb22e3c3ec879b235e122479487b7231a2dfc1f58b3317720ff47c98919206e42425c7c7bf23491e6e3cd87d9171e19e43ec8033234a03ec5b585e1278d2e3e237918d171e427447e4b8f98de4f1c2ae846f1aba0a1c5e08ea69717183c3ed82cb0aba162c61b86631d421ee42e781a101762eac1bf9138933746349138b4916fe2d8c4cd915914c52e1e189841696ff1d2439d8a6296f714843d34b7397c62a9a254c32d09512d8e5b18a630e9642425b1c73d0e6a40a24cdc7350e96266c55240a78c5a029a5adc64710052cf618d8b3c95f3198433184eb15f12d563ad878d1be62d52106cb5b0eda08325a8c4410dca1ecc3518215042e083c7018833175613ac2ba849b01b2011a5a5c32307f92cce3b68b00965718a41f787e8964f204417d4aa78f762cac5028b270f7a280450886c7005e2a9a595ca110f7a4e6a593c7bd140203ec50187bb17da284258fc62318492c364fe8c6f14011aee3da86bb06c12a761078a9d1e912b962a58ada95c73fbc5784adb8e0632da56bc6f50f4d2b56347832320052b463b9890d921a3322566c50f05c620ea564c4471a1e14e2041c5570b9e17343fd815901061312563c22d19912b0e06580c89567246439d8bab00da1da43f34aa78bc2280a552c74924122aca551c1870ae900160028fa895430ca4069833e953b1ecc3db82e495330c445db904c85230cac4148bc9109624541484a9195c2111a365d227227d0d1670f8b32863f157c18f41738f6a2b6a0b8c023068904fe019813e827b2dac0b940eb8d9604f2060c0330181023e075808e82cb0594047416b82d6023a071c0e3011d0396072808e81f305c404740c5818a023a057c0af011d006600c80f882f300640bc4175803205d208cc0190231005e00b8174951f27849448a22951b27346e78a0a951340b42de87e6933b1efc81649958aae3c024c0c55709d215b24bcc625072125c65298a5f0c1e29124b1c6fb1515250e02089c28f4b032c7d445bd87d629fa227ca5f03b6271a179c7bd046f0bcc52741b796ee03a41a540158332332c2f580eb059e00520a7c57f0cba183c0a7919283670a24862909d02161ecc3da8adb036634a442540418f7629e402080fb149e431c0db4041808227d411b8a4f173e17ac53b41e98aba2bc20dbc7bd05e5053e0198a4e808316cc078857d008204740a780f106d641a476c89430456023c227819b00ed053e2d98017003216f48ce822f09f21e9208ec0f106d6014c0a7811d0f7a257422d8ed927420d3208ec1e906d616cc62581b70b7a451c08e477786461a1c3688dee8083010452782378f7a) (ReplayFast.packedGroup 6 0x24bc4b78ded0b2a291c2ce857d098e332c3318c1105a2072c4e4851f23b604522cac55d1cda16543dc45bf944a2074530813113f648bc33b85a3146e284453c8bad0b762e5c3ef8cc7074a0cf406585bf0bd622fc61189c90b3e360a2dfc57d098e117a2ddca73026220744fd922f14fa19dc2d18a37142229e488e82570d3217ac52a8a73074a24bc4b7926d0da643e42b285630e66474400788208b47095c50883a514fa29e4497896f0ad22eb419e820701a6168c53586d30b7616cc53990f90e66380c6b345b38fbe0bec35784d10b6516ee53582070d2607bc55786c114e61d4c17d86af152616ce37e8b948b47284470f8bad14f226ac497896f0e86460a098c81d200a43941628a37026229e4535856f0b4616cc05a8f8e8b47439451b80db0b4516ce80290e514d62dbc1628a370ade26ac497896f0b461d0c03787b7064e3dcc2b641318b6629cc40e837714f226ac497896f200a2e5c3ef82fb0016295451b82c5074643bc36489fb09c213cc27c856d156e15bc3918eb30d5e036c3a986fd040e04c419d830f064e16422d9c81d14f2439451b9005058a2c4c2b689fb0ade036c55b8a5506ee26ac497896f0fbe43bc27087330b221a5c7a345a3962627ea2c8c82f107e21ac414841f1f7515163ed8a7e8a7f06140c3812e8a43284457389fa857f0afc508451f803605021c9c93d0c460e4a28ec54508ae12da181c98501323f5208ec49f028d017635490590d4e3f5422b844d013226140a04031806201746e3805d146e00c437c87bd00d6291a063c7bd0239017601880c70b5e29ac4f1805d0eee27ea063ca6b00ba27ec07d82c51fe901763de89e3048600c402e829d0606031c65f8aa6860723d41b585bb14d61a1c53f8945154e0c0c5c08a36860703c476c857d08aa404a14ec36b01f6432c0788b471db1017652389e3048629ac018805d009e2724082811d01f60c0c53f91cf0e7e29e428e85470a82404c14e83dd06c50a761cc839b21960a740b780108a3b1bfc07d85af204212d404c918b0a422d143d54303818e4de208eca471b0623d4918403193c600c44e48303144900c6018811d13f6147401e93b08a3b0174018811d13f6278c2d987bd14c228945238a790dde14d4121846f0eee29ac28e8d1d0d5d14764f183110dde211a018c7bd144a01745308a4701f600c215fc82513f501764f1805d144a147415f811d13920c0e3de8302857f27ec28e82bf14f216fc3798a6b13c616ac3bb451d8a3a0afc53c881500ba147c4fd87bd0a7e29ac37993908a7f4d3c51b451f8f7a0afc53c881500ba28944f186dd148e0c0c23789c91c361bcc5e8451d80ba28944f185a30b720c0c4e443058d5e114c0474303948e0c146398a46857f01743de8a25148e11bc4f186ef135624bc4b7909d0f6a090c0b98abf07d20f9c318884a80bb017440a8a79060629ac408912680bb0c0c535805d0dfe29e428e89fb057e449a28ec30300ba1bfc8f4851712bd0c0e37c805d0df2278c40a8a7906221b5c11bc6a903c7081c7c041418e4a1ca428e84d880bb20142da87bd028214fc2a287d702761eec0f1830326f21644809805d1a221e1c68c87231faa12ca0f1c13b0f761ef442890c7046d05062da87d702761eec0f186850dd212d40a087bd0a32148440f8e1b0cb5078e2da87d703c601743dd85b50a3d196e2c8872326b1147e306851f0fad078e2da81e28a3f2d7c2c841e38a3e05062da87bd204104ee37f88150a9623c409d86ff102a152c01e80fb0c1201c417b413b969216d437f88150fae152c0a0857d0276314a0a0c8150dfe1ef45a485b50fae152c3dd844b08aa2d8c0f181410bc242d434287890132025432d47898f4e0dcc26c87b10f120b343944b6396f63d7a5a4c54b102a1bfc2da804f0f7a207a4cdc7e113d6266c4f6496b948e23d46c18ba2860748b453f8a7314f225ac1818a250f7a4604523430380560c0a44dc89b088d2c8607280c8926724cc529496b92d61eec9364afd8eaa28724b5d27d12d5265e53b875514e10ad615a8a9e917f22fc512497b88761a8a074c0e9019124fe595883b0ed23c9a21fcdaf087d24861a6823116420d2a47ecccb079e332c118834f199608c42bd86ae919f332c2f58231104f230435747c38c1e36e47e445298c2214a4330471b93961c6c4fc882713da233c4fd89490f8632447318abf11fa27ba467c82713da1c6c4fc89b1139625144f2824513de22963df8996904f1c6c4fc89cb006627ec3e19089006627ec3e1875312922afc7f7908f15691c6e4e58827136225144f2871b13da00cc4fd87c3114a42243a98b5f0c1a1f4238dc24312f623fc38d89eb020a15742c68103119d1c6e38d860d15fa248238dc9f716c6040407f80fd0db6090c4bd88ff127e2d2448c835d0f6a0cb43618c2b08ca14342cc871b13d2166c4f787bf162e27ea38dd0431f523914090871a96c7090c1b18b498f7e252259ec7bf13d52bf63068641182227ba4cdc949005d265e63489ea91fb436c7f748279396090c4d887bb0f7a25241ac89ea8f871f842eec9490fcd162e3ae8afc8a1327ac6df922a85ff2f644dd41f3902a16ac3eb407f9f8a1f6403f91af03e60bfc75380f106d6307c1a541f38fb207cc8d2807f235e03ec33c83eb0f7a00bc8a042ff8fb201fc8d787bd0fb201fc8d78d5d014a)) (q (ReplayFast.packedGroup 6 0x7141be80ad1729071610387bb00321ef485a82d70e261c2c7f78aa71c322b9c4cd414d80a61ef43dd80971282115c0a687cd08c607146e886a7129a3f5439444638bc203020e2c03d25061ef41e0848313ce2e7c511414d83c220542dc814d038a1f5a22bc1e1102a16e41b58e1b029a07163cc81c50d091126114844900fd11366d08d8913b111261008add0a3d10de65384f30a3d101e02a803508de06ca1d7c32b14190e7631d8a64866f03948ed8148857b015401a832b153e2d7c1fa8dcd1f260ff42878d97010e02f405c88830f72101c1c782bd0e390c764e986ed14810c6600d90ae85f30e1c1c781811cf900e631f8643002100de2a58ad6806b00e44a78037006a0d8c1f587bf12dd0bc62ce8ecc84ef1f5c13b87ae8567205479687a70a863f54391403985660bc401a80390bc200b44a542f1806625bc4ab8619006a00e42c742b392a6157478341ff865a30820b2d367147903ee2008399073601f455d87228147236c4f7409f8d921a9c540407d855a0a940b58161099a01da03dca9f154d01e63848a4480ab01e44c78055134603ec2f08e4280f301e44c5805513461eec5f689aa80f301543de89a280b3167418c405580aa0be44bf405580aa496202bc16500ed01561f589ab066e1efc4c5809f12e6015c12289a700aa260c36c893880af264c307933480ab1574051897700fa01ec03c805900aa015c0ff90290d0e1cfc75087b9133e264c1aa8703178635020ffc0a312ee0dec37e839d130d028627990ee813f027c05081fe847b41a411590b4814708f44d186db014509962798722847b49641f583ae8147028c04f826483ff0414096405d8d52118c85286a720b20174665924c83f31c943d481f905e20c720e3c2d11991031e53f921d089101ae778823d169a143423b40319ede198a015c7db077e1d244214019806201ac0158a7f173e00c4035802b14fe006438285b513f60da43eb8d09102a4792035c03100d6031c68489fa818f01ac01886fb1eb600c437d8b27003101ae035806314d6289401887bd148e1b3c34380c70e0229e4772878d1615031e03587bd0e32291c00c8031018e0a1c46191e8818f4e8c512406b803200c40358a79018e204453f87c51dd204f635386a908b608b42fb8076818f00640358a790b5600c415987d70df629ac2fa912680d700642d58031102a1c0415987d6803301ac0638a7914c200c43de8a47003229ac37d89630d4e28942198c8680331ef4018813d0056289400c896a827b031c8f3406b8f7a00c453080fb146e031c53c8a471b0604f40e38a25005629fc0358ee8827b00c43828c82818f04f407d80c7027a03ec52a803d146e29fc3c5892f12de26ac08f8004827b298400c81ff139204f477141ff8032295401887010f7a291c6c181ff191e2892210c68714790ebe3dd89aa872f108471d437d80ea01c4304421f9f7615ca0f3c74520a6305200cc033003229ac10f8a7903ce03ea10fc0fb0bda0df486585e1006600f401885af14c229fc38087bd148e07fc4e4810520ca28445be89fb177a0f747ab8daf0afa112c07c821f275208e482f437d8066006453586870062432c01e8a7f144a1ef43678a4705660df439a82bf14e6423c3a98b0a86fb1c042e380510f410ace159803083cf17ac893413f81f20e7a00cc03303ce04fc00c8a7e83cf00cc21b81e700610cc63b28c2a827f0e5c09f837d01f60cc4865437d80660df209fc03314f200c408a89750e5e29cc3f59101040e08c416b813f0a410e5e019839714fa0ebc4fd90a5219628dc47787eb0d4e278c10384330db6090c13087db0ada1edc2058abe872f00cc018839701f50ebe01983351d25006600c86a6872f34e4865437d822a25d4198c22d0fd5079e37d843682630f441a780cb0ae900660618ab5220200cc2f287eb0a36429416b82cf245e04fc1cf80f908a600cc07d8019245a29fc2f28130803303e4229803301f61fac0b4845100ee08c44fd822d13c628dc226801902de10cc19890db03ce15d406c89c9028a03f47ed433180664ec2162c52d0c22198214bc3af052d0456198811514fe29e49168a7f0e7e29ac3a38745144a0df451b82c5163a284421b8b9f13f62c4435389e30866115c2b687810f6e0f7455f42c5946e29fc4d5892f14aa0b143ed856d07560efc5d5883f1f52219444e8fbb083e111a1beca7f0e7e29ac3a3874514fa29844d5892f12de11641bd8a8b0d5e278c3648437040e0c4452a87db077e09845aa82411ea214b46bd861515f10cc608a8a7d14f20cc453593b113f60df43f586af0a8a0e8c460437d94c21bac11789e3195629fc3a3874514c226ac497896f16a90cc68f38115903a29e45308115066228941be86990b2a28dc0318ed7072d165640e910702290df6535800b06fa49b44118c6513c50df68538a5508663b5c47e8a36866304540988a11103a29f453c892f12de12241be859514d6002c53988fd146e0b14369868f24da15b43dc86bf06620ccc20e8eda8b2b045440e8595220e28da2cac13114220cac2ca45a38c2a33ca2cac37d210e2952263c68d20110df647581158262284440e8a7913f648bc33b85a3146e2eb42dd87df172e331c53585bf0bd629f45308bad074a0cf410782170dbe1c4471189ab125e25bc52a81150c221a1c3e78e7306f9045652a80cb1356) (ReplayFast.packedGroup 6 0x31cc5f689ba808326dc5138c73142500f600d803d0f7600641f580c101ee01543de80c10cae1eec00c8bed18e6285a01ec01b0f7a030402a8a271372285401e8a3d1a120f0428b8509154d00f651386571581006e00d87bb015a0a1c02087bb160e006200dc5b90f76006400d836b03fe20543eb87bb00320fac3de87bb0032030401e80790f7a1eec00c80c10de61f9c3b7876d00f6243c51c8a3d0e961d245958485027b24640d1407b8f7a1eec00c80c100f61bcc0178a4b188e285a09dc463027d006e3dd801b0082214400c40ad87d6006203dc9d3005e275200dc7bd018201543dd8019007a006c1f5928300f61bec4f5407b8646195c6c84079948a16f40178a5280371bcc35486f3102a0154353807905a60bdc11985490036117203cc8150de62e6c4a680550f761a9c3d4845d0ea6006c119845700f5015606085ab00aa205403c8dc70de604ec09e8287216a1aa416980ad0f5104f609d805500f21bcc40a85ab027a0dba09dc07900aa17dc17e407980aa01e409d870106d207ca09dc0c10f7600643de813b06db274c5f689d48277015409d881500f20db43de883f147a26fc90c8a1a907f015409d87bb0182006441f8c4717da285a41fc7bb00321ef481e901d0ea60dcc4a28aa68df700bc4f6407980aa1eec06080190f7a00f41e08b5f00f2188c35acb9f13d9024e35a90830d45015606087bb00321ef404985f500aa2d7a374c2a507273444424409381261bec09e40938f7600643de809310a22902049c7bb0032024c0ffc8510081024e6e38e710f76030400c87bd0726024c0ff439393a6275447689dc8127251c31190d9012507fe6e387bb00321ef43f28759124629044a1918f0dd101561c9912a806b00d40ff402b80aa00aa41dc0551ff1079e02a81e68b2300d402a8590906300d402a8b50905f015401a8b54905700d402a8f0c905300d402a8af8904300d402a893e8b1700d402a858a852300d402a8290903f015401a8acc9037015401a8a98902f015401a8aa4836700d402a81b2800b00d402a8004902300d402a8ab2876300d41d8437180aa0dc229dc0350a75160602a858087e301541f8448780aa121a2b3c03500aa159a144c03500aa0a22201c055006a100a0b8c03500aa05c2402c03500aa3dca135c05504d50c7e02a831e840b01541024139806a015409c43d5806a0f523f5c03500aa391211fc055006a08fa037c055006a01ba0aec03500aa05721abc05506ad05b602a803502d9082602a82088f9b00d44b247cb806a01547d547c9806a36da365c0550d95122e01a848a8f8f01546ff47c580aa3e323d8c03500aa2f323d7c055006a3cf23d0c055006a366a3cec0351c9d1e6601a805518f51e2602a8c188f0300d47c5477580aa00d4418406d806a0154036462b80aa00d4315476980aa00d4579471d80aa00d448a470b806a01546da4709806a01543b4470580aa433237cc05511251bbe01a8dfc8dd3015401a8f768d9f00d47ff4697806a01544d6467d806a01544d4465b80aa00d46ec463f806a26320b9c03502e518ee02a80351e9918c602a89888b8f015477d45bf80aa26822ddc0351c9916be01a8e028b2b00d472b434580aa00d41a2458f806a01547174577806a35ea2a2c03500aa365a004c0350011148601a882a8a3700d45e444a7806a20a224ac0351555121601a8055152d120e01a80551095118e02a803510750f6601a805509290eb601a80551081021e01a8055010d0a7602a882e85030154421406580aa0192113c055107d068e02a8ab0827f01545d540f5806a353a061c055153503063de80c10bc21ef406187bb0182371c07a85eb03464d4c09f8a3d0502274a09fc7bd018604fc3dd80c11b8e0a7407a85eb03464d4c11389bf135e0a0681e8b1d0ea6146c5534227820a1eec00c81a307d62dac8e1836283471ef406080c30b5e03d409f85eb0f761c141b487d71036205c86584a716fa4c1411583d905a20d343ce8aa90af6327209fc1a30f7a1eec09f8b9f26a504fe00c89eb16d627ba046c08d223d03d63de80c10186371c03f81a30f7a1eec00c9195243a1f92061c545027e0a043de87bb00321fac11882cf05ae030c35391df07320f742a740c38a8a0a043f5822d00a60b5c11382cf05a608c403a813f0f7a03043dd80190186114c2bb857b08c60e7c0648aa7075a4e343e484831ad203d408d44838f7a41c458743ad875a4762231c7bd01820a0422985450fd608b411382310f7603e45b9413f8f7a030486582810fd61eec1168231059e089c16b8aa9027e2dca140c7bd01821eec23184830a421dd4242854500ea15342c791a10e524534553905904060b44166828100a62f8c4ae834f202e254404742818e021ec43e482808b1f118c241852109ea1d4c3dd80190e42163c0b783a1811a0e822c7c5210ea61eec03d45458f7a432c060452189061c8c24184630a42458c3de80c120e63bbc6ab87c70f961e9a290c7230e4a41cc16687ad0f8a1eaa28dc7bd24fe0302241c4830f7a068c86e448383461eec00c807f14d2288c90e8a710d9e2b3a231c1a30f762e143de912b16d6006222bc7bb05ae1c4a1b9d08f21690bf6379874c838b0a1c09d414d8dba2c2a03dc07b003102b640a86f3015a19f40ca88f11e5601da056c8150de60dbc0a6803d06e6004417e86a70d52))) (q (q (ReplayFast.packedGroup 6 0x27b42df851b047a20d44dd804b0b2e2fe2320c7bf14710db637e836c84d7006c47c8a50847328e448984291232260a07bc23904d627b407b8353973e294a07bc64114720d4c306877f01ed0d4e13589ed0646006c52889a7101a191c3208a390e56152c56d89d504861b6c65f905f14063e44526868f06a61ee2135c9a70c8e1fd4395925114a6065c1358a290c8e280c2f990b520262e62135c64705b6190451c860d12263b14606810b04d60cb412c419787be065a4d3ca4f134e294c3958b1d140626ac85a872f211e29324d5c9a71452294c00d8a511226293c32089a982da28e24d3cb83134729543ffc809134519063208239970629520cbc32b075632fc6be83870472065a3fac60d07ba1ffc6d2477f8bea195a395c7f517062954323877b0efe293c526872b1347086480389a193da02cc50147f58ea61fd45c68a54927715843dc4141a33e0502445cdcd1f7203fc061407d83620bac3ba405785560a9403e80110996426402b48818e8a04ea421c01b0db6294233fc749034511f623e85248c2f1a1c106881686df16c44214259821216fa127c3e9090906ee1b386fd0375079e12181e6833f1a1c1bd8a4a81670f7c1d28415064a0cf40c1824f1d7a0b045d68387185207c40cf80b30cfe2202127ca4f074a0c941bb867307be093c04e8bad067a32fc81c82c10826003412c80b10242222a14dcc2f1451093e50183a5064a1e2c127893b053629241ef809d08d62afc30b82c106de104a4cfc885062524ee5018325074a0cf452a893b0c5a104c20a8c2903061b3c0598e768537280c4128a5310262b4452690390d1e160c6d3424f940620945298325074a0cf45d68913049e2d7c5248a5510262b44526829b197e40e43398bd903de04240c191190a4221ca127ca03049e15fc50183a5064a1e2c5d6833d1c460f7c65f90390582104c7248259001a02c4445c10d0626222c431424f80360e9419a83df06561e2c4898a39175a32fc1608413040e08e40f78259001a0c1c4ea8313049e22143e680f69337244c164813f0d42264e2d7856c931f1a4c25346b58d6a1efc52a87490e8a292c2768a4f0ada23bc3db8c1d13a90b1e3a483bf058e15a4489813f17aa1edc32b85af03de306c4c6c7bf14a925be019801b14a2244c0b68a2912de08f44dd820906f6285a4b7c0330036294448987e112de0a244c5c75306e52626525803314d5261e085835f130b06c46064983965e064409d497fa2b61e124bbc3b903111ea625e85cc8137441c8718a0d198e332c16a82d105ae4a34537868f0136145628a919a81370f7c88389f701361d4c3d48a21271a1b24585883c8f5325144ef8ec3049d026e3d487ad0a9a1c0c04d89de81430284391497587922fba4b9c439146525be4ea803313c525ae3ed8919059613b441d496595d21bba04ec3e9013a1052036c06d027e068c3f3881f10de301a4b1c3eb166a2d7c36d8d7312c22afc01d84830f6a0cbc43092b70b0e04324b0c24306c50086010802504cd257e191833d05822ef4659822701623ae24aec3231e75255e56386a892a7377c11d82bc887f10fc2be84f90c0e063c56249518aca030a4a7cb2b1e62118a4a5c0b106bd0c06392906d0f5909461288253060235aa4a3c027004615ca4a1c007098a3eea4a0c85f0c221854242810d1e75109e7628b29084e2ffa49fc0b302fe056249ec66303b6001203cc32d00f2056249cc443180524565958dc9090923d62428741034523c60ee83ad10e514de29b8065117523ae7e38462885b10b4353407b80f6285246dc87d0909053e0a78a5a9187034c06d803c917f144472848ab92aa16fa3ccc7cf0f31225e3c68cb4912729f451289c913c6090c944484b91ca3fb223fc47f19cd147e2fe8ccb0bd643bc86b8682854717f466585eb0546147a422c7030a8e12da421c04d06ce225c4b048418502223241fc541096904b641f8a5507de410c4898919173e1fa40d7802910820a7442c813f082e32241b1835f0b5e096c197856f025a0372420c4ed194120fe32e8a55107e35cc3ba483f96be295240acf9116b51f5e2318580808f011c41b84828f7b0efc0d147bb929a21123c2c46304ed1d8e24a82768e571cbc5294701938a20f46398a208dff1edc0e2445788ae131237dc2811d511bce2fe8ccb0fba4e9231ec0f119961f742da45b980ea1e122dac367229116ae16c8cca8a2f41c4064414f829e2902284d2dd18b1115e4558484878303c491c42f785ee4e3431e854c86df021c446831286db08b4584436b845e3eca1b4c0f3221e01da17ed0590d5d0bce0e987b085a727b480d8a02856724bc3b1891e850f29f48ae8a6a84ef1cf439d813e84672974521934d0c1e00cc52841ff83b2074c769813e83e733ec2df8b4e82e71ed414481731a52120a0e2d2b70b190306253848280371eec3de80c10036360c5af801881ef2e8c50b40ad8e5628ea03dcc6d137101e6290886a80ab2afc07a404183a6043200dc7bb00320fac00d85b501821eec00c87bd00821d4c3ac82f3102a1bfc2a581c504ed01063f38018807b125409f401b80361ef43dd8019007a01541218041142a26d41f5835880ab1ef406087bb06da0062020c7bd00aa030432b801b00821eec00c807910a2290403d8ac1147901ee3de80c10f7600641f586f30fce1d4c159932c80f3) (ReplayFast.packedGroup 6 0x244c3968a4d199603ec07582a5173206346ce822b09f6206c4ea40918036294452a80b313da450c52786990122007452489130e5a293403680b71406332c1528d2f031a0f741158166816f1ee41ef8cbf207202f405b86a3072e07dc20b87930cd107de3a0874303b207fc2c0838f03ee125205bd039017a03f465f83df0ad2081c0f7831f083612541648581016e07647e3431f811e0d3c71b80c88593002442640b7817a157c3e6810b0b06146c2c084850a5a2562059cb9f14a6006c528801d1492295448982c90d1e02cc52786d30eaa1ccc3968731188a0c8c578842512aa483467d831f017a02dc5de833d07d20ee420585770f290c7e24a8875027e086c14dc3b9188502ce0598a0306461efc51c90e705350bfe1cc82a519950b265268b9f14a602cc5018a550592293c050c77301422fba164c01b14a2007452480b31406244c369831f05920f741ff840119662bb42098415206e3674185878f03a613ec1918cfb177a12142c7833d01623842164c31f149a294c1a983230166280c52990ef09c20f2c489833b0592332c51442c98592387409f86fb0d0e083c17f435395760d4a1acc6bb0b190c7e5268a530166280c1d1831f06b203ec407435987460d4e0598a0307321c8c0598a0319ee13cc02b900c863f0e8c9598a5285ff16bc3dc42738652129a136c63504d70eb4463423f8e6204fa11cc0570e45071608090388367032c0788905137506b62ff851e834f00744b3406d803a292400d8a51122601b452582a314a6069c52a882d035a280c3a58d251df2205a0d6ca55192a35aa0d3c06d14960a8c52981ad034e35aa0d6c01b14a21efc51c806d14961a1c50180b3123a27b44ea822120d20bfa0d3c773094901b60d381ad140602cc4f6806d04521efc51c81b3149e23bc0dcc94513a906ce00e8a490d5e10cc22c8c85142d069e0d38a03035b0ab421b41a794aa069c1518a52834f00745248913104a27b4692882d07ee118c2e38a4f11de3a444ea419f8e96205a036c01b14a21b2442186cd1e7227543558a4a803b007403641959c3a036c64f406d94aa2144036401d8f7e0072096c22b199103de0e78101025100760ca89ed025a294c00e819f1495007600e874100d9007600d8a51003a28e4036878b034e02445258195025a294c07b865d12263e846648c0317ea0adc21d81a3044e21bc42b81ad13aa0c4420b866b019e049c34b8266835b007451c8bf5019604b4529819513da33242fc81ad045649746ad9039140506b66648bf5079e032c2da41a7832a27b40968a53033f007451c8cc9180610cc8874195803a03dc0368a391f4204b452980b3140619745de8e8b20b63fcc0ca84e11f4643bc0d3911910da067c3ef880914aa3e9c11f846313aa0c2c3b089570d921e520d3c06d0166280c0968a53032a03dc20b831113aa069c52a8fe1149a067c4258cc8834f04b43ff8a52833f1d045254195803a01b451c80f706460b0482d8e8b1f4204b4529865d1226068c43781dd082e1ec47d389a2825b006c528801d00da244c4d440f780da03dc529860100da006c52886d30259056e0d68984825b03dc529806d003a28e46018433173e27b43578207045e3e0c4ea40f781ee20241f58a5481ef03dc529812d19920f2c1e789a0825b03dc3ef8a5281ef28e43ed83a3077e0ef41d583bb0816280c4f6801d00da0f74601872f17ea29340658cf707360e6402b843300da244c39f87451496068c113889d0d4e1abc39186c92606081c3a989d504c21e5413382eb0c7e124454840a5925215c2040c7390e6e04fa036ca4f014a27b4036925114a501b652780a513da03dc1f5801d0cba244c48c87e716be2cd43ed83bd010215fc6698191047201b417683588103007452780a513da03dc1f589190fb60ef459a8b5f0fc219744898a39025a1ad409f81a3118a221c31780810f3503de07b8a170036294400e8913131a28e42148c7508de1b640d992b713aa1a1c4778a4a81ef29549288a53101a006c00e856901ee263451c837d18062fd43ed843301960e8c1a5834f0892056c5c4837504da2cfa0adc54b0cf606541398077125a08d2007c3df074a0c8c70e8f5d197e0cf4007838901a6069c0ad87b910d2156425340a5949e02cc5018b9f21b6294a00ec01d13da0d4c2fa8a28803b02945258a29003a293c2fa88d0814b007452781b914aa08645298b1d14061904529896f126500760dc9251003a292c0528a1700362944489898d147211bc0d988ef13a90076529819f003629440528a170dca06e452a880d01ee244c4c68a390d0e20042378753198a0714401831f08020ffc27d801c83cb011407041b990a2293c0dc8a5321b6280c059925113d906e65148a4f216a006c3f08a29033e1f6c1d183bb13da06e4374826a837308c44778c3a833f2c7450140a59452067c52785f514a6029452a83eb17721f9c5268753216a2c748478a02814b03dc2fa8a530a9616a440690b50d0a06e43bd87790ee600740f089bb18ee02920dcc0f7101a1a1440181b90fb607941dd89ed01e24d543d6419f90a229540cf87bf1472165c50180b317b225144f689bb047a27522cbc7530eaa0dcc526419f94aa006c52889130b2e067c4ea82890c81165e00d8a510da633ec52a848912261afc61586c113aa092c3208dfb08ea0c7c3dc8323065e)) (q (ReplayFast.packedGroup 6 0x29fc3c584a4897b032c2bd8680894b17d408a447d80660072179c1d905e508067d28417166a2cac47840858402021209ac1351671119e19187c88893313c51d44378cc21e5c331442f883e1392214ca3d1802286a212c723152613346ab8076882309946ac440b89e61c9a1ffc80f1d290f6e0cd83da86fb274c50a882314810d560e983ef08290096011802506810d4e5538a0c8033006453e403d898212f401e43378e6e089a18fc0250f16085c10782151b22155c37785630aca222428d852110b20c7c50883a520c20cf40ed81d901bd0c7e30987e50eda245208bc3cb054a045a176c1a3204d0b4e8178226858f1d1441742c388c6372a0b3c72518ee007e391907322a1007600f816713da0074651421b8b7e0ca449d401d803e00745af417189da1f1a00ec01b14a205c4366801d1492007c0b389ed1a4e35cc41684850c32086c00180071e922a74427421b803a292400f8619003629440b886cd0d0e059c4f68d271ae620b424284631226086c1618aed0fce04fc35e91b706462ef495b80bd817a1512161c3eb003d086e36686871f2a40dc10b83290fc61a8c28d841d169d05c600f8b71003a292400f81710c32059c4f68d271ae620b4241886108c6221443a87e30eb20c8c6518bbd157e0b0412483130436105c19f81db1ba505c65af801e82cf007c1f5801d1492007c6938167137605c43f487e7166a0b1c1618a52858f007452481db003e244c3ed83bd082e0b8c82a862a8587007452481db066a1f6420b841505c6207c1618885111e22cc1e18061030e19a43c885c30a71059e0b88a03066a007c00d8a51003a292408f83eb02ce0f2416380b713aa349c4b142c7803e00745248a291a4e2dac3f38b35034f069c2b781ff83fe214c15e80dd030e119a15ec0b5129507fe42e84631ba60bb41b141a78f6e069a0d9c56f193e069e2ad854482cf007c1f58335003a29244898a53034e07fc51486b51a4e24640b387db077a2d7c59a81b283ff006c528801d1492007c1f581a7023e05c4501914709f2404c05b89d50fd2187c4b141b3902218ac822883a82cf294c0b387da82e3007c00e8a4916be2a7c69383e5122605c40ed8eeb082e0e9c1d4881f20aa04fa0b8c01f003a29241f28b31153e349c059cb3506560af40018544803f0b1c05989ed14aa007452487bf147206cc05989ed003e292c0b88a53058e29543df8a39183e006c528891306960d3c11789d503fe0dd2163c17114a6006c05989ed003e292c52a8913145224643ed83a3077a0b1c065834b069e08bc1ba811f03ca15b4276813f044e215c06e80b501621efc31d8e0b14710b1e3df842e83ff101c50b81b98b623b320b8c01f149602cc4f6801d1492244c0b88a0303720e8c1e884e103db0cac1ef9039070e0e2420a8413057202e40ff41b994aa07b44dd82a7037107b65f78a4f003a07b44ea822f11e507b600e8a4907be3bca0b8ca55016627b400f8a4b1626201c527801b003a0f24528817113760a9c4ea83110dda078c1e4882682e3006c00e801f149602cc4f683c9119e28a45248a551626201c52783770fb2244c08f81db03da05c4161841707ba0e6c9c9893118c20d2a0f6c01d1492076c08f84151b320f744ea839b045e428a0b8c1db1f8e19a4636852d0a661be40c38575193e03dc1cb806d9136121200fc01f00da28a400d8a51003a29240b889bb03b602cc4f68a551226294c48c90570e7e1f6c0f68065117600c416384410dca38fa164c50104d9007e00e8a4902e226ec0ed80b313da007c1d183c9082a0f7c501401f8fb201b400e8a4902e226ec0ed80b313da295448981ed20ae2fbc527872d18da30443348a4d142e183429387930832105c29d83dd14061be4169839b01f60aac67b8187101e004402b847d003d07de3d9869c82e31a1c0b841ed89c21d243a08a53149e0f445f7417194aa01b40b881e58f7e195a0b8c06d003a29245148171016627b452a89130f720cac61f832d140607941f381ed031a07646f6856d0cd210ec28d863e83db1d2c3a18a5312ea293a0f2c415206e07640c6c8050ad9056e0e9815b082905c603680b302ce294c1d18a5502e206343a08bef149d05c60c38170831b01b40598167023e295448982cb0df2089c42b817101ba02c481c41718f7e007a0b3c11f1452244c1de83bf0e92089c42b81670ada3de42ba416793da047c39f801d1492059c4ea8367077a244c1df874900ca22ec1138857027e293c21984410876285c018804d0e06072c0b881ed0006037421785a7066e11ec25941718e9216bc7c781710add059e1de8913077e1d2403288bb044e20dc00d8a51003a292437380910416266a048ce4100620124208826680db1a6405989ed003a02440368167031a03c40f283a3069e16e411a41e581221f6c529418d8122294c4dd87db0122294c00e8a4902ce2754059856912260efc0ed90570e7e30448db8669044e019428088571176079429c41678122294c2b4801b14a202cc4f6801d1492244c36686870e7e1cd43ed874b0e920e8c1df8227027e019442b828d117602dc4dd81db1822038433480310a02123c5d28771169d02de078921680db1a64048806d0cf102463438a55016627b4048832b140602dc1ee835502ce33fc6654167803a292406580f1107226ea05bc9ed0792450c527801d1492) (ReplayFast.packedGroup 6 0x10968698b410e2210942cb8a2c884b434c3ed83bd077e2d0458e87190e921a1c09f87b910ca322c146c5cd0ba606ac83540b98f7e028404b80570ee61e2c05c841b0e4612e41348033003a0a34522897108490a361468033003a36a451e84258aba1732146c033003a1f8438886cd0d0e1f6c1df83bd168200ac3a488dd044e00d421242698e4612e42c440b980361efc050809700ae1dcc05c828d258a00cc00e871121a609a45a083771ad602bc21f8a5f14d229144b892e10cc61a1c2ae85cd0b9e1a8c0ec842e887f1f6c5cf91fb13d627bc89e8196851b00cc00e8057012e02843df85690ee61f843c5843f09c614445cf828c8a23129452244e3803629741198c11138910fe05c8033003a025c05087bf0ee610fc02685b10e461c0c27184f11089138e26c909b107d10fe0ef8b9f13d627bc63789e6817300cc00e8057012e02843df8773017210fc1b780b707461f6c0efc53d03bd10fe019801d0ee6025c05080570f7e1e2c05c843f066a15a43f0828c897b16fc06183e706c51296019801d0aba25c490f428d851a297c4b884a4851b1c4425e891714ae28ec4de86cd0d0e15743ed8b1d077e0ef45028749027e2bdc0818d6b10ca22a414680af02b2038c26285d2897b12f44878a3d084226e436681db18221f6c8db86150c220efc1de8227027e19a442b846305da0384266c48f174912f63078c1111ee26fc3438196887f006c52e8a43087e31a44e2443f803629741b78c6f144102e600d8033003a15a405c8a5d14f6299c521823313be006c49382ab0e921d2c6f6843f08e6323221fc227113a157434b8ba3088a39e2155c55d1cce173a071c47301c637ea05cd0d3168200cc00e82ab14be29a4522897113c2198c343855d191a2bdc7e48f970cc207642e685cf08e602e4271865a8557006c019801d0fb60e8c21f82ab1ad6023c98342aba66616a4155443f97be483c39244258d9a1ee423586ef0823092467d8cc50a1a1dc2181c5650aae0c8c621820f0dde222483081d903b61f22180d037170d0aae6088b1a84d34dcc6e042658f721f3c55f8565092a3e220efca5f191a2912050cbef03be02843b9819b25e5077e40387730fbe09941e841978e922e2a0a0ce1714d1038e5d28770812f1dcc02b880d03be025c25e8b5b01c6283c1ef8141128a152c56d89e081c7038c00d877300ae20340ef8097097a2d6c50683df02822b9499740e38ee6015c3df8097097a1c444068b5b05b600cc00e87e10f16065c4818a01140e157434386cd01c6152c56d89cd048630ac3a58cc50a1a1dc401588dc83bf203456841398d161a3409c40978ee6015c40683dd012e232456881410a96077c36487a683bf1dcc02b880d07ba025c4648ad10282152c3df8033003a077c4818a0f1402281c2ae868712321ee4196832f0e961d2409f87a7092a1c0c23989cd256e25820efc80d15a21efc0ef8057101a2b44019801d0aba09a2138c703176909a61958b1d1b2229a20a0c7bf006600741348f2904e2050450042719e52077c0a0c55d0282038a134c01b075e290c533855d1b2105063da84210d0e246c08dcaef0f31038e0718ba7179627f2071c5230f71025e3b980970e450266191879908421ee204bc5430c8a20345f990db0ee6423c85a80e3031e066c3e981990f7e026404b8057006600743c584d301921eb43d3830101fa046c364870304e2407c08f8b41184e001447440e38ee600cc132860880af015c40687730e464a3401991510a863f540718c130022100475140e380ae20343b9928d22a2150c39180330a9213643df8037097a200c5ad860d0ce20a7c18184250dee1f8438c8de317464cea02bc5b9251a0aac3b9872300ae100400885110fe6454202bc5b9251a1dcc6b5872300ae038c35386af0dee09a41cd84f32025038e2dc841101424a343b98d6b0e46015c3df8033003a4eb427881410736038c1d180c901fa1f6c2668a5e882316e405087bf0ee61c8c25c8699006600743f087110f16104438c85cd00b625c46c5896b0ad9104600d928d0ee616e46b5872300ae02843df803318ee059c2e287f308220e6c21f84f12025170e637933a8b731dcc391928d006616e437a83038d520c0c35345b98ee61c8c3df907309724a348a888070b7200cc00e85cd0aba4ac22dcc033003a25c42d4d333163a363a2cbc96b229d162600d8033003a290c2ae82330b99160e00d91ae8a77006c78c452d806600747918a3483e703ac0f9423984721c9228fc0e3019113963b883d911bd13367e48a44897b203440a44a59822271a13eca45232a16220b5ca5f089e198a0a4c56d0ade035c4024145a28e13e405b90692296404c85f411794fe129453c89c9125e0514535814913f60c8c7ca816b01963f0419f8c71067a278c10383b90bd60074665811714e61a243dc86ef066d05ae53f89c919960adc2f5801d1fa2129453c814913f60c8c0a28a6b21b629842bf892f0ad205ac20d88e514e61a2439b87b907e21594377851b044e25046f6416b94fe27240d68fd1086617fc2fe84a514f205240a290db23b6117c064816b25024e9a0a4c14514d6436c00c9147079202dc2f58433118235c41038afe828b436c0a283c9119d05164fd8323097a006c63b90db0b3e3f442fe85ff08a606b48ed80c902d6337c0a48147028a09f425544a58036))))) (q (q (q (ReplayFast.packedGroup 6 0x78e1ae824904ba09920e6c193227a07347f781738f7205cc23e41cd848a0696051805713ea064c81a40a3832627c49e4847d032645d4403878b13e610fc4f886cd11fe028c3db855713d2439c3ef89e5074600341ef8945197e09241c384130dde0a3c4448312814706940c989f122ea07344f98af101461d943b3848508c622cc39b87391fde23fc0d1878b21b627bc0ec8030814710fc0c989f10d9a27cc23e8af122ea1e2c0e688ff169e1cdc39c81e313ca1efc86d89eb13de028c6f68bff08ea0bb20f1c3771fdd06960c9847d22ea069486d85a313dd07360c989f1039a069421f89f30d9a13dc4f2847d11fe3fbc65f8af10f9e25420e6c19313e245d40e6865313f107363f090e70f7e27a438c8ac0834b064c4f893c913ca0f8c23e815513e623fc0d283a7075207343db85570aca0e3c4f482930bea00f44f786150ba1073657189f2834b0f8c0aa838b0712104c20a82b905261edc19981cd034a00f42ea419383c60e142018192801b1a3c006915689ef1a3c3b28b008807100c4f28bef198e17ec4a281e51395100e21f805713e61a3c23e8193100e2fbc663819b00ee180c55e82d70a2a3ccc4f386f30a9a1b6437b87ad0ea64e021c2c1e300ae27cc347838513f21cec39e840313d2015c4f9868f08fa10fc3df89eb18ee15744f384998db22e9a201c37708fa155c3df89eb185e300c2b7832f065a45e404943858f161a6486d90e713de1efc4f489eb01463b1423a846f180611cc274866083c7078c4fc8385087e27d432288ff080627a40b68b3c880711f459e843f11fe37ec144840313960dec4f341e383c627bc24c89f308fa202480385f513d2155c571449990121f7c80389e5172e332416b89450b66272a1c2c1e313de1d4c63c8385101224321c2c9f9070a27d43ae875b11fe11f43df89eb0c4a12143a3874502790e1659e838518f21d4c392849913d23bd4258c6a70d5e1bf44a6449988b20dec4b4438593ce11f43df8c8f13d50b9e29a8f510f2a0c2c173846d070a185424188370cd20bcc0ed84ed26950b9e29a82e71ea2126424984ed1dc219a21c2c5350cce379417941e388fa078c4f38c6f1679078e0f1864513ea0e1425889cb0086305a258c47d0dd2013437e89b103b61efc32e89eb014632347638666870b078c23e84f7009a22944d841e388fa1ba40f184f70dfa1efc32e89eb014632341c2846513d212c42d88527176226c227bc65d09121a6423e84f713d6028c64684730b1216c460889b08b1327ac2ae865d014627a42c48fa917fe15b46f68981023e1bfe7368de089ef169c38d41e388fa1ba427b864513ea272c18889cb03c61aba27bc65d0dfa3aec27b84b68dd310cc22c8ed713d11b9e348840282e7157459e410b821605ca368c4eb0f29194e02b807e82731ecc09c44278c1e109a0aec32302b9001e368800680030c9c000428d8f6e0a32326c7b50dfd08e66b582388c0f08f41b745c98b92181a304c5c90c11180e2e4860282f317240bc40178b92005a0bac5c902e9137e2e484de89bb172426e44d98b9213620bbc5c902ed03e62e48652803b03e400e45e98bd200722f6c5ed003917c62f8801c8bb3176400e416982d200720b7c16f003917ae2f5801c8bdf17bc00e46498c9a007231bc6370039179e2f3801c8bcb179400e45e38bc600722f0c5e10039135626a801c8b23192400e44d789ae0072267c4cf00390fc63c580a082731ed409c409380461642035c6870125008601087c4800f001c035400180020fc2037c06f06791ad60b1936880ab1ed402a439d873a150a28ac8070a29096608582588d572a3c29644ab8cd62f420f2c6f7095500ce01981e489d313a4564469d8046230a342c027100916b603a8df08917009c24544ad8b3a12b2077c5ad01dd0c7618e84e28d031224794467b8d9a006232ac6550949058e0b185c08c97192c2e04679a0de14b2338d00b0a5919ae6b880188caf2a1c2dc464795061292322ca85087d177e2ef801c8a3f476c28f401b803646aa04dc01b0135190600d897284f7006c13d428780360a1a119c01b046518ee00d93068c6b006c380462f8036224a08ac01b02290ebe00d83ae813f006c04f4601803649ea0a1c01b02850e5600d83948bf3006c99745c7803630ea1bac01b06e9171600d89de8b83006c52e45b98036249a2cbc01b1039162600d85c08a93006c5374543803629d229ec01b103114b600d8a7a8a23006c51044e38036290a252c01b146510fe00d89f6884b006c4e2426980361f02110c01b0e1d077e00d8706832f006c53340b980361c32050c01b1501025e1109324811b006c52e80570032025c3068613003a02843a984f5011a49ea050c0970036297402b80190c2600743068a7b163a1f441a9409780ae2d7c00c40578e221e2c3b98057012e02843df80b904d210943f08719006600743c5842f032e297c5228a3503be1294381804d070910be013890b1806243a0cbc42f1456289c68b8197145910be2178a5714761b3434387db18061ee41d583bf077a10ec221813f15ee219445484c5051910be49e8da90c222b043ed856d077e0ef4221800505da31aa212c01b006600743c58a5d14f608cc519801b124e24f2134c269006600743f090d31682109452f8a69148a25c451a852d13c2168c6468aef127237b473384730cb5) (q (ReplayFast.packedGroup 6 0x5e403d81c981f6203c847405183be05e43df805082f3332c03d9107056e23f42fe85ff0bd617d42cb817901e207140e491471dde41645ef41c98d8e1aac530892f144a29ac5238a110e1a15747cb832b1bca38e409c8ec0838b34bc15285ad12da462c0ba84d90b6905e60ef807b0546023c20d80cb0bea441c2cb88fd0bd60b3c32486c700b604643878b17203104663638a61137a28141268b350656222a07cc5f50bd603e466585ff220e165c0e281eb11fa192408c840502f207220e2c4f50e461c94269829f002101ee0e287bf11fa07148a1807b01e2332c1e785fd0bea154c2ff85eb155a0954668933b1802378a12ac5ad19fe2c5446484010fee1fe40ba84df0a4a11946468f1080f701ec0efc8fd0456332a03dc1c50f7e0714028d1430bea01442f581df0dd202b421b860f00f5077e8a188fd0bfe332c2f581ad1732005404785c703be095414182cd073e406c142c40102e9071647e85fd0bfe332c2f585f5038a047c07883cf050a15fc8a3845f07161cac3638b1726f11cae53089d712a628121c5d25d071616b2142c2850d8e1aac5398a6b148e28442ae818a850b16b467f815107ba1aac5308a470e1a0a120e2c8fd19960714115c34f044a08aa0e2c2cf0bea17ac47e81c501960b3c2fa85eb11fa06b4047841b074e1c3c5af90188e1f016c30986150c221c5c53589c903b631ac094812f01fe123c31dc0c319890e9e1d38a6084570d3c115863a8e1b183c3098a468e0f286c6378a3c8e03184c9ad42b5856a2812374cce314151aae58b802f14750cde16f83370dde08ec39b88410625071602d863d14d627245128a1114e632fc372832b038a255427b824915e21bbc241463d8d8e2c5c1d3c95b16e10b3e2fa86ab0036441c47e8197074e332c3ee863d0b8a09ec5ef82cf0d0e2d5c61546d798de11f21d3c6ab220e165c23e87bf074d1aae8a180190bea1a962e0865f992217aa324c2a3220e1f7466592cf0b8e005431d45b589ea1c9a1c5c38b02e90f3e1e785b48c8b1a1c3ad8b0083ab07543d846359052182630a8484849f0f9c12745fb95da257a2c8cb170bd5137e27984de8b13090c36e909d22b2098c130848f061a160e17986688a4f133c3944515894235ac00e44db80ae006a250c4d70e4510b626791c687e733ec1e38691094d0f1e67d86c10d7e092c2b343af8e46423c2678076871f169c69d438d986e0b2c11343858dae1b4c2e24317a4da29e211fc495047d07a67d485e4832723bc2a584a0829b01d40388608806f178c2f380768037006c23e83848037064c00d8549006e14b40a68543048a14520a6c193006e14b486d801a80f30b3418b8848806f00dc00c85490b7201e40a6891904ed05363b5882080f302fc00c40378a9214ec03f801b101a1efc27180790ea600dc288814d0b8a23bc293843e829b11bc0f486dd0c9901e629d801b101a1efc271807900fe15243208323087e23bc2e28323087e0e3c34791d1029a1b2428890a507e5064e0c9843f06a60e34412852c871b006c2f28079094a155c1a98193087e369c1a98193087e0e941ef83af071a15220c9c01b078e160c9288192878f0d4c2fd835307be006c2a4853b0a8614b410c8fe1003101e62c4807909b6006c21683af078e08c485a43c791de171c1e283c716a510b62c4801b09b601e4216859106a617ee47785d5928a17122c8c8ef0b8a090c2c8847d0f7e138c2ae863501e242d42f98bb28b230e541ae4589803617d42a6c52d173e10fa293c47d06461efc0f484e280f301e400d451580320e547f044db89b6006a216c01b085a136e2fa8582885b006c63b80798a7617d4296401b8a921a3c00d801908fa01e42168ec109c5114e8a38453228e13e42e491ed031e08a428f447786960d3c11783748137201c04d44758a921a3c00d801908fa01e480184a4885b006c3df801888071bdc20181690d4e13e40f244038dee177c2f885ef085a136c8dd88bf00ed006e00d87e1017d0f8e3ef85ef21dd0e9e21285c118d2138a17bc45b24ba1a9411882f6871f0c8c121843f11de171203cc079070902fe1ca87e680f31efc2e08233071e006423e87b70a92173c2e68ded0b4613041d780bf0b720ddc03c438f89c62dac2e0423f8e6608fa042c39f1c1a02121c5c095010a25b21c2c0190a920e5448043798c921644008430f8fbe0f4464885ee838307040bb42f383b2074c09d4265872a170458b80188137026c3ef41cd9386053c6088aac834b1f7456541938a92150c396819682e71aac4e340a3948a3b1451a406b887e064c4f886cd0146015c4fa806b0eb609945a7406b80d605cc0e689ef0146015c4fa819313e210fc0d287d90d9a44f447f847d0e821d0c17981d903460a0444a81d303b21edc242858b1ce61e541e1865f21190bce051805713ea064c4f887430e8205cc0d287d911fe105c20c83dd06f2279437c8d2f030e327c66589e880d705cc0e689ef0146015c4fa819313e210fc36688ff061e0c2c3a0878f0f260bcc8ae8b4f070a120c43c832f018610740354385839a27bc23e86150ccd08163078204851f1e3433040d18d9a3ea42b6843b0b4611dc12e88a101a21602132c475167905ce0c9913d02e5097623b88a3114e146c12383d883c71ee42b285570f9e1b341ae8249092a22640f186a30e82160422281d91f31) (ReplayFast.packedGroup 6 0x15a48c681770f721e2c403855d0ac61f7c99d8a3b0746095c18140b1874a02742fd84a91bee14a419e8bbd01620a420bbd2291e2215743dc81771e161a2c3078fc914122fe40848e39074a119a056c11d0f7e02b212ec6150c220972135c3e902022ef20a1c26b0c6502b62fa811d21ce050c14784e30036065c0508233002a01ac2fa85c1064611f4646801500d6439c872868708fa119462784250b6237bc61c85c5199617fc2fe87dd040e013415280ad0b5612d425782790af63dea147c11d002a01ac2fa82cd051e0c7c51e90e71482243c23e838b8e860c8c23583378cc61984162853305e50c7e2fa8015023a01ac147847d1f92439c0508b41063e2bbc2ae863908d63a2c08480990f421ee218fc11d002a11f42ae82ff9b220b7e191806a859f463456942cd8bea00540a1811d21ce01ac23e814f059a183c30a8611147a243c244847d0842097636f83230f9e1ee42b2825d0c750b36035828f88fa295c49a8a3a8287047423e85f5028614440f9c4e30466323a0eace8b02af042414781f2828704740ab814314360b3c51e4143802a17d408e90e70286055c0ea806b16820b32167cc8f08f90b361668a15148237945b387430646191423582f2859b24d423e42a383b22de20eac47d1476323c50c4157802a17d408e90e702860ddc035847d029e055c30786150c22243c50a8a3d0e861084173858b22621d7443e848305320c8c3e787b90aca1bbc061820f03f9055e2fa811d21ce050c23e8a57147628642ae846f18ea1a1c95b411d82ae047453580150cee27ec50885f503a9047600a85f502ae04742f5417d8b9630a20abc157002a17d43ec82a313f60454530878b059e17f408b90ef0bd6332c60882cd02fa29ca166c1db0b3a29ac49786150c2246dc39c82cd06461ddc1278df715e20c0c1dc81a2859f00542fa82a314d604543c58a6113f6055c2f58a47191a24bc24483231f2a2de403d81d909fe13ac17641e383c61fa2151c5eb192217d42fe90ef074e43942cb8ccb02fb0a94847896d09e9055e00a85f502fa055c4fd8677142229ac0eac11514c22eb418f85ea82af17ac0be80150bea04765af8613122e333452b8a0513de04741d283891cb610540ab85cb0d9e16546d3417d82fa00542fa87d90bd607544fd81170546298451281db023204543c58a6b06463e5423591b70cc618545e38484854707542fa817d0fb2045c2f58015054627ea166c92f082e2bb409f881f08c60b7c14342a394c2076c3318a6b0d12298419187b9144a1ce40ed8119022a1e2c49785cb18d614bc151824f034603544bb42a38d120c8c3dc8739082e2bb419b8ff283ab17ac0ea85f504f732442e041d583aa17d42f5817d002a09ec15190e50fd20f743ee82fe8547167c30987170c4e18a448b8a5713de1a0419186871ae630e43dc8483041e1bba13dcb5f002a17d402d85eb0c26189c31489bd008727bc2ed80ff0646010c65141d583aa2d7a11dd057027d07562fa85eb0c260e9a0bec0150bea07540be85eb047627ec33b8a1114d629841d2831f197108ee2f5817d0bea1b1c355417d8bea17ac0be823b0bd6332c1e585f50d56078e1ee82fe82fb332c15b85eb0bea00540f189fb125e29cc5358a61148e1a24386855d1d820c9c1948b650b9a198c0be803c83c7078c2f5423b94c208ae5128c6f148d05be28a816f09e9078e2fa81cc83bf0fac2a741d58bea04542f581cd83d61aac3f18b5e838b4d6c3118a01265a2a7a0e0c9490fd900568828014836b0cac8c687b882ef295c502818b14b1047653083e51409046629586110ccd03e653c83e5141502de2098415039e0752028c3df1415010e3e780c2802b014400a804301e216c41a780b701f217d466582250afa112c3df847d03922f6c99d80c99f9203f4064815116c903e60218051016e005407888fd069e483c2d89107050617d42f58ccb0bfe17f42cb82250afa071422580f923b603240e081770b3206d408e40f98d564de2056c55118aa1df4393404391fa332c11580150bea23f466585eb059e0cd40658043228607243df805b251e02b4374907d0d0e0cac1ef81e28087005488382a3011e106c2bc857b019623f42f585f500a20b3c2cb80f90c9211ec36381cd0d9a0464021879f0965073652b8b1714d504663638b4102322c5c5b089c8802b014400a847d228623f42fa81cd01e216c41b78bdf040e332c15b8225231a15f4219844b015e1efc556827b0d46246c5318a3d14ca2764995855d16ca183c13087d50b9a08ec01e41cd839a077a12acc8d188a28fa0e6c0150f7e00542fa80cb11fa450c23e918d0142016c94782cd04aa1cb40e642cd947626f452d8ec101ee357c19781f284ab27044828a3e802b01443ec8015023e03c42d885f5016e2f7c47e920f040e17ac2be8433050609541d38b17022e4de212ac6ab04a90a0e1ee901b0d8d005600a81de84ab29cc535866b22f907ae7f187e50c2628ea0d6c6cd14d5005602885f511fa09a42f58255231a005436381eb14c224bc53989c91422304419586150c221ee46fb856501860d7200ac57b0bd617f40d680150b8e023c381847b095a150426e843084ab045493e8c3d074d07ae380936314b105e62c8811480f71c34330405182f2450c2fa8ccb00a21efc07883cf0bd601ec6f18cd1267630045ed407b9996))) (q (q (ReplayFast.packedGroup 6 0x19342df89790bc9033636880cc82ef2dc43ac8a4103ae1792060c43b0181058e00c8543017f1d6405f41298f720d4456f4021802a008451b812902c610cc35382211fda332208bc1171001058e00a802100c628dc094c56d023b155c2f2411788de225a010c3eb00421f9a06ac7b10e86033629b8794816f197441540558aae364a010c7590041010e31683908043008400a80b71416010c9018a9f0ea61c8c92686af040e2eb44fa8051845e0882021c0b701f2282c00a80210e2219743ec8a1f14622cd454f87e91b9a010c02a81af0afe014205bd0c700421f9c3a980b1a11e3322056cb2b0bc901565328a1f1a521edc5604051810e234c81b874f132a20aa021ca1f1462299422093d08043197400a8021008629cc50e8a6d141228bc9728549166a41143f386eb0fd2247c6e6832b07fa121402a8051016610f41b880b680ab3e842c38f0907a901468228ed71055010e01080150086014402a8a25003228dc37587310e662844497832b197e13dc67d8af10b5e1c1409f83a901390156010926d0085014601090eb008729e407c849c8043006c32e801500aa008448f8a73143a28bc0288a630bca155c4ca8b2b208a010c4f981950ebe0eb424187b1212221cc1db841903ba026e7b18b9d086a09ca028c015004228bc50e8e010bc9008602a8015004201444fd8a37144a17944ca8557064612a46fb87330d3a07a2028d0eb00a9008602a8015004243ac028402180aa1cb40104055802a179402a8a79146227d450f8b2b14da265453c8923218e1f9c19187090582387409f4055802a28c42f2855714da010c3714051808628da023c0350905010e66481e90462130a010ca6314d643ac53240158bea02b400a80210136010c22c86af040e150c1bd85c50622116404f8f80808700542fa80210f7e14440f9847c804317d400a86a50031005600a804300d602b4010804708b20144357837b013e081c5d6915280a32fbc66582d71e65011e0108015008601ac05680b100aa014406687bf0da648a402b847d161a0e945d68177023a0cf410386a90d5e08842198257008e2854307855d191a39b406a87b8808f14d424d849308da31b402340cd80d611f419287bf13fa31bc6df405180aa02c4021805700420054035847d0ad2248c5058325074a0cf419d8051052d0156058804300ae008400a806b08fa17d448b8ccd140a286452d83a50dd60cf419d81770f9e175c12682c10f120af43ad8055078d02c60108015008601ac23e85f50ad2033405886d32452045c0948a1d0d1e0f7c0f84129874a0c9419e817724520b9c3aa858b18da35e442a8f16822f1b4c4fe8a090eaa0b9a06ac6930b7d02c602187bf002a010c03585f50042033423e80ad0ad23fbc0588bef0de61bdc2e18de2819b01ac23e8917199a281450c816314b20e9434787b90f9e15945d6817709ee0034242851b03de0932058c923141629b450f8051074a02c42fd817d1bc9008602180d5022e02b402190e7019a0dec2448377002a01ac23e86990fb2332c15b87bf004228fc08cc31d2262125a010c60f0aba0a8c5778661023214cc010891f0df5008630786610a661b4c646847315de3e5c151868f00420aac47d86ca8233248c53687a905d9008618886ed0c1e3f241518b7916ca19846088d9f0a6621940104117815a010c87380cd06f617d452d8d5f14b202ac4eb40cd8086035402180cd21ce11f408b8907143e287472e8afd0d1e1ccc08c87bf1429046630782a315de37ec7cb8661055614cc36541178db2010c0668ccb056e439c36b847d0f7e243c5208a3f0e6220bc17340cd8086033406ad0e519961fbc84740cd8bea010c8738a5b1abe1efc35a404380860ad40568179002a17d42f580cd002a17d40568c91199a28141d283810dee2fc2066ca11245e2eb437b8dd6808702b40bc8c770bd60ad40bc878b002a17d405687d90086078c115892f144a045c36c81db02320354191846b019a09ac24180870ca20fca066c0cd01fe04a206ac0150bea02b40bc85eb0086078c11587d9022e304411580150bea02b40bc82b50bd6010c0f18a250fb2045c36c892f0c2a1a3c0ed8119064611ac3e78af108c615940618c6b0d8614bc247812f01aa15ac09f422b8cbe010a0f1c70d060608ac3f481eb03c643541ee8753079643bc1e68b531a6a1bdc3dd43038e1a0c0c039822a860728fc6478a1c84e70c9c13940438bd60ad40bc878b002a17d448b8a611e622cac6b98087111a010c19183eb157e0804166c2c106250ad62fa801513de108c2f541f59422324450241798bea02b408a8597172e43940fa83e502f20ad20faca051412282c3ab8c3d0bd505de0aa8cac823b0f8478a40ad815a005408e806b08fa17d42b4817714ae281c19283a5059a0cf207ac1f501ea002428d831111aa162c3688750859b281c5d6832512364f5c14bc1f105820af402a41f1874a0c943e787b9175a0cf461483870aca172c0a981f11822148442c8f4a85230c94377870b10fe0a5c11341d585ce1d740ea4177823a1efc0bb41d58a6a1d04322858282ef02b400a8fef0bea0474035847d163205dc388805701420a3c14881d5074a2eb46c8820f0dde21fc07583df1e3d075623e8a010c1e07547e442919482014408d428f8bae046c51d4177802a047403580ad1fde17d47ca8b1908fa) (ReplayFast.packedGroup 6 0x37b405889fb0d9a020439c8689153a0622058c015033628dc0108a61026e37b45358a73125e058c39b80bb028628440c586c70c9e40dc12480b0828715fc51b8a6b0d9a1cdc19a8ded0d1224bc3c587d906ee056c27b86e10e7207a437c8143001a0bca0adc3770afe29ac36687371bda1a24497878b02b6074c0ed89c9038a278c39c9159027e118c43d88a10eca001c35f82950a0a2b620adc37714d61b3439b83351bda1a2449787d90cce1ce40a1833105d902ee00a8a3714d600845308ded0d1224bc38c8a470f72303405d815b1422131c39c818c82b7008400a8a371d8a11cc60680bb14c2039c5358737066a37b449787d906ee06944e481c513c61ce40ad865a834b00546048a36826f066c53586cd002a28dc5398689125e04dc4fd8a9d032a1ce404081898b5e1ee419486850ae20ce48be4137833629cc0eb857f002a28dc53587370042298449781370ab606945088189207207b40d7810d06e2217a0c4c19b14e6075c00a802114c204dc0d28a110f6e15fc51b8a6b0d9a1cdc344892f03b61ce40f189e322b207a41d48e6101ae19a420c84150312096c12f863f070607f42dd41e98ab6156409f8697114216bc56f800683c70054010819b14e629ac3668a6103b6075c0b18137034a1cdc3c58257142224bc363895503da0c041b88886834b1edc53586890042298400a8a37125e058c3c581a51392071425589e30a162afc121824f050616ec145820b03f907161e48367242e0d2407685ef160506961bb83350afe28dc3ec8a6b0d9a076c39c8737125e25540d281430346095c55f8631095506960ed80d70cd203dc16441438df20a0489a4137828628dc5398a6b0d121ee436687370c1a24bc61f84a912aa0cac50886e1144a078c4e481c50b4e12ac232850b0e721664179856d034a19a4219813719d9078e39c814883af005451b8a6b0d9a00845308689125e1c64523861b038f1ee43268c3f095222aa0e2c3670349070625f853901ba216c45d41a78ade24fc791415b8df2056a0d0c73905d9066e5af819b002a06840d491f316e22db497c86cd038106860cd81630f1600543ec81a916e20cd41598f210fc6187c30e861903421dbc0e2811f034d071681b861d0c3e021c46989c1236e1d3a0d0c7e30c3e18743b58709034106a675b8b70834322cc39b8739027e160c1798539082a1104551419b80420e9a0b1c0210b2e058c0d480a90ea60bec364801500161f7c0cd83a3022a06841aa8c3d153e0f8c62d8a0b120627941e98195056e0b4416b827f0b661e1c54682db0aee103a054c7df03361c9439182d1015106a6010811516e2008408a87590352008408a8e63002a3a040d080a1168229945af81c18ede1db430f87e3153a2bb481b858e835300842cb8115061e008408a81a19bf22dc20bec7250e46253492686ae82ef11fc008416380424d6408a41438fbe17bc1e84139864a0e9478f8bac816316bc09f40a586521a1405240ad8aae09d204cc6cd133100860108015013249442f280ad016228dc4fd8a6b025b155c7fa40ada4a2204c86d87df015a331c0968cc8817f1ca426c82d709a102c601085e524a2005486d86c71fde2dc459a8b2b1ae6430c1ae848304921af435c86b312ca4ada056c813038e1f7a04cc0150162179404c8069946e29cc508855700d10266010813901321794058857f002a02b405f86f716e21aa41fd8de725f102fe36380bf0f6a2cac5b88b3521860d747c983fb056602cc0fd848326f603fc34a84a6827317940588015231a02fe363929716e2155c5e583fa8133008440980bf24a2026486d87df198e33242f282d1025b0b5c13f872909a2136204cc02124a2005405886c71fde026451b8a6b0e32291c4fd82c1130e364c09c40998042494400a8fef15f61b1c59a85e5038200bc5138557013102fe01090db002a02fc51b8a4714e61a3c09640bf8042436c3638015252e1fa45b883fb24a2071405f92f8825b41dc50840bf874a0d12058d0db004102b692880218042058a055c0bf0031008605886c701563fbc01091a3160e47aa010c021025a02b2055c021015a02c405586c700ba1bf49bc8b0719a102c605580b10cda0ffc6978cc8815702ac00a9359146e29cc4fd832308721792055c021015a2c8c9ac8a7914e6278c18b80aa825b1bf44ab411d86a62c8c2ea40f986463a643e78693094e04241ac40ad802a02b407c8a6b146e1a1c508832b023a1ee2056c0f914d61a1c2f28015146e02840568143185633ec4f187430d0e155c49787b9187e0c8c0a489fb13920f2409681a8828703e45358177002a02b451b85e50afe03ac3438557125e19743dc8c3f06460cb44fd814307d205f44f1831112c2068420b417d879204b4498834901960d9c07b89c882871d6c2ab858b02861f5c28d843b0b9e05fc2b940f990a202b65328a79015a03e459a801514621a1c5058923126e0cac1fe817c815b17940568627218e1fa2056d39f0142431c5328015146200840bb85a10fb202b40f181d713b9078e4b0824301fa2d345af84650c1a16620ebd0c706ee248c12b876f0d0e40dc24280871122223418984131f4a0f0c7f9832302fb1c143dc417989fe14047624139942224bc3638fa1065604e461740d58e8203520bbc01502ee29e453580190dbe291c51b868701d624bc6178c3f065a)) (q (ReplayFast.packedGroup 6 0x28ac485847d144e183c15481571f910206001847d002a02ec4038b130102281c0878a2c8103000c05d8807162611f400a8081145e2824087c5570369020602e8335021e000c23e85570d121e2c5e5855715821a244818a05010215ba087c00308fa1a244038015121628ac06d89ff07be0cac0c587b90e721cdc3ef82270746043c37740db92ea000a05dc05d000611f400a80bb1236295c5328a2d14c6155c2b784a901b64f5c503818b057a0cac6fb823e81b711f42ab856f01960f24498808502a22d943df8a3c8177000c23e80db0aae1ac400a800308fa017419a80bb01b62bac02a8557028629645048fa90792032c2b682c5126210ec04281510ba61314456812b1f1d050e00a800308fa017419a872d0175036e00a805d000611f419a8cef0177296c4918a3114da155c3448fa9158202062548c3f0f7201542b6812b087622dc290803110b2161202ec2190005008630985571a4e004c2b685cd1b923cc420f84568017218c08640038102000c02e800b02c600540108a3713f6155c2b684330d5e1a9c10386f50dee310c0be83a31d3d0086040800b004200540988557192227bc1f5832319461f9c35c87b88103002c010826502c6000c02e88ef00161c443c58021002a020451b8a6113c6155c2b685a308661abc35382070d921bd41218a2504c60984246849106121b140c6866081030054005816300ba23bc010813115d6155c59583eb19222cd44eb824319120d741b186db1ae615b43da832f256e121420e851a80bb002c0b18003004200543ec808100ba02ec51b8a6b0aae385a05dcb5f0262184c2ab84a281031c443c58081125e28dc53589fb0aae3ea419180db00de15b41db84430f8d02065af86131456295c09689ee80bb002c01081f50016000c0108015079201740408a3714c2155c608856f1392032c4989217241e0e7c389818f0816180a040cb5f00bb058c00183c900161c443c58021002a1f6402e892f146e298453585570c2218542b6856f1582110c0658931069602ec3e3903720ae0a0c0ed920f06ce272202ec00b0042005430986270c52245c5158a570aae1a1c6b9800f890604ac3dc400b802a058c001800f0102002c010805d17c61bdc354822d028501760108fef0d8e058c3c580151422240c4ff8a0518360d7c5988abf08d62d7c020c61d0c3e1c140d3400b8016017437a8c33099e49348878040801f003c00c839503121fa2040c5ef000602040b14189801e062421f8323072a006401085c10006058c3c5861f0bde02041a98945074a0e1c2098a9f05d20ae440f899e810305bc87780808313003c00c83950fd2003c00c8163000606241a98197072a005425280210b8216e430e861f0bde17c403b82b703160fdc231813f088615b43828dde831b143c272415d8d0e1b341068a9d0352120c2c78273042e25ea0a1c5ef008317c403b400f80061c440b1878b004200543ec8143125e28dc5308a6b0cf61a1c02086c7142240dc32789450492062c007815d1b261f1a0c5c1d9075210520aec6870b5e1e0446686a308861d3a020c6870cf624bc388878b0fb206244fd8323032a3e5454e87b9008216ec3e384eb049e19842858af480830c8c1ae8249157e0d7c235815d1f2a06543438c3f0f7216ec41887c720aa217c3ce80408287058c3c58021002a06840d286c70286062c7f78b6d16e2349c59a818d03361ee4382835c83531a1c366882d153a1ee42dd8484834f187430f83ad010e218c446830103b6374c2b741a580060fac3f387530be20eba0d0cb5f004200540b1878b000606240a186c7031606345b8832b0bde17c403b82b70341001e003820b17ed068630f861d1ae6118c4428619157e0c4c20b81db0165066e35c8cbe831b281c48186871ae61fa430e861f090604ac3dc8705183504ae3db812b0069062e52b8a0506561a1c6b98c2f07fa20aa0a1ca2b07d627fc62d8b5f128a2dd41fb8d250a1e02cc2318142831305bc1e48081873e17c42f7919e8007008400a800308e901a62ab81a68007000c0108015010218f40344081800600840408a7319222962040c0810006058c34c8021002a2ee44978a3714c2155c254856d0ade1a3c5788433019630fc19189fb07920dac4988085031e278c10381510c06174c27084c1097e16242454131992228aa001c0210006296453981630f160fac598813114122dc459a8d27065634a40598463157e050e0ed8885060104c6001802102c629cc52c83eb166228fc040813113e60c8c0c592ae8263000c00a8131145d000e34781430102058c0108bb9125e298409889fb032a09a4001800f1421000e2bf832308d624bc0c4818b13c61b6c7ed8abf121230ac1f487650906163c4308c11000604320c5c3e308060de42ec87dd1c190626306840313c61b6c7ed8c2b035e143c136415b91de4de2098c0810be217bc03b82311c6204c20a1c015026f06a451b4081804200540408474816322e429c4081802a066c51b802114d629cc34481630102155c70080550f7215b42b7843b01620c8c4fd40b1816a29842d185570f160cd40588ded182217340e08660816302d45358a610f161c3430880cb144a24bc05d865b0162278c0e581db13920d9c1c740bb83b2061c0188419082a22cc1708462816306843344081802a066c51b802114c229ac539892f026e) (ReplayFast.packedGroup 6 0x152c06c80f50d92434c02684ef04e212dc23c8b92815f2a7405740d980061a1c94c8ad30151012e05486cd091203d4001892b138e0364366868706461ee41728a9d187e232c2d782151066012c29f867d0ae903d65a08a9d0d0e02be3a58d2b0e9204fc2d780ae8153000c4f889fb01ea27e447f8d730e9202a407d87db021f0b2c084c919129e04fa07dc57f13f619742f389490fce20ac3a983fd075e3fba07ac00313f223fc4f58015157245e4053819e81a7029c4c140bf8dca284a054c0032795027e3838a56811310f42ba406f89061bbc3ba4069889226f201ecff513e900564f4855513d5003e2ab8d308013157463940038012000c007806b007a0d4c1d28014807b00f400ac00308fa005400484a50aae01a4037403d80de000c007806b001200f41db871108fa005425285570646022470e865d0b721a643ec856d0866027c288843d0df5027e03786a7001e000c23e80150dfa12c4759827f09e623247f2860281130024037800f000611f42e08809200e1f7c66380a9007b002400d4013807a28ba004c0090026000c23e855700de2fbc1d18069801e01ac0848c428027000c0048057001e01ac00a8a2f06461f8457887bf0e310026007800300d6022423e80f50aae15b42198f65032a02fc57d806f0d5e027c103833b00120b141db8fa901a6168c23585770b1e2ffc3348cfb081a1512004c003001e01ac05f808900de11f407a85570ada10cc34c8afb00121abc103833b076e0e8c5d6809f0e223ea406985a3032a1f84505846b201e004c67d87eb09f603ec0084013831a004c33186610a060bca004c5570ada3ea406985a3032a01a416286d300121ee2034c06914d903d600a800f000601ac04480bf08fa11ac07a833d013a0494151860f15de31a473682c281eb0054001847d001e01ac04480bf15f611ac51883b7066e183c09240bf801e0b7c0014089801e000c035847d002a022448b8a2b0c96296c2ab83230f7202b423580f5017e25e433740f5800611f42ab806f001e01ac55080d3040e38c42b840bf800611f4007806b06461f3c2ab8af100de1a643ec80db10e2120c05f8b9d188607745df80f4817f21a4001800f00d611f41d283b702b2089c25d85d28113043c04440a9815233243be82d1017d043e001847d0aae01bc40487df0746401c0078fef00d60cec084c2071c650226037800310121f7c1d1847d200e003c7f7806b002a242c4ff894518860cf41ef89d1040e16cc1c383891eba0af43398a2f0526054c09080888163217c242810d12b901a619185a31eca2bac2ab8df709521ee428d84a7084e217c434810d1eba3cec02e806881130e240aa8387082a104c0ee82dd10da21ec24a8df7027101be0588089002a000c037805708e901be0448197000611f400a800f00d6150c25285570646387407586870b7219040378743156e15b41d285810d0a19f443d80d184920a640fe40098d221a4c28d80090b16227c27687cb088d01563a180ad00aa3d24057c0a50f71022600780b100060054057805700d611f45b680890aae034452b863914ca168c162846b156e120c06dc7cf131e1ee2068c12d011302845158a2d1a2e28c4191808903aa1ee41c5855d04b901563da80551f2a3d2434580bb8d3a07dc19f40b1801e000c23e87e1002a02bc02b82451fde1efc0508b410e321ee4210868727ae046a057c0030f7e003c001806b0fc2005438c82ce801f000c3df800e80bb1844304400f801e138c001847d00ba170405880bb015e015c2a18c01023a144205dc00f000611f400a84a50aae138c1198bf9084a0f2406d82a70a86171418888f3040e090c1c282608163003c02e85c1000611f41198197015e015c2a185b901d61d0c19b40af8036003e00187bf000611f405d8557001e02c410c80af15d603442b6843305fa1abc25c822f2676183c2e640d1940a0cac14740af800611f405d8557001e02c410c833506ee0f2480781c901f623cc4078011045215bc39184d3099602bc06584b900ee11dc0bd811f01ba214c4328fba8177000c3df80150006003c058821900ae28c43238a2b121611f43f08719144e32347e4860f15de11cc1028d0126721ebc0dd89ff13a20f24188884711e502c608780d10176000c23e80b10aae003c34c856d086604243c5836b2676183c6468bff19762b840bc84e88213168c575810914da28fc50486d304aa081465f410995d6155c578832b0a46282c369808081a302ec058800f000611f41e48bef1f52032c4988207045e02140a880d114da276c3698f8281a32d9408c40bb800611f405885570432245c52c8a3b0d1e30bc1958a0512f20f240408bef0c9502c6001821908fa1f8400a8a2f1456043c01ec90b0e32289c254860f191a3f2415186610b9a042427f84c1007a146c127903681031a3c0e3400f80ba000c0408057066a11f400a800f14ae299451687bf0aae15b47d48429147a12243078c6905462b8400986fe801f000c3df80bb0006020402b847d066a003c05085570ada15bc575805515821a6c0588a41058a1d0c068882f0d7d02c62ab860f18d232345ff82a315ee39b410280dd22ba21643c680b0801f02ec02e80030102015c23e8557122e296c51d86df12f21a1c0758af7001d02ee001808100ba1f8400a810f0e3202ea087c7bf000502ee02b86551462)))) (q (q (q (ReplayFast.packedGroup 6 0x7260e489e880b301640f8ce9301b1016602c81ef93de2e7c07d405980b22f8c0e881ab02f207bc0f881f3977205ea0f8cbb9236107be0b3875318621f9c30983dd0bd205bc80640db8bda01da02cc1ab02f2016406d89fb13de27ac5f4875302ce42220f6cb9f01b1036e02c8b9f01b5078e3a9816680b305e40d586f703c627ec02c89ee83c706ac0bc86f7173e036407d80598d4e016422d86f7271a0c6c03b8c910bd9016637b84590b3a01641b68b0900ee2114137937e8357000408c414d83561732001c00302990766001845282e7000c0b941d780061722051c00301450236001808c8283000c0a0416b800605aa0e8c0032491072e00183da8393000c30241c78006265a0e2c00304450706001899c837b000c22741bb800616f20dac0030c0106c600192988353000c0de41a7800649aa0d2c003225506860018cda8337000c5c2419580062c6a0c6c00308c1062e00191948313000c9294185800649da0c1c00325cd05fe001867082fb000c495417b800629c20bcc0030a7905c6001852c82c7000c4fc415d8006271a093c0031469046e0018a7681f7000c52f40d9800629fa068c0031445031e0018a448163000c3054061800629a202fc00313c1012e0018a0e807b1d2c33f400180060004941400d81860fcc3f1835c8003000c006803d0162297c02f806b0096000c06f86cd14ee2d04000847d00c21a1c388832301d60a6c3dc87cf041e1594377851b115a0174063833d030206142e88e050cc9031e030818302fe199475a85d08003000c3668a77168211f42b480df0e22031c3a086cd064a1f3c34387b90e86089c0d18291113a083c12380010d4611143228f9903a21212063c7430d0e11f4388832301d61ee43a083230d0e089c14086ef1106083c068403d8d9a00345a0805f00fe1c44035847d0d9a34ac343874b104a1d241138281110600f43db86ef041e092467d835d03fa0bbc14c400d8006017c02b878b0d0e1b34035847d01622d0403f8a5f14e22b4c39c87b7018e0ee40ec800d0676106410a820f024e0c4a063c00308fa1b34343805715a61edc53887390e6e089c377820f049233ec38a81fc80bf000c02f80a101622d048458b85022a1a1c1068d2715121d2c06c405f800602c402586cd16824ecc00186cd00be27e44f780bd8e96349c0aa405f80061b3482e8687041a1e2c07d8a5f1a4e121402f80bd148a031c9c5855f0ac2046c28d405f8d9a4174343820d1a4e118c4428485117a120c02f80610772076483082151cf20cec3a78273083a266205ec6cd20ba1a1c1068d27090a21542b480bd1f2a2ebc1948edf20ad02f6366905d0d0e08346938485034646dc2bf86cd0d0e083456987b707d61f9c05e8bbc8243000c9738901024103ee69586cd0e9603ea092cd2904960a1a063c6870f723d24194800314fe24ac522827d014e16fa058c0b100d62e7c063403d8e7e00f2063c0b1000611f417f855d024902c60588257018e05740508b410e7e00a453c415d818e02c43668b411d261e2c0acc25700531b3482e87490e96055c01483ef1232210418041578d9a055648c861682a741743a4874b0211050e77c874b0d9a1a1c106881702730fd448840c780061a1c3668a7f13f21974025905d018e2384001871113f21e2c08d85e100061a1c366820d20ba27e44958b2b09061bbc569411b80061a1c366892b064e083c6388f9506761a8c0c38170818f000c53f820d1256487406387e50fce06c424181390eea0c8c67d811a827333ec10d40b181622e7c058804b11fe27ec3a4874b241204242f0412d8f6e0ccc05385bf07b2121469088b11eda146a093c6ef111102c6001868714fe2784869804b025a02c481689a48163000c38889e125c239e42768687041a41744fc865d0ad21e2c0588b2b0bc102c61ec88d50e9e0edc1869057175e02c40938266825b000c3438a7f243a30aa094c003024b1efc52241218006283c9738138823b000c2de802e82371bbc3dc40df80062cb206dc00326a502ee0018a0f25ce0c941d28a9f16be396c5c882e3103e221416640b180be084418689090682106419481dd217a037a057cb2b0e1234f441040a58c26335202ac55701b5012e001804b19b6015405889f080ab012c052806b173e000c23e85570cf2015453b40a5814a2e7c00180a5009624ac53b8a7f0e8641142de832316962cd470e88f4814b000c658804b80060294025808d0035029600183430006012c08d8fd90006012c08d80a508fa015c2ab807f037a2b4a052c04b023604743a580a515f602ec36680ae823b000c4958a7f14be35cc693819502b902963da87b70d9a029205dc7b30d1a1a2c6c980ba8237000c03589f911fe27bc4f889fb1a4e1d2c3ed882d077e205a025c04b0233000c2a640f593322f9448082eb0b7d029654e87b90e9634ac05240d99a56205a025c003009628b468b8a3513d203643298a3681b3000c51a86cd12161d2c1068d2b01e902a621780048097012c02b918d08fa155c569806a809702a402580b180063f62025c0a9009602c43438f29168202ba058c0031e5224ac51186750d0e2fdc1078217025220c40308768809702a402580d9173e02c207dc687041a03d65a588168163000c53f80030d0e1b34495857f023e2a7410683230f72156c2dd8b4b01610366054804b0b6e) (ReplayFast.packedGroup 6 0x56c134801f0cba15fc008807316e21acc65f83fa8023007c363857f0cba2dc45af8b350ea61dbc39287230eea13540ce8011053e00da039d35b24ae1a3c5f28901041a01f200fd3f300d605e43638b7112021d4c03987db1982007c39240bd91de0002039c06b02f22dc43a986c712021bd403987db03f23302039c00111de01aa010c12701b203ec039802080f300042fb874d016e01e411040b780ea42d2059c0e50295029e36d89dc81471f9c58b8df8810f493418c845c80f3000422c836905e101be000845905e217a41b4406b80de01ac0be804b01b20184063868716be01e40c585e1024e06c40438c2e80d74fcc93c86cd24121d2c5a0806f00d6050c05180a701fe0552053ca3b07560f945c880b6814b12640684087898e1b3434392a30666029c6c983f701ea0304096406f80de49e403793f300de01ac2bf86cd16821d2c05980a3014901ae36389030d9a01ac3a5896112323ef430b406f80de15fc02580d900c2021c09386870cba0cac3dc8557014b0fd41958b5f1f262cd41fe877480df01bc052804b01b2017c0c18dd4814b01bc9bc806f21a62d04052857f0bc202cc8698b4102a6281a037c0a50242036403086870d9a012c0be865d0afe0fdc106832b16be377c1fe87b9049201ba059c13902863cc48b9832b07ea377c05987cf111502962bf80870242434c5a080bd01f228445028a071e621d2c69380a5102d02f68698b41017a04944c489e309561a1c19587491df21d2c6158abf0346143438e4125a1a62d040928e9113b104963a580a31d4902f68698b411422281405e8a06810f05f402580d900c203ec0c186cd0d0e0cac6b98b170fce2cd44808d251bbe373404383ad0166222c441886b072e0be415d86a28243095c58e806a81f303e453581199922295a07ccb410fb60ecc1da8143022a1a1c195878b0e921cd409287b9044e0a0437788dd082101b6315866280d7069c4818a11140e1e2c0144003866a000608c812100d611f4000806d02fa049c2ab832308d6051c0638aef130e03e4241400180020484035847d000601b40be811b0646051c063855d0212042c0b1c0d106f6017a0a3c7bf024101b6036812183e204845cf8003026b06ec05641218006252458389f4823b05c439f819681071fc4041410f8ebe2202085c24305121ee43ad810b06c104263738ec081ff18b41fc87e881772d947e48d9f16f102b6583811a81473be4692861680db2e7c0354003800601ac02b80a3173e11f4063806d02f5028e3df800281371bd42ce82f108b2066425b854703ad01b62ae90f08083247c51f8a1d080e276a00ac95509ee01144bf400d823a031a001c119002a000c0068041173e02ea020c09d01b10036001801503561a642448c77001a27ec4f489eb0c4606440178c031d8a0fb41f7806c801b07b463b8b9f02fa031c0938623005e2ae40518c3107da0fbc23986b7090609cc617400383e2005400180ff001a23fc0b189e713d226543ed83bd0211003607f8003001a067400a804103562e7c0be80d1024e155c4ca80ad1e6235cc4a7848310da221409f83b7013605740ee818c81ff048402080ff129224043f3898b13e503fe09a804103ca06aa001c041035631dc37a800d002a000c0b1818d024e155c07f8ba102b9000e02081ab18ee1bd40068121002a1e2c5cf810f00061c6a087c9e90aae23fc34c80ff136223642b687db1772022e27683bd1075000e2d08c770dea190c0f081130b32000c0e5808b12da127c4a686ac81ff16840f08113009a000c045c51d11c6051a006c1f1024200540e4800d11fe058c4f38d73011627a43ed8995021d022e02080ff01150036006813481ff03fc85a41099ae6042207fc4f5211d00360e48015008206ac5cf80d10db23cc46b98b2b129e120c436888503ba05745958f3102fa06ec5de87e9064603fc3e7800c83bb095c32e878b023e07940dd812706020c8c70e81dc83cb17cc2fb81e4839304841bb8015035631dc0e488ff02c627a40e8c5570fb60ef41df8d731e622cac084848509da139c433821e839301040d58015026a072463b8b9f024e2b540bd41c98b421bd42a58e9709ea443439187ab0022146413784b4826b2e7c0c64123837624040bd4121802a4dcc06c816300960fdc79881211656236a069c6d913f901b655c847300d902ee4fd89e7024627aa04ec0c70246034203cc0c7030600ba012c2d500f100560f88025002a010404e808ba1121772012c08b017600945cf8127018e0c840bd4025817607cc0208015017615fc1bb865d1a562d7c1dd8d7317220094415877523621f8c283850b0d1e1cf413b81350e3d02ee0208015013b05bc2f38037075e0a943a983a0802b005415f80d8802b0274045801502c6049c0258183074a2d7c1a28a9e802b02ec47f89e913ca27ac00a83e512320fdc81b80d2817720940e8409d8f1602740b180bb04ae063204ed371173e01044f2857f0cba3fbc1f2809d07ee20aa045c5e10081016636d86d9139d01060f8804100b227bc04589d680b3016402081c903ea06360dd818c811b023400d404183e207bc02c81c903ea1e2c0fb8257008107de5b580c6808335cc0b1817d0afe06ec3f4832306ba01045de41f583561a643c588e71a4e1f6c41682cb173e24646b9881108c620ec42984ed20aa15b42ba81db1ef1)) (q (ReplayFast.packedGroup 6 0x47c03d806302461e2c08f90d300d615fc5a0809913b2090c5958d731e620fac60d8363075a0cbc00540998fb60b2c048cb2b0165018e03d80630002004485a85f70be601fc1e282a5073221244b6839f23160d940ba84d880d7434c08f842f000a1f6c0358a2d077a0fbc059407b8002018c008807f00e305bc2f1803720263d0a031c78b023e018c038807b0182051451b407b8002013403180b902f200443ed83a317be483c1cc88490e26235a038c04d00c611343c580710296047c535809113c501c6000801101e200042f685e900fe01dc0b785ac80c701343c5811f0022122404c892f14d619ac4f18a610e9202440318071148e1c343a5807b0aba0a8c2e684fd05d902465308749125e28dc3a587db123200f409f8835116a0244350820b13250266026878b0296026408f90d31682001409840b3877e185a04cc011039a01c600080f1228e115403f901303ae4974038818f0fa608d2031c00101e216c42be85ed0bd2112c03b925d044a00742d6404d8002018c05f8061028e08f40938557009a2b04068404d800200440a3823d017e0364030806306ce013438185b70a9613bc04c84b7085605ec00683d7194e04440594147817e03ec06c8063021306ec58b40bf8002018c3c5811f021208f40a78123000208f43c5811f028e030405f414f8002042411e80630f16047c0a781470245053e00087030a9616dc02684b7086608f476b80e8828f000411e878b023e2d040028a2d16561d2c0ab41098002018c1b3878b023e04243ed80c107463b6451b41098212018c0a3878b023e03040a2414780020d9c60f8ed882130004031878b023e0dbc0848123925e001451b41098f16047c060810880c7004403180d9028e050c091409981b213bc2328098828f000c06c811f01f6349c0dd87e916621f9c59a818b03fe01cc0d9812680c7018c008814300fd02fe05f8a2c82870004967803680c7047c0a18147029629ac51286e50fb60efc031414b80fe00440a08121800205bc0904141802205bc60f8e0d07360f7459b84090fce177c0e187530281051e000836700223b642f49012828b3ca45a08a2d142628ac68b874b0e922ccc693905d102e18ac66a4143800200443c5811f09120dbc0a1892f14d628dc53089190e961f6c03f8749007a089c1d1816f10be22d4095839b00623e3c1ee81d30aaa156c4c841438e0605e403f80f5800200440b78121002205bc07a839f1c1a0e6c59b84090bbe070c390814189ae035c1d74121855a1f4c2939012821300041b782571216041e0148a2c81eb000400890130a8e00440b784cf0f4e3c4c2ef40ef860a0002074c6cd1459035e074800081a71c8c39281f9099e1354083915080e70514000406b8fd202a43118a2680c7000c5a08a6b00c628dc343874b187e15d43a482d280a71bd4678405193c61bc4512404ba14a0002008c05100a603d406380110096057423e855d020a0cac02ac3590f71014e03580510236012c0be801108fa03d4063805302120342029c00100e60044028804b08fa0cac0298127030a155c59187b90d0e0182029c001047a0612028c00100d600443f0805301a6015407a8719024215b421986af00a21a9a02ac06b01a6014c008847d0fc203bc66780f50e3210bc090856f0ada1f6c3a29365032a035c067843305960a7411382fd10d6015425c928706fe0a32090c053266103be000848901a6047c5918b1d01dd03e6217812081df01ac6688903139a1b4c48c8745182e1d1c0d1905080a701ac008814100a603e43df805b163a03ba084c32b021103be4d989fd04122802029c00100d605040698073002211f41e0822100a6378c0a1933b0aba31d407e80ef0e99050e00080d3078201ac03c80728283034c039813988b2000488790b481f3282c3df8ce280e703e4039801102ba03ec23e8c69025103e6008847d266601cc3df80f881ff2c8c00040f9832a16a46084087829e0abc5204073802211f404380fb00e603e40688c6f025103e60008b23030901ce043806b02361b4c07d817d002211f4030807301a21d0c0ea4073809611f4039800106de0612043c001023e01ac008847d01f2034c09c8e5d044205045bb81251bc62f6c32b80ff214a42bc35384f1010d0506000847d03b2378c2e18bda827301ac06980f9002211f40968bdb19a21f6c3a287bf085e4cec2d48b6517160e347338691131d04b600080f1037104964918121800a28c2069c06b2615027e713809f01a62a5207cc00100d6004423e930b045e0f043578433163a03e2069cc6f034901ae035801100ae05ec347804b065611f43df8ec1018d02b621c812680e7049c2ab814080d701ac0568073163a034a039c00116461b6c58e89cc80d7004402b847d01ea01ac58e8a090d1e01ca035c01100ae03d4056847d18ee2c7403540ff802211f458e8a09140a27f44aa873b0e7a1f6c27b87bd0c6903e676b89fe81eb1efc008406b885e003c0358a0081832bac00240ad8ca60042039ca0113fa157424c406b941227fc00fc9790101004600880d9030602b4000801100d623bc0c24011a7e6007c000806b02b62c740398b1d0002240c363801100d623bc63b89cd00b227f403ecabf12c231f43da87b7065a0cbc95b876f1656159a039c011120607444ff4011a7e6004400fc6c7160e333a008c00100d6) (ReplayFast.packedGroup 6 0x340058cd90aae037c388811f024a1cfc3a28747123601043ed402f8022002c001802188fa037c009c037054a02e41c9400d8006002c00880dd02c242d42f98111241e037c0a98145037e0ffc39240038016047c001800d0026003c01080f9085e1f6c3a2872f0e8e008c020802f1455010608f856f030e019411388b110ae1fec05f402f944e20bc144402393a205b44e940218042008a009c0030016004a006c003001600340098023025a0104005812d044203743ed83a3226e057c064800b0fb60b2c520890f058e0df2011c00b0006004c5829301001600441bb81a516ca02ec3ed860f0aba060443582cb0b9a139c14e401388fa0c5408a400d81ba000c0058011031a048c0c580f3013e17a2001c00b00061efc08a40038006002c1f580a280070034005847d022a004c2bf8b5f0046000c4eb8a5b1bf20fac91d40039a4e1874001402380162144518400d801a008660f819480270034005818d025a067411085ed02a9003600680130f7e002c08f81150342066c3098fa90fd233540928d2700460fb43a3810e80270034005857f08fa04540d0819b1a4e20b4001c11f07d61f9c00181b2801b002c00880dd00e63f4427c80df01e604443df920f0725002e008800b00ae0034009817b0042203402687bf0362031c0c9868f01490086005847d00260084063855d01f6183c00680bd00be015c0bd817d0db61a3c1218ba3051203443b28767025a1b0c1548483015a11cc01a4013801a02f40058013101a064c02c800b0fc2004400987bf009a1c6402b800d017a11f43c5811f085e00144e88a27239628bc121915915e212a4361832f0b7e09643128d868027002c02b847d0fc21e2c08f8021005e10bc0028013145500be006812d017a00840178041922e275c51d8407143100be005847d0022015c010800d017a04b4020868f00b21cec3ed873d07460664042815116ca274c48787bd005d000690980008327064c00041a788ee00020cec1d90001025e04b800083332f7c0004003800607fa0cac2a7000106361e0800082bf057c000418b86de00020c2cd4b0001060e0db800082ff181c0004161847a00020adc34d0001055e4908000811f023c00040e581ca0002070c00301c105563a6800082a716b4000414f842600020a3d2cf0001051667f80008263407c0004123a42e0002088d25d000104362e3800080cf019c000410980061be2079d013000103c680a800081db03cc00040dd81e20002069c003043903061a78000817f000c06e40b9878a0002059c23100010276114800080fb08bc000405186ce0002017d15918561d9431a400d8022002c02b847d0fc200bc3df804d0e320034093817d00c205ec06386cd003d0136000880d01e242d467f935511921ff4592402f8016015c23e800d02fa01840bd81a901f60084063855d0f7212a41978c8d0552009636688aa80431efc005400d8ca6002e017802501b2003404e8025005e036400580bd00be047c2bf8b2b1ae63cc41d688630376258455f832f02190036008800b017a009402f86db005e008406c854b001a02640c4402f8042009406c8011001602f402f86db017a01c40c44021804a002c017800101f6008409681d901a231bc063402f8022002c05e802500be00bc06886f102f203640dd81890fce1d4c06940258022002c05e878b023e0094026892f13c6289403e8051000a28dc0448407148d014603e8011001602f4012804d00a228944f1892f0486101c52385a50c6e01c4539915909ee4ee423284690b3203f41b1836107d2011a038c071000101f60008025009a289400580bd13c624bc3c5811f080e291c03e800503b228da03ec04d125e00945128011001602f402889e3080e291c1218a6112321f6c1d182cb00c629cc39d915909ee0d5c9dc81a3105212142348631035e00d41ad406382f205bc69b80d307260de439085de809b009400580bd00b2018c0128011001602f43c5804d00fa0224134407d8166242c4e88a1307d601f2059c11f0181022600080f1228e42d422d8bb2809b0004031800b0f1605e402681d903be078c0f5406384d2004400580bd0afe018c32e83eb0fce1d4c04493990fd21f9c59a876f0eea06bc4b04089a11e00da031c003001602f42bf80250d321e2c08f817900c60fac59a87e70ea6034c75b895b27320acc7f389191a4e410c408883b03fe0222031c001002202f407882f7228d0096005878b023e04b403180250245026600086f516464294128807b125a014c10984f500ee058428f407b800234dc852880a80c7018c03d800a804b0004008800b00c6152c59186f507d61f9c3a987ab060e009420983a305e901ee00086f50bce24b4852807680c7002c008812d0f16047c0178123001604b4008802f0f16013608f80c1026100be0008179164600bc090816f00a6034c072851709e900be00086f5125a4294809807702d203b40af85928017018c017812700c2013402f80d902fe047c0dd8b350fd201ec59586231ae61a1c4b083ad187e002a03dc7e70ea6000402f801103122584090816f094203f4590402f8002018c030804d01b205fc00880f100f617840dd802f0fce031c3a99147216a17cc219925d040e423c0d486a280f7018c02680d902fe004407d81bb162e1f9c3a985ed075e0622035c0d9021203ea031c04d0f16))) (q (q (ReplayFast.packedGroup 6 0x9440a7800d004a307c005400d8b3600340ab402582f232540b3400d81de02cc85a400b8c5e081c07780c0800f00340058007004e046c001815d024e11f4030802f02fa00a4012865d0056031c577811701aa1d743eb402f8aae2362015c47d0006057449281288053000c006815d0016049c003847d01f61efc7d487c3018d009e0068027004a031a013c003001a05740058127000e015c0bd847d0aae05f44928080804b1efc003c00d01b207cc0068023001a002c0938061000e0044038855701b22cac343905d041a120c3dc817d0255001e3c5800d01b2002c093800302ba03ec0de8b431a4e01840be868720ba07dc23183d9090a15fc44288a7004a017c00385bb11b2364c11d402584ae06ec180400b801a0184005802308fa1a1c08d800302ba05f43df80c70aba040c3dc80eb065a0cbc02140238046046a005c00d001605ec014802702520034030800302ba05f42ae810500aa0cb4326832f02060092013c00d004d00a6006800b08fa009e0f980d88017002c006805701b2000c0ae802700be00a401588af018d00ae06c80610b3606ec5af824312c218348dc8cc4805303ec309816a804f015c0058011028e42d40354021815e04fa005c011001600a2006c00d00062d04013802108fa1efc01589bf13b2299451e932b0e8e1d140818aef1e9e40a41138247048221e40698f848057003401087bf004e1f8439f80a4804f194c010c07f0e2200bc010802b004e0682010c02f004100c60ed90571ae64154036402f8e2200ac0178037006100f601e8484806f000c01389b7146e22bc5134031802205bc018800d00062d04015802f029628dc4f18a6b13922984523918717ea246434380e71f2e46dc617843b016a196a017c02b0e222d0401787db0596009c51b8091145900be008816f005e00c601b80b91e8500be0068003168215fc015878b029628dc4f18a6b139229843a586871822076c8db891903d219a4560850105d900a62f4816f01e600a41cf402b801a00443ed83a31a222124014d20f0219003603f802908fa1c4400680278aae00441bb87db0ada0efc1de80271f5213b4032829d116221ac7dd841f01050036006802900ae3362014c07f0e220034001801106ee00a40e281a1168200ac2ab8fa90fb63b5c46c80cf077a47942768065053a0fac04988b110d62cd44a1402b805200865a08003038a00448f2802116be0fac0cd89190c3e18743f381db1676027a014c711001a095c3c58029168200ac2ab87db059600147d48ed71232033c276883b02920cb47c7402b820e28da014c78b0022003412b800302de050c0908b41028228dc53589c914c21d2c3a489190fb6076c1138281074604ac446839b08d60f74180400d800600343a287470e7e26fc48d8029147a00ac23e855d02062bbc0b281050d7611cc02a832d065e1b2c2df830b1e9d00ae39f878b23ca0d1c47685e1033500a6006878b0f7e21448f2400d80fe1c44001800d0fc211f402b89c3124629943a586870f7e29042ae87b915de040c01588dd01c60414196832f097a1932006c00d14ca47944918158801b2d04006801100fe051c2b48257000600a453589c90e961d2434387db077e00f41138857005e42d4530402f916a076c60880e1006219a4266805c805301fc388802907d6324448c903714ae20ec2fb8512801b01fc12b800b14ca47944918028801700440a385e901b5000e00680030082031c028805f005e011c005811b02fa047c203828901a21d743ad8c17025a0124093883312f2118a039c08903390146023801100a201f46968184808f000c039805f0016018408d817d0e821d0c05183e707d21a1c12180a718562d34063875b08e6011c3c140a78d0e070461540a38006002c08d831102fa00441bb8dcf1f4a0422039c041005e000c063855d0016018408d817d0d0e03ac24c87b901a20cb4197817f024e25e4021c5bf0c99010601787bf0006002c08d811f01b206ec8228c910fce1e3c100402f8016000c08d847d004703640dd8b06801f037485a807501660442001c003001b002c02680a080070034001842f0146003c017872f0e8a1d1c3ed80410016010c00180a30fb60034217802f0046047c513840700e5028e0068003008610bc23e80a310a228dc0b68a4681470034005842f14f228c44ee90c71482473448c8cd31ae6410c4c1402f8016047c0924003808600bc001800b025a088402590b4808700bc006800b002201440c6807d01fe061409886af019610cc228924d01ca329c91b92610ae100be05187e1005e010c006800b023e2c14052873f0e8e4cac51e89d90aba101c60b824302160124130832d106a21dc06940a5960a037c3888a6513ba29041ce874b0e9200ac3c1868704862374361850d08e61dc401a82e305de3e9411340a3805e002c00681a517da479204fc19f14c9010e00680030016058466c804308fa10bc04f873f02da28f204fc00d023e02a2021c00b0006058466c800d0cba047c0d291e516b20fac48c87e90322010c3f39037027e0a7440f8c56809b397407f86d3014d00363df811f0022002c001800d009a022409287450e5e1f6c165809f0aae251c020409f90a228da039c2cb121628c44e883bf03cd01362d2847d0c6e178c01b80f3030a02cc2848111109204cc15085990d5e10ac072400d805e) (ReplayFast.packedGroup 6 0x31a466a8227106e012460b400f81fe0032004c001000e003400485f9002204e4007802704420dd40aa913703050046000800d0b82006423e883d18d20044212812d0a21006600580010b8a0e1400c83950eb231f2004c001001a063407f84250a22005c23e87bf0012138a00bc0010156002a00ac557029a4a1a009c1a3019a18fc27e85cc8023000400b400d8016000408e400b800e00042a140078002136c0008019000e0054009800d094a004400584e30036000400e8b1f0a21007605e86f50a9601ec3a98fe28017000400d8001002200340098007003202f469b8253072a053c005801d16ba1c8a00ec0010b8a144436e8243090249343578207003a326c212401d807216942cc811302ee476a005c007002602f400886f50a9624b4029804b0132002a006c001003600040098007002a006400684e30c4600747cd8372803b000463b8511002f31bc2e0400d8002004c00380bd002a0064039825106ea053c006827a802b09a400080070026009400d401380020d4c00380bd0ba9001e0038001032e00641ca8b5f0c52189c4be8003000a00f448c8002800f00440098001000d004e00081b480230004046400780e2006a002c0010b71000e0b88001800a000402680050002001c02c80010d92000c008804b125a014c005c0f300ee0dd40c14007817a001600080a10016194c000800b000e03a41f880a1002601fc001805b000200443888071000a3b5c3ed802f09da1a7c165883a8027002c03f801300023ca405086c902f203d43668118802706b4000400b80021b34030400780020284329807f00023ca486980a104d200440a38007055a025c39480151091001e2ce80010d92004400380f300ee063c6ab8e0d0736112c20481c301ad001e2ce84550a8e15f4256808e80030004009811b00060574003800b08fa049c2ab817d0056031c4928aef020a00b435d805508e630fc19680c30a36162c36040138002002c02b801d0002001c093800b02f611f42ab817d003d001e000800b025200040098017038e002c001815d02fa11f4003855d020a0a2463a8162802f000400b801d8056031a00bc0070022004c05e802901e6116c000800b00be000c027815d08fa157408292190b1a034423286f524d1004e001800102ba05f4005847d000e015c3df811b018e082463480d1027203ea000c0030022002c009800108fa001c02d8c1f034e032c9c98fa9073626dc51788c912aa246401b84fb0f09004e0008011001611f4003800300ae307c0d380cb27260e6c1ee88c909f61efc2178fa9136e28c432c8919006e1d14298824b0275000600980110016008c001847d000e009c0d3802901da01f400e840101de005c3418000803b008c00880070006004c013802900fa069c0768399040603bc9d4800180ee116c00040138016008c0018031005611f4043805b12321d1c3a2801d053a21ac00980210c1e4712018c007017a307c014c011000e002c0018375005211f40d3810d01da02740188085050a0312018c47d07320e6c15880c5012a05d2015c7bf0015008e00380030022008c01381a701da02dc0aa807701660a9401482d904f20432013c0b701e5008e00580570f7e11f4001808700b61d1c3a28919053a068c4358013003a157408180210c1e188408287b118ea162c0664021801611f40018c1100d10076005847d00061d1448c874700b60a744358013027e001c51d803703b60b144754013800600441bb89b9017626f2005c00b0046000c005815d0026049c06c817d000e00440dd8d7317722d7c01b87e7166a120c242817b0ea602f411c8d6b00be322455f896100761ed4197803501fa4adc1d8841b1585004e00580d9026a002c06c8007000602f41ba8189002202f402f82430006094463b814f02e6081c077815a8017002c00993590026002c916401384d2002c00e8115000e000c00880130042009c51b40218016007408a80070006004403c90b500fa0dec05c86af202e030200ec2690e22002c0038699003a00844288923146224643ed808b1dad008600e800b16be184c4288011218e296c4c587e6803b15fc005800700222d7c306802b003a00841ee8b06803b133c2168ca70bbe132400e402b8006270c49190c7006235cc01b882a804303cc1cd839902d2467a005c2690016001c001802b004224bc4e48a730d1e24644aa8c3f006e1e143b286bf19f611c43b140378006073c1f480f7007e1052010c57f0f16001c010800300b600dc1f58d73006220ac5c880f7007f0e8c06581a6806f000c7df4021800e1a642ab87db128e0b2c48c8ed709da008441d402b8006004401280278fb60e8c3d281a6804b34dc05e816f00e2018c1bc85df002b13cc079400b84d2002c0038003002204dc05e8027009e0dd401490b50136009402d8014805301d405980f0804b001c05e8024804f001c00185e100de02f41ba80251392278c5308a250c5e076c0228207025e032c0ad4025804e000c02d80310049009e5dc8a58804b270461689ae802b27244f18a7314c2289448c8014801709a400380bd0006004402d800b146e26dc4e88d7306ea1e8c1f5806719122d7c60d803f0fce246482189610c1a00ec3da832f0ea603f408092b70472120c24284650ace00d40d185991426106c27085a101ae02c2005c007017a000c0088c7706ea)) (q (ReplayFast.packedGroup 2 0x14ec244800f0002000c00585c5070a005c3df80110cba1d143a38009006611f400a8c7d00160c44001800500160f9c3ca8919002500563a98723097200640008003000a002c00b847d0012129424380150b150066002800300161d6c3a28747027a093a008c001000a002c00187450e8e138c23e85c10466) (ReplayFast.packedGroup 1 0x3800b0002000c28886d5001a00142e28221062208da002c001001a0024252807d0d5e10cc00b8ed708f9000e00380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466049 : (runProg 6 (evenMask 217) (s2466049,get4 s2466049 0) p2466049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h51 h54 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u115 := (R u51 Z2594 51)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2466049 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3257,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z824 65),Z4080,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1576,(R u110 Z2376 110)⟩,⟨⟨(R u7 Z295 7),Z3522,(R u7 Z295 7),(R u7 Z295 7)⟩,Z999,(R Z1795 u115 115),Z2480⟩,⟨⟨(R u27 Z480 27),Z3908,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1155 71),(R u7 Z1967 7),Z2691⟩,⟨⟨(R u6 Z641 6),Z3988,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1440,Z2181,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z4110,Z873,Z873⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1035,Z1833,(R u54 Z2560 54)⟩,⟨⟨Z528,Z3930,Z528,Z528⟩,(R Z1214 u96 96),(R u71 Z2003 71),Z2742⟩,⟨⟨(R u7 Z691 7),Z4008,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),Z2254,Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z905 51),Z4128,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1707,Z2414⟩,⟨⟨(R Z391 u137 137),Z3703,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1069 6),Z1869,(R (R (R u51 Z2616 51) u59 59) u179 179)⟩,⟨⟨Z570,Z3948,Z570,Z570⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),Z2043,(R u54 Z2765 54)⟩,⟨⟨(R u71 Z727 71),Z4027,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1500,Z2272,(R u123 (R (R Z3050 u91 91) u115 115) 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z973 u28 28) u148 148),Z4146,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,Z1744,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z446,Z3854,Z446,Z446⟩,(R u7 Z1118 7),Z1905,Z2659⟩,⟨⟨Z609,Z3970,Z609,Z609⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u57 Z2080 57),Z2815⟩,⟨⟨Z772,Z4046,Z772,Z772⟩,(R u32 Z1536 32),(R u110 Z2356 110),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3293,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z4085,Z847,Z847⟩,(R (R Z1585 u91 91) u96 96),(R u110 Z2380 110)⟩,⟨⟨(R u71 Z301 71),Z3547,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1003,Z1799,(R u57 Z2493 57)⟩,⟨⟨(R u27 Z490 27),Z3916,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u32 Z1168 32),(R u7 Z1974 7),(R Z2695 u115 115)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3994,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z4114,Z880,Z880⟩,(R Z1661 u161 161),Z2398⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3661,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1043,Z1841,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3934,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,(R u57 Z1226 57),Z2013,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4012,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1484 32),Z2260,(R Z2907 u118 118)⟩⟩,⟨⟨⟨Z163,Z3384,Z163,Z163⟩,⟨(R u51 (R u27 Z913 27) 51),Z4132,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,Z1718,Z2419⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3756,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u54 (R u6 Z1076 6) 54),Z1879,Z2647⟩,⟨⟨Z576,Z3956,Z576,Z576⟩,(R (R Z1317 u89 89) u122 122),Z2051,(R u54 Z2770 54)⟩,⟨⟨Z735,Z4031,Z735,Z735⟩,Z1514,Z2276,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z4151,Z981,Z981⟩,(R u51 Z1749 51),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z453,Z3896,Z453,Z453⟩,(R u7 Z1126 7),(R u6 Z1918 6),Z2663⟩,⟨⟨Z616,Z3974,Z616,Z616⟩,Z1416,Z2117,Z2820⟩,⟨⟨(R Z790 u96 96),Z4052,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 (R u27 Z1540 27) 32),(R u110 Z2360 110),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4089,Z856,Z856⟩,(R u32 Z1601 32),Z2384⟩,⟨⟨(R u71 Z309 71),Z3599,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1019,Z1812,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z504,Z3920,Z504,Z504⟩,(R u32 Z1181 32),(R u71 Z1988 71),Z2700⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,(R (R Z2196 u59 59) u171 171),Z2869⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z889,Z4119,Z889,Z889⟩,(R (R Z1687 u105 105) u113 113),Z2406⟩,⟨⟨(R u1 Z370 1),Z3670,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1053 u69 69),Z1848,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z554,Z3938,Z554,Z554⟩,(R u57 Z1234 57),Z2023,(R u54 Z2756 54)⟩,⟨⟨(R u7 Z706 7),Z4016,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2264,(R Z2911 u118 118)⟩⟩,⟨⟨⟨Z189,Z3390,Z189,Z189⟩,⟨(R (R Z948 u91 91) u115 115),Z4137,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1725,Z2424⟩,⟨⟨Z428,Z3813,Z428,Z428⟩,(R u70 Z1091 70),Z1889,(R u51 Z2651 51)⟩,⟨⟨Z580,Z3960,Z580,Z580⟩,(R Z1321 u122 122),Z2061,(R u54 Z2778 54)⟩,⟨⟨Z746,Z4037,Z746,Z746⟩,Z1526,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3096⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3471,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z990,Z4160,Z990,Z990⟩,(R u51 Z1758 51),Z2466⟩,⟨⟨Z463,Z3900,Z463,Z463⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2667⟩,⟨⟨Z625,Z3978,Z625,Z625⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2830⟩,⟨⟨(R u1 Z798 1),Z4056,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1545 27),(R u110 Z2365 110),(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3313 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z4105,Z866,Z866⟩,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),Z2388⟩,⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1028 u5 5),(R (R Z1824 u44 44) u164 164),Z2541⟩,⟨⟨(R Z524 u91 91),Z3924,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1196,(R u71 Z1997 71),(R u54 Z2707 54)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4002,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R (R Z1476 u89 89) u125 125),(R Z2218 u105 105),Z2891⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3355,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z4123,Z898,Z898⟩,Z1698,Z2410⟩,⟨⟨(R u1 Z379 1),Z3692,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1060 6),Z1852,(R u51 Z2607 51)⟩,⟨⟨Z565,Z3944,Z565,Z565⟩,Z1277,Z2034,(R u54 Z2760 54)⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1493 32),Z2268,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z952,Z4142,Z952,Z952⟩,Z1733,Z2433⟩,⟨⟨Z437,Z3821,Z437,Z437⟩,(R Z1105 u118 118),(R Z1900 u69 69),(R u51 Z2655 51)⟩,⟨⟨(R Z601 u5 5),Z3964,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1339 27),(R u57 Z2072 57),(R u51 Z2811 51)⟩,⟨⟨(R u32 Z755 32),Z4041,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1531 u96 96),(R u110 Z2306 110),Z3158⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z995,Z4164,Z995,Z995⟩,Z1773,(R u110 Z2473 110)⟩,⟨⟨Z472,Z3904,Z472,Z472⟩,(R u71 Z1148 71),(R u110 (R u70 Z1949 70) 110),Z2687⟩,⟨⟨(R Z631 u69 69),Z3982,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1429,(R u110 Z2156 110),Z2840⟩,⟨⟨(R u1 Z806 1),Z4061,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1550,(R u110 Z2369 110),Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3261 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z4081,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1581 u91 91) u96 96),(R u110 Z2377 110)⟩,⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1000,(R Z1796 u115 115),Z2481⟩,⟨⟨Z481,Z3911,Z481,Z481⟩,(R u71 Z1156 71),(R u7 Z1968 7),Z2692⟩,⟨⟨(R u6 Z644 6),Z3991,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1442,Z2183,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z4111,Z875,Z875⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1037,Z1837,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z529,Z3931,Z529,Z529⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2004 71),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z694 7),Z4009,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,Z2255,Z2904⟩⟩,⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨(R u51 (R u27 Z907 27) 51),Z4129,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1710,Z2415⟩,⟨⟨(R u65 Z396 65),Z3706,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1071 6),(R Z1874 u5 5),(R (R (R u51 Z2618 51) u59 59) u179 179)⟩,⟨⟨Z573,Z3951,Z573,Z573⟩,Z1306,Z2045,(R u54 Z2766 54)⟩,⟨⟨(R u71 Z729 71),Z4028,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1506,Z2273,Z3052⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u28 28) u148 148),Z4148,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,Z1745,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z448,Z3866,Z448,Z448⟩,(R u7 Z1120 7),(R u6 Z1909 6),Z2660⟩,⟨⟨Z610,Z3971,Z610,Z610⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u57 Z2081 57),(R u51 Z2817 51)⟩,⟨⟨Z778,Z4047,Z778,Z778⟩,(R u32 Z1537 32),(R u110 Z2357 110),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3296,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z4086,Z849,Z849⟩,(R u32 Z1589 32),(R u110 Z2381 110)⟩,⟨⟨(R u71 Z302 71),Z3548,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1004,Z1800,(R u57 Z2496 57)⟩,⟨⟨(R u27 Z493 27),Z3917,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u32 Z1172 32),(R u7 Z1976 7),(R Z2696 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3995,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z4115,Z882,Z882⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3663,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1045,Z1843,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3935,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,(R u57 (R u27 Z1229 27) 57),Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4013,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1485 32),Z2261,(R Z2908 u118 118)⟩⟩,⟨⟨⟨Z164,Z3385,Z164,Z164⟩,⟨(R u51 (R u27 Z916 27) 51),Z4133,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,Z1721,Z2420⟩,⟨⟨Z421,Z3757,Z421,Z421⟩,(R u54 (R u6 Z1077 6) 54),Z1881,(R u51 Z2648 51)⟩,⟨⟨Z577,Z3957,Z577,Z577⟩,(R (R Z1318 u89 89) u122 122),Z2054,(R u54 Z2771 54)⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1516,Z2289,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z4152,Z985,Z985⟩,Z1751,(R u110 Z2462 110)⟩,⟨⟨Z457,Z3897,Z457,Z457⟩,(R u7 Z1127 7),(R u54 (R u6 Z1921 6) 54),Z2664⟩,⟨⟨Z618,Z3975,Z618,Z618⟩,Z1417,Z2126,Z2821⟩,⟨⟨(R Z791 u96 96),Z4053,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R u27 Z1541 27) 32),(R u110 Z2361 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z4102,Z858,Z858⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2385⟩,⟨⟨(R u71 Z310 71),Z3602,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1022,(R (R Z1820 u44 44) u164 164),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z507,Z3921,Z507,Z507⟩,Z1186,(R u71 Z1991 71),(R u54 Z2701 54)⟩,⟨⟨(R u70 Z673 70),Z3999,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R u123 Z2204 123),(R u54 Z2875 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z4120,Z892,Z892⟩,Z1693,Z2407⟩,⟨⟨(R u1 Z373 1),Z3689,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1054 u69 69),Z1849,(R u51 Z2601 51)⟩,⟨⟨Z556,Z3940,Z556,Z556⟩,(R u57 Z1235 57),Z2025,(R u54 Z2757 54)⟩,⟨⟨(R Z709 u143 143),Z4018,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1490,Z2265,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨(R (R Z949 u91 91) u115 115),Z4138,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1727,Z2429⟩,⟨⟨Z431,Z3816,Z431,Z431⟩,(R u70 Z1095 70),Z1890,(R u51 Z2652 51)⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,(R u27 Z1333 27),Z2063,Z2806⟩,⟨⟨(R u32 Z749 32),Z4038,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1528 u96 96),(R (R (R Z2301 u46 46) u61 61) u173 173),Z3097⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3472,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z991,Z4161,Z991,Z991⟩,(R u51 Z1760 51),Z2470⟩,⟨⟨Z466,Z3901,Z466,Z466⟩,(R u71 Z1142 71),(R u110 (R u70 Z1940 70) 110),Z2684⟩,⟨⟨(R Z627 u69 69),Z3979,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1424 u91 91) u96 96),(R (R (R Z2142 u46 46) u58 58) u170 170),Z2834⟩,⟨⟨(R u1 Z800 1),Z4058,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1546 27),(R u110 Z2366 110),(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3314 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z4106,Z868,Z868⟩,Z1640,Z2389⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1031,(R (R Z1825 u44 44) u164 164),(R u54 Z2547 54)⟩,⟨⟨(R Z525 u91 91),Z3925,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1202,(R u71 Z1999 71),Z2712⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4005,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R (R Z1477 u89 89) u125 125),Z2250,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z900 27),Z4124,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1701,Z2411⟩,⟨⟨(R u1 Z382 1),Z3696,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1063 6),Z1854,(R u51 Z2610 51)⟩,⟨⟨Z567,Z3945,Z567,Z567⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),Z2035,(R u54 Z2761 54)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1494 32),Z2269,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3420,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z957,Z4143,Z957,Z957⟩,Z1736,Z2434⟩,⟨⟨Z440,Z3823,Z440,Z440⟩,Z1110,(R Z1901 u69 69),(R u51 Z2656 51)⟩,⟨⟨(R Z602 u5 5),Z3965,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1343 27) u28 28) u155 155),(R u57 Z2074 57),(R u51 Z2812 51)⟩,⟨⟨(R u32 Z758 32),Z4043,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1533 u96 96),(R u110 Z2311 110),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z996,Z4165,Z996,Z996⟩,Z1774,(R u110 Z2474 110)⟩,⟨⟨Z473,Z3905,Z473,Z473⟩,(R u71 Z1150 71),Z1958,Z2688⟩,⟨⟨Z633,Z3983,Z633,Z633⟩,Z1430,(R u110 Z2161 110),Z2841⟩,⟨⟨(R u1 Z808 1),Z4062,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u27 Z1552 27),(R u110 Z2371 110),(R u123 Z3254 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4082,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1582 u91 91) u96 96),(R u110 Z2378 110)⟩,⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1001,(R Z1797 u115 115),Z2486⟩,⟨⟨(R u27 Z484 27),Z3912,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1158,(R u7 Z1971 7),Z2693⟩,⟨⟨(R u6 Z647 6),Z3992,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1449 u157 157),Z2185,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z4112,Z876,Z876⟩,(R u1 Z1655 1),Z2395⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1039,Z1838,Z2583⟩,⟨⟨Z532,Z3932,Z532,Z532⟩,(R u57 Z1223 57),Z2005,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4010,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1482 32),Z2256,Z2905⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨(R u27 Z909 27),Z4130,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1715,Z2416⟩,⟨⟨(R u65 Z399 65),Z3750,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u54 (R u6 Z1073 6) 54),(R Z1875 u5 5),(R (R (R u51 Z2619 51) u59 59) u179 179)⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,Z1309,Z2048,(R u54 Z2767 54)⟩,⟨⟨(R u71 Z730 71),Z4029,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2274,(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u28 28) u148 148),Z4149,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,Z1746,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,(R u7 Z1122 7),(R u6 Z1912 6),Z2661⟩,⟨⟨Z612,Z3972,Z612,Z612⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2083 57),(R u51 Z2818 51)⟩,⟨⟨(R Z786 u96 96),Z4049,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1538 32),(R u110 Z2358 110),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z4087,Z850,Z850⟩,(R u32 Z1590 32),Z2382⟩,⟨⟨(R u71 Z303 71),Z3550,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1005,Z1803,(R u57 Z2497 57)⟩,⟨⟨Z496,Z3918,Z496,Z496⟩,(R u32 Z1174 32),(R u7 Z1977 7),(R Z2697 u115 115)⟩,⟨⟨(R u70 Z664 70),Z3996,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u54 Z2862 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3324,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z4116,Z884,Z884⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3665,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1048,Z1846,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3936,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),Z2019,(R u54 Z2754 54)⟩,⟨⟨(R u7 Z703 7),Z4014,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1486,Z2262,(R Z2909 u118 118)⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨Z925,Z4135,Z925,Z925⟩,Z1722,Z2421⟩,⟨⟨Z424,Z3810,Z424,Z424⟩,(R u70 Z1086 70),Z1884,(R u51 Z2649 51)⟩,⟨⟨Z578,Z3958,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),Z2059,(R u54 Z2776 54)⟩,⟨⟨(R u32 Z742 32),Z4034,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1517,(R (R (R Z2297 u46 46) u61 61) u173 173),(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3469,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z988,Z4158,Z988,Z988⟩,(R u51 Z1752 51),(R u110 Z2463 110)⟩,⟨⟨Z459,Z3898,Z459,Z459⟩,(R u7 Z1129 7),(R u54 (R u6 Z1924 6) 54),Z2665⟩,⟨⟨Z619,Z3976,Z619,Z619⟩,Z1421,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u51 Z2823 51)⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,(R u32 Z1543 32),(R u110 Z2362 110),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z4103,Z860,Z860⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2386⟩,⟨⟨(R u71 Z311 71),Z3603,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1025 u5 5),(R (R Z1821 u44 44) u164 164),(R u57 Z2505 57)⟩,⟨⟨Z513,Z3922,Z513,Z513⟩,Z1190,(R u71 Z1993 71),(R u54 Z2704 54)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4000,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1462,(R u123 Z2215 123),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z4121,Z894,Z894⟩,Z1695,Z2408⟩,⟨⟨(R u1 Z376 1),Z3690,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1056 u69 69),Z1850,(R u51 Z2604 51)⟩,⟨⟨Z559,Z3941,Z559,Z559⟩,Z1269,Z2028,(R u54 Z2758 54)⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1491,Z2266,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3413,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4139,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1730,Z2430⟩,⟨⟨Z433,Z3817,Z433,Z433⟩,(R u70 Z1097 70),Z1892,(R u51 Z2653 51)⟩,⟨⟨Z596,Z3962,Z596,Z596⟩,(R u27 Z1334 27),(R u57 Z2067 57),(R u51 Z2807 51)⟩,⟨⟨(R u32 Z751 32),Z4039,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1529 u96 96),(R (R Z2302 u61 61) u173 173),Z3098⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z992,Z4162,Z992,Z992⟩,(R u51 Z1763 51),Z2471⟩,⟨⟨Z468,Z3902,Z468,Z468⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2685⟩,⟨⟨(R Z628 u69 69),Z3980,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1426 u91 91) u96 96),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2835⟩,⟨⟨(R u1 Z802 1),Z4059,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1547 27),(R u110 Z2367 110),Z3245⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3315 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z4108,Z870,Z870⟩,(R u1 Z1644 1),Z2390⟩,⟨⟨Z315,Z3635,Z315,Z315⟩,Z1032,Z1828,Z2551⟩,⟨⟨(R Z526 u91 91),Z3926,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1210 u96 96),(R u71 Z2000 71),Z2713⟩,⟨⟨Z686,Z4006,Z686,Z686⟩,(R Z1478 u125 125),Z2251,Z2893⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z902 51),Z4125,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1704,Z2412⟩,⟨⟨(R u1 Z383 1),Z3699,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1065 6),Z1860,(R u51 Z2613 51)⟩,⟨⟨Z568,Z3946,Z568,Z568⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),Z2040,(R u54 Z2762 54)⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),Z2270,(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3422,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z958,Z4144,Z958,Z958⟩,Z1741,Z2435⟩,⟨⟨Z442,Z3824,Z442,Z442⟩,(R u7 Z1113 7),(R Z1902 u69 69),(R u51 Z2657 51)⟩,⟨⟨(R Z604 u5 5),Z3966,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u57 Z2076 57),(R u51 Z2813 51)⟩,⟨⟨Z761,Z4044,Z761,Z761⟩,Z1534,Z2317,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z997,Z4166,Z997,Z997⟩,Z1777,(R u110 Z2476 110)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,(R u71 Z1152 71),(R u7 Z1962 7),Z2689⟩,⟨⟨(R u6 Z635 6),Z3984,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1431,(R (R Z2167 u105 105) u122 122),Z2846⟩,⟨⟨(R Z814 u145 145),Z4078,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u27 Z1553 27),(R u110 Z2372 110),(R u123 Z3255 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z4083,Z845,Z845⟩,(R (R Z1583 u91 91) u96 96),(R u110 Z2379 110)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1002,(R Z1798 u115 115),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z487,Z3915,Z487,Z487⟩,Z1163,(R u7 Z1973 7),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z650 6),Z3993,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u61 61) u157 157),Z2188,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z4113,Z878,Z878⟩,(R u1 Z1656 1),Z2396⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1041,Z1839,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z538,Z3933,Z538,Z538⟩,(R u57 Z1225 57),Z2011,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1483 32),Z2258,(R Z2906 u118 118)⟩⟩,⟨⟨⟨Z162,Z3382,Z162,Z162⟩,⟨(R u51 Z911 51),Z4131,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1716,Z2418⟩,⟨⟨(R u65 Z405 65),Z3754,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1074 6),(R Z1876 u5 5),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z575,Z3955,Z575,Z575⟩,Z1312,Z2049,(R u54 Z2768 54)⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2275,(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u28 28) u148 148),Z4150,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,Z1748,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z451,Z3895,Z451,Z451⟩,(R u7 Z1124 7),(R u54 (R u6 Z1915 6) 54),Z2662⟩,⟨⟨Z613,Z3973,Z613,Z613⟩,Z1415,Z2086,(R u51 Z2819 51)⟩,⟨⟨(R Z789 u96 96),Z4051,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 (R u27 Z1539 27) 32),(R u110 Z2359 110),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z4088,Z854,Z854⟩,(R u32 Z1595 32),Z2383⟩,⟨⟨(R u71 Z308 71),Z3598,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1013,Z1806,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z501,Z3919,Z501,Z501⟩,(R u32 Z1178 32),(R u7 Z1978 7),(R Z2698 u115 115)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3997,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u54 Z2863 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z4118,Z886,Z886⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z368,Z3666,Z368,Z368⟩,(R Z1051 u69 69),Z1847,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3937,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z2022,(R u54 Z2755 54)⟩,⟨⟨(R u7 Z704 7),Z4015,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2263,Z2910⟩⟩,⟨⟨⟨Z188,Z3388,Z188,Z188⟩,⟨(R Z947 u115 115),Z4136,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1724,Z2422⟩,⟨⟨Z425,Z3811,Z425,Z425⟩,(R u70 Z1089 70),Z1886,(R u51 Z2650 51)⟩,⟨⟨Z579,Z3959,Z579,Z579⟩,(R (R Z1320 u89 89) u122 122),Z2060,(R u54 Z2777 54)⟩,⟨⟨(R u32 Z745 32),Z4036,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1525,(R (R (R Z2299 u46 46) u61 61) u173 173),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3470,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z989,Z4159,Z989,Z989⟩,(R u51 Z1754 51),(R u110 Z2464 110)⟩,⟨⟨Z460,Z3899,Z460,Z460⟩,(R u7 Z1130 7),(R u70 Z1935 70),Z2666⟩,⟨⟨Z622,Z3977,Z622,Z622⟩,(R (R Z1422 u91 91) u96 96),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u51 Z2824 51)⟩,⟨⟨(R u1 Z795 1),Z4055,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1544 32),(R u110 Z2363 110),(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3312 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z4104,Z863,Z863⟩,(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2387⟩,⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1027 u5 5),(R (R Z1823 u44 44) u164 164),(R u57 Z2506 57)⟩,⟨⟨(R Z521 u91 91),Z3923,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1193,(R u71 Z1994 71),(R u54 Z2706 54)⟩,⟨⟨(R u70 Z676 70),Z4001,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,(R u123 Z2216 123),Z2890⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z4122,Z896,Z896⟩,Z1696,Z2409⟩,⟨⟨(R u1 Z377 1),Z3691,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1057,Z1851,(R u51 Z2606 51)⟩,⟨⟨Z561,Z3942,Z561,Z561⟩,Z1275,Z2033,(R u54 Z2759 54)⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1492 32),Z2267,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4140,Z951,Z951⟩,Z1731,Z2431⟩,⟨⟨Z434,Z3818,Z434,Z434⟩,(R u70 Z1100 70),Z1895,(R u51 Z2654 51)⟩,⟨⟨Z599,Z3963,Z599,Z599⟩,(R u27 Z1336 27),(R u57 Z2070 57),Z2808⟩,⟨⟨Z752,Z4040,Z752,Z752⟩,(R Z1530 u96 96),(R u110 Z2304 110),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z994,Z4163,Z994,Z994⟩,Z1768,(R u110 Z2472 110)⟩,⟨⟨Z469,Z3903,Z469,Z469⟩,(R u71 Z1146 71),(R u110 (R u70 Z1946 70) 110),Z2686⟩,⟨⟨(R Z630 u69 69),Z3981,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1428,(R u110 Z2154 110),Z2836⟩,⟨⟨(R u1 Z804 1),Z4060,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1549,(R u110 Z2368 110),Z3246⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3316 u96 96),Z35,Z35⟩,⟨Z872,Z4109,Z872,Z872⟩,(R u1 Z1647 1),Z2392⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1034,Z1829,(R u54 Z2553 54)⟩,⟨⟨Z527,Z3929,Z527,Z527⟩,(R Z1213 u96 96),(R u71 Z2002 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u7 Z688 7),Z4007,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1479 u89 89) u125 125),Z2253,Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z903 27),Z4127,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1705,Z2413⟩,⟨⟨(R u1 Z385 1),Z3701,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u54 (R u6 Z1067 6) 54),Z1866,(R (R (R u51 Z2615 51) u59 59) u179 179)⟩,⟨⟨Z569,Z3947,Z569,Z569⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z2042,(R u54 Z2764 54)⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),Z2271,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z963,Z4145,Z963,Z963⟩,Z1742,Z2444⟩,⟨⟨Z443,Z3825,Z443,Z443⟩,(R u7 Z1116 7),(R Z1903 u69 69),Z2658⟩,⟨⟨(R Z605 u5 5),Z3969,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),(R u57 Z2078 57),Z2814⟩,⟨⟨Z769,Z4045,Z769,Z769⟩,(R u32 (R u27 Z1535 27) 32),(R (R Z2328 u105 105) u125 125),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3521,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z998,Z4167,Z998,Z998⟩,Z1783,(R u110 Z2477 110)⟩,⟨⟨(R u27 Z477 27),Z3907,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1153 71),(R u7 Z1965 7),Z2690⟩,⟨⟨(R u6 Z638 6),Z3987,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1434,Z2170,Z2847⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1575,(R u110 Z2374 110),(R u123 Z3256 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466049 ok2466049)
