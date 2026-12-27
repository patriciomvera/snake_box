import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2446982 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 811059) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 10200875032) (lf 11476983971) (lf 11476983971)) (lf 1564735) (lf 136903762026649)) (node (node (lf 647175) (lf 3260685) (lf 647175) (lf 647175)) (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 7822230220957885309060) (lf 3293515) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170899) (lf 120410416455883) (lf 15369789635)) (node (node (lf 4093911069) (lf 16912449541) (lf 4093911069) (lf 4093911069)) (lf 12416639157) (lf 14027448525) (lf 1062978719843958954))) (node (node (node (lf 1597603) (lf 136904835801273) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 13422362664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325175) (lf 122610379350171)) (node (node (lf 270353) (lf 3277079) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 139653010145376) (lf 12685025453) (lf 12685025453)) (lf 125907840344261) (lf 15101321375)) (node (node (lf 18143619768341) (lf 3277151) (lf 18143619768341) (lf 18143619768341)) (lf 252230719546621972) (lf 7315497035) (lf 128108474425509)) (node (node (lf 2214846491) (lf 12482723847) (lf 2214846491) (lf 2214846491)) (lf 34638576115755) (lf 51132995625029) (lf 15906726061))) (node (node (node (lf 1122439) (lf 139104060407996) (lf 1122439) (lf 1122439)) (node (lf 3691323431) (lf 128654940913716) (lf 3691323431) (lf 3691323431)) (lf 12819243169) (lf 51133398294557)) (node (node (lf 3025491222364862709779) (lf 3244331) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449600047) (lf 13893165251) (lf 53332622934096)) (node (node (lf 101715631349909) (lf 57349) (lf 101715631349909) (lf 101715631349909)) (lf 1499191) (lf 15906480325) (lf 7382548518)) (node (node (lf 14966579355) (lf 16912449543) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 118761551593620) (lf 7449960527))) (node (node (node (lf 630829) (lf 1148553160883421374) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 119859250413626) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3277119) (lf 46732801187861) (lf 46732801187861)) (lf 1450159) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 120407194837147) (lf 12482723845) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651925142) (lf 14027448519) (lf 495455339820105770)) (node (node (lf 15100813465) (lf 14227767313) (lf 15100813465) (lf 15100813465)) (lf 12685107373) (lf 135254830006422) (lf 16040960209)))) (node (node (node (node (lf 286739) (lf 2023603) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 109961363914776) (lf 15235113123) (lf 15235113123)) (lf 69823216705583) (lf 136903761928345)) (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (node (lf 7315234859) (lf 138552693194836) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 10256524826167014998022) (lf 3244369) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550824099) (lf 129207314784459) (lf 1053967672365564066)) (node (node (lf 6241624093) (lf 139271) (lf 6241624093) (lf 6241624093)) (lf 16711622839) (lf 123709085556937) (lf 59930565189709))) (node (node (node (lf 172037) (lf 1121531562716496056) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 15301640232) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309471) (lf 999920078253801626)) (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 8412634141899923931268) (lf 17114587355)) (node (node (lf 252219172996694036) (lf 3178861) (lf 252219172996694036) (lf 252219172996694036)) (lf 101716973740197) (lf 6241755205) (lf 130307766132901)) (node (node (lf 2080595991) (lf 14227767303) (lf 2080595991) (lf 2080595991)) (lf 279256166205571098) (lf 50583239802948) (lf 139104127639757))) (node (node (node (lf 40134926082057) (lf 8523726942) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (lf 12416589985) (lf 68725987057749)) (node (node (lf 10403111059) (lf 3244337) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 40136939708425) (lf 53332622835744)) (node (node (lf 7969822190145161576596) (lf 139269) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 279253966913945622) (lf 5436465227) (lf 136904835899593)) (node (node (lf 8191210140627843104918) (lf 10200743953) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 16577716441) (lf 8523735119))) (node (node (node (lf 1679505) (lf 3219847) (lf 1679505) (lf 1679505)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3195205) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 7969930299079227113608) (lf 1013430876934635680)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 14966972619) (lf 131407546245291)) (node (node (lf 2885984291) (lf 15033171985) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 14564368537) (lf 16040730801)))) (node (node (node (node (lf 1204357) (lf 2040055) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 125354526933016) (lf 29139809902627) (lf 29139809902627)) (lf 11732412989545260630046) (lf 52233044189211)) (node (node (lf 1433735) (lf 3326223) (lf 1433735) (lf 1433735)) (node (lf 4094009381) (lf 128657491050586) (lf 4094009381) (lf 4094009381)) (lf 97926681115943859833552900) (lf 69825364451359)) (node (node (lf 100615985504407) (lf 3195219) (lf 100615985504407) (lf 100615985504407)) (lf 31339638579237) (lf 129207314768067) (lf 55531981545509)) (node (node (lf 14832345243) (lf 10200743943) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 8265082710607389065360) (lf 68726792429645))) (node (node (node (lf 1220741) (lf 8389492828) (lf 1220741) (lf 1220741)) (node (lf 1026919682161262724) (lf 17046683688) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 140200551833775) (lf 122060489179290)) (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 138555109113976) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 17114587343)) (node (node (lf 88520954929301) (lf 3342701) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 14027432139) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 15033171975) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 50583239688212) (lf 15906676909))) (node (node (node (lf 684626317392527492) (lf 69826371108926) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 819750800901554310) (lf 123157516910646) (lf 819750800901554310) (lf 819750800901554310)) (lf 104466222547104) (lf 68725718556749)) (node (node (lf 1220629) (lf 3227961) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 40136872591368) (lf 123710025179345)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 101717107957911) (lf 5302214727) (lf 61030211084387)) (node (node (lf 10625473221738958618640) (lf 12080021521) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860085) (lf 16577716423) (lf 16040943823))) (node (node (node (lf 1417373) (lf 3326211) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 119860189937736) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 123709890928797)) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (lf 3691405347) (lf 8560262142083443753096) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 15033171973) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 16040845519) (lf 131407411962059)) (node (node (lf 3422871587) (lf 15704342545) (lf 3422871587) (lf 3422871587)) (lf 12685058221) (lf 16711885001) (lf 15638077617)))) (node (node (node (node (lf 1335431) (lf 2023607) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 12819325087) (lf 423388948615217178)) (node (node (lf 1695919) (lf 3277077) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 125359358771296) (lf 11611234469) (lf 11611234469)) (lf 117111747289283) (lf 140202833862875)) (node (node (lf 12282159251) (lf 3178845) (lf 12282159251) (lf 12282159251)) (lf 29140480991253) (lf 1679437) (lf 55531914428452)) (node (node (lf 12684861589) (lf 12080021511) (lf 12684861589) (lf 12684861589)) (lf 34638710399027) (lf 6107586627) (lf 13429788191944845393964))) (node (node (node (lf 73735) (lf 139104127525053) (lf 73735) (lf 73735)) (node (lf 30239321546787) (lf 116560312827956) (lf 30239321546787) (lf 30239321546787)) (lf 12819341489) (lf 68725987057755)) (node (node (lf 1812127763) (lf 3211559) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 12027628456416746422278) (lf 53332690051153)) (node (node (lf 88520954929289) (lf 3342703) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571348) (lf 14027432133) (lf 6644359207)) (node (node (lf 12819112095) (lf 15704342535) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 630801) (lf 140204243271902) (lf 630801) (lf 630801)) (node (lf 252224121671548936) (lf 138550679928886) (lf 252224121671548936) (lf 252224121671548936)) (lf 4765294659) (lf 105181121517887267174711324)) (node (node (lf 46732801122323) (lf 3277117) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 119311039013063) (lf 123709890961569)) (node (node (lf 10404224882845128286226) (lf 12080021509) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642841239) (lf 7449731143) (lf 59930565173291)) (node (node (lf 15100813471) (lf 12482723857) (lf 15100813471) (lf 15100813471)) (lf 68723570810909) (lf 122060287819926) (lf 140203773485263))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 136352864600136) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (lf 92484965266054652776169490) (lf 12175256455500821782594) (lf 811043)) (node (node (lf 1946378261) (lf 15704342533) (lf 1946378261) (lf 1946378261)) (lf 66524279119913) (lf 53331750395977) (lf 1071986469458690250)) (node (node (lf 11208532131) (lf 16912449553) (lf 11208532131) (lf 11208532131)) (lf 16980091037) (lf 136904298930389) (lf 130857723101360))))) (node (node (node (node (node (lf 548869) (lf 679987) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 98966247473176) (lf 12013854883) (lf 12013854883)) (lf 34638576148527) (lf 136904298930377)) (node (node (lf 385055) (lf 3293453) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 1826911)) (node (node (lf 1237015) (lf 3342667) (lf 1237015) (lf 1237015)) (lf 12550856883) (lf 129206509478091) (lf 15369789603)) (node (node (lf 6241394717) (lf 16912523388) (lf 6241394717) (lf 6241394717)) (lf 101717107974297) (lf 123709085573321) (lf 1071985919098699946))) (node (node (node (lf 873787397950718084) (lf 136905708339416) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 14227767336) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17114325167) (lf 121510733373595)) (node (node (lf 401425) (lf 3162395) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 125908377215173) (lf 140202833862863)) (node (node (lf 18143619768329) (lf 3293535) (lf 18143619768329) (lf 18143619768329)) (lf 270245118056103956) (lf 5436448837) (lf 130307497681093)) (node (node (lf 2214846487) (lf 12483354682) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 51132995624981) (lf 139104127639781))) (node (node (node (lf 1237127) (lf 139104060407996) (lf 1237127) (lf 1237127)) (node (lf 3691307043) (lf 136351522422836) (lf 3691307043) (lf 3691307043)) (lf 12685090993) (lf 68725718605901)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 927851487757353094) (lf 436900847076114464)) (node (node (lf 119309428007061) (lf 1105925) (lf 119309428007061) (lf 119309428007061)) (lf 34638307680295) (lf 15906611405) (lf 60479716769830)) (node (node (lf 12819095703) (lf 16912539772) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 120960574849172) (lf 7449960495))) (node (node (node (lf 9887797121271134814212) (lf 3162371) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 123157785346106) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 3309887) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450157) (lf 128107668971721) (lf 1013431976714764448)) (node (node (lf 102814874558611) (lf 12483338298) (lf 102814874558611) (lf 102814874558611)) (lf 9076626847213796245654) (lf 14966989007) (lf 495455339819909162)) (node (node (lf 8264866511433774596240) (lf 14228267092) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685107357) (lf 15101272277) (lf 16040960177)))) (node (node (node (node (lf 548883) (lf 1859763) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 116558433779736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705567) (lf 9150593986187708924056)) (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 139652204838996) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 69825498701903)) (node (node (lf 10256632915856606773254) (lf 3293521) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550824083) (lf 120410416439491) (lf 1876069)) (node (node (lf 10805813403) (lf 1187847) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 14027432137) (lf 59930565189677))) (node (node (node (lf 303109) (lf 136904768684216) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 15704342568) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866551) (lf 122060556427418)) (node (node (lf 1450129) (lf 3178785) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 136355146301546) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670170696942895236) (lf 14967070879)) (node (node (lf 252215324504653832) (lf 3195245) (lf 252215324504653832) (lf 252215324504653832)) (lf 103915996995733) (lf 7315497029) (lf 128108474179749)) (node (node (lf 4228112411) (lf 14228185172) (lf 4228112411) (lf 4228112411)) (lf 270248416591036442) (lf 50583239802900) (lf 139104127639725))) (node (node (node (lf 79790579942186610048679940) (lf 8523726910) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95668720124038) (lf 109963377180726) (lf 95668720124038) (lf 95668720124038)) (lf 855787295642878112) (lf 53332555767837)) (node (node (lf 12013723795) (lf 3309873) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 44535120453641) (lf 53332488618016)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 252231819058266134) (lf 5436465223) (lf 16712016073)) (node (node (lf 1318945) (lf 10201735192) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 14967054487) (lf 8523735087))) (node (node (node (lf 1286277) (lf 3227907) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 138550948364346) (lf 96218878664867) (lf 96218878664867)) (lf 13356277955) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3227973) (lf 117108257235091) (lf 117108257235091)) (lf 3557187619) (lf 8560226109437932765320) (lf 1859683)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 31339772813353) (lf 16040714443) (lf 130307900334283)) (node (node (lf 3422855203) (lf 15033573472) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 15101272265) (lf 15906709713)))) (node (node (node (node (lf 1335429) (lf 16712130743) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 128653061865496) (lf 55528088969251) (lf 55528088969251)) (lf 11732696719070832476190) (lf 51133398278171)) (node (node (lf 1695879) (lf 3178773) (lf 1695879) (lf 1695879)) (node (lf 7315234853) (lf 136354072559706) (lf 7315234853) (lf 7315234853)) (lf 112713432342723) (lf 12913153249393756454942)) (node (node (lf 10671562903) (lf 3227987) (lf 10671562903) (lf 10671562903)) (lf 31339638579221) (lf 981897982156300482) (lf 59930162274341)) (node (node (lf 10805813397) (lf 10201653272) (lf 10805813397) (lf 10805813397)) (lf 16711622809) (lf 6107603027) (lf 68726792429613))) (node (node (node (lf 1351813) (lf 8389492796) (lf 1351813) (lf 1351813)) (node (lf 1026919682631049348) (lf 100067638165556) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551833759) (lf 1810525)) (node (node (lf 1812111379) (lf 3195173) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 4899528771) (lf 17114587295)) (node (node (lf 84122774184073) (lf 3244399) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 13758980293) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 15033491552) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 121510599237829) (lf 16980484301))) (node (node (node (lf 900799099506311300) (lf 140204310388927) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 22542605918217) (lf 125356540198966) (lf 22542605918217) (lf 22542605918217)) (lf 104465954111648) (lf 68725718556701)) (node (node (lf 29138736029715) (lf 3277113) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 43985364631560) (lf 123710025179297)) (node (node (lf 50031738724379) (lf 10201636888) (lf 50031738724379) (lf 50031738724379)) (lf 135802505339063) (lf 6375989323) (lf 61030211084363)) (node (node (lf 10625756950164884652048) (lf 12080783412) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860077) (lf 14966907031) (lf 16040943791))) (node (node (node (lf 1679517) (lf 3350935) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 123158724870216) (lf 129204227498147) (lf 129204227498147)) (lf 15235342531) (lf 139103322218701)) (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 1663051) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 15033475168) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 8781650092566125297862) (lf 131407411962027)) (node (node (lf 6644097059) (lf 15704662122) (lf 6644097059) (lf 6644097059)) (lf 12685058205) (lf 14564270233) (lf 130857723298000)))) (node (node (node (node (lf 1597575) (lf 2039929) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 12080021544) (lf 55528894308389) (lf 55528894308389)) (lf 17114325179) (lf 414381199000682522)) (node (node (lf 927837191354318982) (lf 3162391) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 125907840311491) (lf 123710025195679)) (node (node (lf 12282224791) (lf 3195229) (lf 12282224791) (lf 12282224791)) (lf 33538661720085) (lf 5436448843) (lf 59380406452260)) (node (node (lf 14832345237) (lf 12080701492) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 6107586579) (lf 15906726117))) (node (node (node (lf 188423) (lf 16980476124) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 119858847760436) (lf 2751782947) (lf 2751782947)) (lf 12819341473) (lf 53332555816989)) (node (node (lf 3422740499) (lf 3227943) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 113812943986883) (lf 53332690051105)) (node (node (lf 119307817394327) (lf 3252619) (lf 119307817394327) (lf 119307817394327)) (lf 828761849185206420) (lf 14832771277) (lf 7382777926)) (node (node (lf 14966595743) (lf 15704580202) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 120960776315076) (lf 9298226494919463764140))) (node (node (node (lf 237573) (lf 140204243271870) (lf 237573) (lf 237573)) (node (lf 252227970163589128) (lf 139650191573046) (lf 252227970163589128) (lf 252227970163589128)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 29139004497941) (lf 3162431) (lf 29139004497941) (lf 29139004497941)) (lf 1369121227842879504) (lf 128107668906183) (lf 123709890896033)) (node (node (lf 10404368998033204142098) (lf 12080685108) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802505322663) (lf 7449862223) (lf 61030076801099)) (node (node (lf 10805813401) (lf 12483436602) (lf 10805813401) (lf 10805813401)) (lf 11658617006051033448476) (lf 135254830153878) (lf 140203773485231))) (node (node (node (lf 385041) (lf 3178765) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 138551887888456) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 8265136760400524181660)) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405043) (lf 12175328513094859710530) (lf 7181459523)) (node (node (lf 4093878299) (lf 15704563818) (lf 4093878299) (lf 4093878299)) (lf 66524279119897) (lf 12396576851988690042896) (lf 1071986469458690218)) (node (node (lf 11476967587) (lf 16912621692) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 123709622493337) (lf 130857454665904))))) (node (node (node (node (node (lf 286727) (lf 6577340466) (lf 286727) (lf 286727)) (node (lf 15235080355) (lf 100065759117336) (lf 15235080355) (lf 15235080355)) (lf 34638576148511) (lf 123709622395033)) (node (node (lf 647199) (lf 3326221) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 128657088397396) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 53332690034767)) (node (node (lf 30238247673875) (lf 3178833) (lf 30238247673875) (lf 30238247673875)) (lf 12282388643) (lf 120410282221763) (lf 15772442819)) (node (node (lf 4093878293) (lf 17046683653) (lf 4093878293) (lf 4093878293)) (lf 136901614297269) (lf 14027448521) (lf 1941613))) (node (node (node (lf 1089541) (lf 136905708339384) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 14630469672) (lf 99517413499043) (lf 99517413499043)) (lf 17114325151) (lf 122610245001371)) (node (node (lf 663569) (lf 3195163) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 140202833862815)) (node (node (lf 18143619751945) (lf 3318163) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524872212) (lf 6241787981) (lf 125909316706469)) (node (node (lf 4228128799) (lf 13422362631) (lf 4228128799) (lf 4228128799)) (lf 279256166205636650) (lf 46734814781461) (lf 130307900350669))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 3691372583) (lf 138550545711156) (lf 3691372583) (lf 3691372583)) (lf 12685090977) (lf 68725718605853)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 1646665) (lf 53332622934048)) (node (node (lf 6789122479188201341064) (lf 1089543) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30239992635415) (lf 8707854109071898132676) (lf 16712016101)) (node (node (lf 14966579351) (lf 17046683655) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 990910679573102740) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 125356808634426) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466419) (lf 128107132035209) (lf 1013431976714698912)) (node (node (lf 120407060603027) (lf 13422362629) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651826838) (lf 16040730831) (lf 486447590205374506)) (node (node (lf 1335331) (lf 14630469649) (lf 1335331) (lf 1335331)) (lf 16980091067) (lf 14564368585) (lf 16040927441)))) (node (node (node (node (lf 548899) (lf 16510632114) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 119856968712216) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 1794139)) (node (node (lf 1695889) (lf 3260687) (lf 1695889) (lf 1695889)) (node (lf 4094042157) (lf 123159932829786) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 69825498701855)) (node (node (lf 100615582834835) (lf 3342673) (lf 100615582834835) (lf 100615582834835)) (lf 6863008549520194945170) (lf 129206509461699) (lf 59930162520133)) (node (node (lf 10537361557) (lf 1105937) (lf 10537361557) (lf 10537361557)) (lf 12416622745) (lf 15101206733) (lf 68726792478797))) (node (node (node (lf 565253) (lf 2072701) (lf 565253) (lf 565253)) (node (lf 810742502000967812) (lf 16643981352) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 1712273) (lf 3211553) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 138554169589866) (lf 1433647) (lf 1433647)) (lf 8412670172895966150788) (lf 140202699612367)) (node (node (lf 252219172996694024) (lf 3244397) (lf 252219172996694024) (lf 252219172996694024)) (lf 99517816152213) (lf 7315628109) (lf 130307497435301)) (node (node (lf 6375596059) (lf 14630469639) (lf 6375596059) (lf 6375596059)) (lf 279255615845777434) (lf 46734747664404) (lf 16980484325))) (node (node (node (lf 79791760533807327459983364) (lf 8523595838) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100066766635142) (lf 116560447045686) (lf 100066766635142) (lf 100066766635142)) (lf 104466222612656) (lf 68725987057741)) (node (node (lf 12013756563) (lf 3195187) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 43985364631620) (lf 123710025212113)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913847318) (lf 6376005711) (lf 136355080077512)) (node (node (lf 53328528793625) (lf 327697) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 14564253847) (lf 13503584176538449985582))) (node (node (node (lf 1417349) (lf 3260675) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 139650460008506) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 123709890928845)) (node (node (lf 99516339626131) (lf 3293509) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 8560262138234951729288) (lf 827491)) (node (node (lf 120409073901723) (lf 14630469637) (lf 120409073901723) (lf 120409073901723)) (lf 31339772813337) (lf 14966972615) (lf 130307900334251)) (node (node (lf 6644080675) (lf 15301640209) (lf 6644080675) (lf 6644080675)) (lf 139100906021037) (lf 16711950553) (lf 15906709681)))) (node (node (node (node (lf 1597573) (lf 2089207) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 136349643374616) (lf 55528894275619) (lf 55528894275619)) (lf 12819325111) (lf 423388948615282762)) (node (node (lf 1433759) (lf 3195157) (lf 1433759) (lf 1433759)) (node (lf 7315365933) (lf 138553095848026) (lf 7315365933) (lf 7315365933)) (lf 117111478853827) (lf 15101321435)) (node (node (lf 12282175639) (lf 3277139) (lf 12282175639) (lf 12282175639)) (lf 33538661834789) (lf 1053955576194228418) (lf 59380406698052)) (node (node (lf 12684894365) (lf 327687) (lf 12684894365) (lf 12684894365)) (lf 1116994424628740248) (lf 5704933443) (lf 13429788191944845590572))) (node (node (node (lf 1613957) (lf 8389361724) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 53332555817045)) (node (node (lf 3422724115) (lf 3227941) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 139654889193596) (lf 7449485359) (lf 7449485359)) (lf 5302198343) (lf 9371954918371161129118)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 6936804533563976614036) (lf 14832738507) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 121510599237781) (lf 16980484269))) (node (node (node (lf 237585) (lf 140204310257855) (lf 237585) (lf 237585)) (node (lf 2066251531580122365960) (lf 128655075131446) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 103366442483872) (lf 105180088500219139439820828)) (node (node (lf 46730922074131) (lf 3178813) (lf 46730922074131) (lf 46730922074131)) (lf 16040583343) (lf 43985364615176) (lf 123710025113761)) (node (node (lf 50031738740763) (lf 327685) (lf 50031738740763) (lf 50031738740763)) (lf 101717107859607) (lf 7449731147) (lf 61030211084331)) (node (node (lf 10805829789) (lf 12214255633) (lf 10805829789) (lf 10805829789)) (lf 68723570860061) (lf 16577716375) (lf 17114718415))) (node (node (node (lf 1679533) (lf 3178761) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 125357748158536) (lf 129205167038635) (lf 129205167038635)) (lf 15235375299) (lf 139103322218653)) (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 58829979623499) (lf 876643)) (node (node (lf 1286173) (lf 15301640197) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 1712209) (lf 131407411765419)) (node (node (lf 6644129827) (lf 16643981329) (lf 6644129827) (lf 6644129827)) (lf 16980091061) (lf 16711884953) (lf 130857723297968)))) (node (node (node (node (lf 1335443) (lf 136905775456473) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 12214255656) (lf 55528894341157) (lf 55528894341157)) (lf 12819292335) (lf 423388398255423514)) (node (node (lf 1187857) (lf 3211543) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 136354475212896) (lf 15906218155) (lf 15906218155)) (lf 125908377182403) (lf 15101321423)) (node (node (lf 6715326495144419672198) (lf 3277149) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 270246767524986916) (lf 5167996997) (lf 130307766132963)) (node (node (lf 14832607389) (lf 12214255623) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 12470404363979179180050) (lf 16980484331))) (node (node (node (lf 319495) (lf 16980476092) (lf 319495) (lf 319495)) (node (lf 30239724216359) (lf 123157382692916) (lf 30239724216359) (lf 30239724216359)) (lf 12819308721) (lf 51133398294605)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 13490512067) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (lf 846776247694688404) (lf 15906513101) (lf 7382777894)) (node (node (lf 10671579287) (lf 16643981319) (lf 10671579287) (lf 10671579287)) (lf 105015911211163) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 368669) (lf 140204243140798) (lf 368669) (lf 368669)) (node (lf 252227970163572744) (lf 109963645616186) (lf 252227970163572744) (lf 252227970163572744)) (lf 5570601027) (lf 123709890977997)) (node (node (lf 46731190542357) (lf 3211583) (lf 46731190542357) (lf 46731190542357)) (lf 11879702701) (lf 119311039013061) (lf 123709622460577)) (node (node (lf 10404369013426501156891) (lf 12214255621) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7010591510958326464662) (lf 4058707078566841499718) (lf 61030076801067)) (node (node (lf 123705863938201) (lf 13422362641) (lf 123705863938201) (lf 123705863938201)) (lf 11658900734477227884572) (lf 135254427353238) (lf 1144045712696787118))) (node (node (node (lf 647185) (lf 3195149) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 139651399532616) (lf 129205167022243) (lf 129205167022243)) (lf 55530236715075) (lf 9298167940976811278492)) (node (node (lf 7822122132367603810436) (lf 3244363) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550840499) (lf 12175328519692063694914) (lf 7181459491)) (node (node (lf 6241361947) (lf 16643981317) (lf 6241361947) (lf 6241361947)) (lf 66524279021593) (lf 12396644407632502292496) (lf 8781713157805590528170)) (node (node (lf 12013838499) (lf 17046683665) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 136903762026697) (lf 129757943038128))))) (node (node (node (node (node (lf 548871) (lf 2023651) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 102264782405656) (lf 12013887651) (lf 12013887651)) (lf 69823216705591) (lf 136904298930329)) (node (node (lf 9961593105864873607174) (lf 3162383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094009387) (lf 136353669906516) (lf 4094009387) (lf 4094009387)) (lf 55531042054213) (lf 69825498701915)) (node (node (lf 30238650343447) (lf 3211601) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 129206375243971) (lf 15772442787)) (node (node (lf 6241361941) (lf 17046741118) (lf 6241361941) (lf 6241361941)) (lf 12416639129) (lf 15101206735) (lf 68726792478821))) (node (node (node (lf 73733) (lf 136905708208312) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 15033172008) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309487) (lf 122060556427466)) (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 7822338331541218279556) (lf 14967070927)) (node (node (lf 2066179465188917542920) (lf 3342687) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 103916265447603) (lf 7315529805) (lf 130307766132933)) (node (node (lf 6375612447) (lf 13422878792) (lf 6375612447) (lf 6375612447)) (lf 279256166205636634) (lf 51132995510293) (lf 130307900350637))) (node (node (node (lf 1630343) (lf 69826438225983) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 139650057355316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12685025441) (lf 53332555767885)) (node (node (lf 12013707411) (lf 3211569) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 44535120453701) (lf 436900847076114464)) (node (node (lf 7969714099905612644488) (lf 1106053) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913945638) (lf 1695823) (lf 15638241481)) (node (node (lf 14966841503) (lf 17046757502) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 14967054535) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 3195139) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570650179) (lf 121510733455517)) (node (node (lf 83418980840616371454885892) (lf 3178821) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3691421747) (lf 8560262142083443769540) (lf 1013431976446263456)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 9076653868811560468630) (lf 13893198023) (lf 495454789460115498)) (node (node (lf 2617548835) (lf 14630920282) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 16711885013) (lf 16040927409)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114800375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391523) (lf 123155503644696) (lf 24741763391523) (lf 24741763391523)) (lf 69823216672799) (lf 52233044189259)) (node (node (lf 1302663) (lf 3293455) (lf 1302663) (lf 1302663)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 97926681115941660810297348) (lf 69825364451407)) (node (node (lf 10268893331) (lf 3162451) (lf 10268893331) (lf 10268893331)) (lf 1482805) (lf 129207314800843) (lf 59930162520101)) (node (node (lf 12684861595) (lf 1187975) (lf 12684861595) (lf 12684861595)) (lf 16711622837) (lf 15101206729) (lf 68726792478765))) (node (node (node (lf 1122437) (lf 68726792364093) (lf 1122437) (lf 1122437)) (node (lf 1026915284114751620) (lf 16912449576) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 140200551866527) (lf 120960977551514)) (node (node (lf 1204243) (lf 3244321) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 139653681234026) (lf 3288719403) (lf 3288719403)) (lf 8412670172896167501956) (lf 140202699612319)) (node (node (lf 252219172996677640) (lf 3309933) (lf 252219172996677640) (lf 252219172996677640)) (lf 103916265447573) (lf 3984911095072614334532) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 414377900465750036) (lf 15906676941))) (node (node (node (lf 79791760605864921497911300) (lf 69826371108926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100067236438150) (lf 119858981978166) (lf 100067236438150) (lf 100067236438150)) (lf 104466222612640) (lf 68725987057693)) (node (node (lf 801725406134829203) (lf 3211577) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040452267) (lf 360328107062231048) (lf 123710025212065)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253416822489110) (lf 7449747535) (lf 1925227)) (node (node (lf 53328528777241) (lf 1187880) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 16577667223) (lf 17114718443))) (node (node (node (lf 1679493) (lf 3293443) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 116561655005256) (lf 129204361732267) (lf 129204361732267)) (lf 15235326147) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 8560262142083443769480) (lf 7181475939)) (node (node (lf 120409073868947) (lf 14630821978) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136309) (lf 16040714439) (lf 130307900137643)) (node (node (lf 2886000675) (lf 15302008932) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 15101272217) (lf 15906513073)))) (node (node (node (node (lf 1204359) (lf 17114783927) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 12819325103) (lf 423388948615282714)) (node (node (lf 1695903) (lf 3227925) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 10671546515) (lf 3342675) (lf 10671546515) (lf 10671546515)) (lf 33538661834773) (lf 1053962173398221003) (lf 59380406698020)) (node (node (lf 14832378013) (lf 1105960) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 5704933395) (lf 13429720636300764741676))) (node (node (node (lf 1105927) (lf 68726725247036) (lf 1105927) (lf 1105927)) (node (lf 25841275035683) (lf 109963242962996) (lf 25841275035683) (lf 25841275035683)) (lf 12819341497) (lf 53332555817037)) (node (node (lf 5570207763) (lf 3309861) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 5302181955) (lf 1843297)) (node (node (lf 119307280507029) (lf 3309935) (lf 119307280507029) (lf 119307280507029)) (lf 846777897163571364) (lf 15906480331) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 119311307415701) (lf 139104127590605))) (node (node (node (lf 368657) (lf 140203773386943) (lf 368657) (lf 368657)) (node (lf 252227970163589156) (lf 136351656640566) (lf 252227970163589156) (lf 252227970163589156)) (lf 1597507) (lf 105181121531399715726983196)) (node (node (lf 46731190509587) (lf 3195197) (lf 46731190509587) (lf 46731190509587)) (lf 8781505959783715651750) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 50031738707987) (lf 1089576) (lf 50031738707987) (lf 50031738707987)) (lf 135802102669463) (lf 6375989319) (lf 59930565173323)) (node (node (lf 10805829785) (lf 12215001142) (lf 10805829785) (lf 10805829785)) (lf 68723570810925) (lf 135254830153926) (lf 17114718383))) (node (node (node (lf 918828892453732484) (lf 3211529) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 128656283091016) (lf 102816082649251) (lf 102816082649251)) (lf 1017924579749298371) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3342663) (lf 117110136316053) (lf 117110136316053)) (lf 3959840787) (lf 58829979607107) (lf 811075)) (node (node (lf 2214830107) (lf 15301910628) (lf 2214830107) (lf 2214830107)) (lf 31339638497305) (lf 53331750412361) (lf 129207851638955)) (node (node (lf 3615787041520735256611) (lf 16644186232) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 16980091053) (lf 123709622493385) (lf 1071986469257216176)))) (node (node (node (node (lf 1597587) (lf 136905775456441) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 12482723880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819292319) (lf 122610379350219)) (node (node (lf 139273) (lf 3227927) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 138553498501216) (lf 11879686309) (lf 11879686309)) (lf 117111747322053) (lf 17114603743)) (node (node (lf 1253401) (lf 3342685) (lf 1253401) (lf 1253401)) (lf 270246767524986900) (lf 6241755211) (lf 128108474425541)) (node (node (lf 1302559) (lf 12214919222) (lf 1302559) (lf 1302559)) (lf 33539064487979) (lf 1744981) (lf 15906726093))) (node (node (node (lf 581639) (lf 16980345020) (lf 581639) (lf 581639)) (node (lf 3154452519) (lf 125356405981236) (lf 3154452519) (lf 3154452519)) (lf 12819308705) (lf 68725718605909)) (node (node (lf 5570256915) (lf 3195179) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 13893181639) (lf 53332555735073)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (lf 846777897163456660) (lf 14832738501) (lf 6577242150)) (node (node (lf 12819095707) (lf 16644104312) (lf 12819095707) (lf 12819095707)) (lf 102816351084699) (lf 120960776315028) (lf 8523735147))) (node (node (node (lf 630813) (lf 140203706269886) (lf 630813) (lf 630813)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 6644342851) (lf 139103322218715)) (node (node (lf 46732801155093) (lf 3244351) (lf 46732801155093) (lf 46732801155093)) (lf 11879702701) (lf 128107132035269) (lf 1013431976714764496)) (node (node (lf 102815008792731) (lf 12214902838) (lf 102815008792731) (lf 102815008792731)) (lf 9076653869361651925158) (lf 14027448523) (lf 495455339820105802)) (node (node (lf 15100813469) (lf 13422960712) (lf 15100813469) (lf 15100813469)) (lf 12685107381) (lf 1108007568620961942) (lf 16040960233))) (node (node (node (lf 253959) (lf 3244301) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 7822230220957683957892) (lf 3260747) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148170915) (lf 113813212455107) (lf 15772459235)) (node (node (lf 2214830101) (lf 16644087928) (lf 2214830101) (lf 2214830101)) (lf 11511308765289750265880) (lf 12396644407632502259728) (lf 1071986469458493610)) (node (node (lf 15235063971) (lf 17046839422) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 119311307448473) (lf 811091))))))
set_option maxRecDepth 524288 in
private def p2446982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31344e585f30bd217bc4ef89e313d6121c6248c4f01a216c42d6864b18a316542cb8ad2989f0fd419f4c4d939e086c4e9820d189a0fd419f85b5107d313608f821b13a608341fa8c4698970bfc180802298931bbc3c484890e29311e032894f066e0cfc18080fc98871bbc38a85b10b521e246214c45939e084c10c89f30dde30c42fa85e71396278c38a87850f0e1e244fd883b0c6616c42d48c438b2a30ea620c0ad01561e143fe4c3f93f630f63c388329877262c4a5809d01aa03745694c3984820d2a61bc64f106130d649f886695c32b840434c338d061b12618c5f113be121c2f389e2985f0b9c1a44c2d8ece1d8429084f8985702ac054836f181d30a606d831e984f205c612c42110b5308e3c28b1a98430f044ed4c1f90f6018a60bc6830d0e305a60ec3cb1069306e20d8450983330244ef4c178c4e279a60ac47909d52b6e4328ada98271e1c4184c0f981e275a608c0df0b55303e2108452981b037c18f4c0b8dde1e1c604c4870e2923e649e88f8980f11b429984ac96eb30145ab87b316e9301641f883d0cf22eca601c0cb02392d5e1fc8b56980314f429c872e97f72fec5ffc6730f6e20ea5fdcb7917f52ff60ef86750dc52fee41d883d0cea2d5a5fccb030a251eee2a180770cea1eea5fbc53f094d2fd629f84ac97e702a405689eb0bda1b9a5f8c043008e17825f6cbe90f6e1ee45f64bef97d21ed43d98bed95ce01dc5f5c3f9107d2fa641d883d07ee2b9a5f3c37717cb01240974be38bce2a2a5f0c6310c4e1784064866b02e113662ed84d90bc12f7e0db81c308a12b9e3358ae697bb1274260847697b715ac2af87fa97b3108442e4bd78c0a1b9a5eac3f506712f4e2f485dc97a31a7436f4b97832e150c5cb405b86de016a5e7c7fd05921fca2efc69d097e177a5e6c4a30b892ea64bc878712e92e36152807696bb0e444134941846a0d8a470c7cf160d235e5af89689137021c208888d126a238235ec93f11ad133e37f880c8003040c5c6897d0002133c4ae837b103200ac0148b3d06422584172841506ce255411a8b5c899f2e344be837b00b700ac0148bc280032e344be8ba90d7a2574081895910322d9421089850802016c4a48029004e00044a0884d025e06c4267810b03a6226c49e88aa973f15345cf46bd971a1af44be4b5f805a00a45bb489185fa0f7c19b46bd86ea2d7a267c02d0052009c34186bd0d7616c44b485db0bc2179425884ce90e7021c439889097970f441d34bc990161dea5e3c16f0c612e365c68bc712b20ddc4aa4bc7978a179c4b485ed12e200b401485b10c6619245de8980978b0da44088826971b2e342f689710bce25a401680290b6200ac01486330c92260441f83cb07ea0c944ac4b8d975625745afcb8d16bd2f0e1738320978311ac2614bbf8f5e01da5dec3f5107d2eee3e4884897730fd419b4bb78f0a20ca5dac4a30e5d2ece3d98b969763205c2108b64975f1bb439d4bad8dda1cfa5c2c41517092eae4098b3897530df44aa49658f96212a267c4cf12c92e9e595896896b3216c5ac885c974b0b4404d4ba3870a209a5d0c68b0d922e7e2a78848973b0e3c4134b9b8d0621225ccc6950bb52e5e3da8076972b00a4013812e962720445894b938e96208a3a1c7bf0e852e4624f85ba914724f44514b8f8d0621325c6c24112a92e2e17e83c29713021c0ad8889114b24fc4524b8786060f941e14b8586060d825c1c6f50e792e06252807696ff204c17d838506c12df6353850f0c612dee24c85ba96f31ee403b4b63902a2d8a5bbc6490b612dd633b883a96e720445b8c5ed10452dbe2f3882696db0ba41904b2b805a00a45954b6b8be2208a5b4c41b15952d9e343884c96cb0bec1c0836096c7178c34f85da96c32cec4ac4b5f92aa2d76015802704b12d6e44487cb010d2d6635987d701352d5e1fb807696ab2d3c4ba4b538f92212a5a8c7ad10792d3e376802d00561c625a6c6a90bc12d2e31c8834969312d439d4b478dda1c625a2c5870dc92d0e4a1802516830c1c1828022917724ec45d4b3f8712209259ec2e9167700ac014832096730e244134b378e8e2cd625184f096671e8c41e4b31871e2092597c93b11e92cb637a88049657164c2d64b298bca1772593c3f508a92c9617d8813070a0d8a591c3f510792c8617483d106392c7e173836b06412c76243871896371bb438b4b19894a16dc19e83f3162f0fc403b4b158b262012581c53516052c4e2f385da96231ccc39885410f6201da587c7330e6215042534b098ade2c22586c27d0f052c2e37787870ebd2c2616a809a960f203c42c4b058dde1d9a581c53710752c061da862a95ff10bc216809a95fb1c0c4064afb8faa216257cc0d10b552bde18e8af5841a1cd2579c0d106412bc60b7862a95df10641e14aed84820d1a575c3c31012216a574c22d0e692b46007821d15a12b9e334807695cb0c24185802295c71dec3c182a90a6e01da570c88915bf018c56ec86910f92b6e431800e95b31c14288878095af1c14383802295ab0384569c00f15a3018c431893d10f51eae443893d12091ea63d587a900ed2b3e2878acd8d5a189a565c2fd07be0f0a564c40710952b1e2438a72958b090c1228ac3801e021c433893f11112b064448086957f11bc2368778957b12c439f4abb822a177255cc0f70b812ade0b8801100ed) (q (ReplayFast.packedGroup 6 0x340467c4b35815a029c59a4d018f7a32144f38863015a02a468087cf13fe1b9c68189ea976b1d1c5da4d078f5a341605680ab0e8a1ff2681c687109134064f987bd190a218c045808d0fba1bd439d8cff896233f640a85d6990b279c03280690c6632142f185eb0bde278c33f89df1396164c63b89ef0b2630ce3d6883d182230ca67dc81510b133e63d68cf7815a02ac3fc4cf5909610042284b27815602a41c78b2699e71d1c3fe4ce79116021a648c369185632444e94c8593ce0194034867b0cfa27ac6738c8513fe218c40a85e110b212c43de8cd30e7532164f58687190933c6043888d126a22c40e84ce799ce27fc34389ff190b02b405580a9109221343de8401190a1fe2677c2fb101933ae203884c99cf218c67389db0bce173c4fb8ceb19dd0d66044898f06b2300a677c10317b2275c42e82ef19db10041a44ceb998e2f644eb4ce9902e2f62673c8630836205442e4ce5803e05bc6324ce382060d22670c51115b20efc3184cdf87963376319883499b70e242294cd987a220d266bc77910160f0a62dcc5b13b533564f987cf0ff1334e3e786f513e5332e3c28830991b1d1c37689ee96df20445b7486390c632344fd89ff0d0618cc6654cd18f0a1fe2667c6ed189d3336044898f026a030c08e4ccb815602a44268401199330742284cc78152029c1b4836f06ea274c4e58cc58bd2330e07b814e998310544ed4cbf8152029c08a838b02993236646808d0112199433786b4997b1bd439d4b0d8e0e2c3265dc2e7063932e618183c0996f1e1441e4cb58802216a638c4b118e121a60688868996703c419e487b8b362012434c4790b81219e10d8b1a90cb11cc261486380d21aa4032869f0cfa205405680ab0152218c3fc885b10721004210841b08aa275c4ed82ef06d22bb44e748638d52279c03280690d3e19f463c89f313d61a0c319898b129602b405580a9013a1ef442b845308a20da41e5883907ca0fd437a87fd13b6274c17489cf19661d1c4ef873d0e76201418e831f047e090411d84b3096a166c10b89d7001e0e1c43188671396219443480db10f6222403180870af207343614cb3939e32644f74c8d80d20194646869f0d5219ea646cc8d0d0627fc655879d015a02ac658cca50ff132be3b983c8995b17d45ae4cab93e6319c4ff4ca9815a02ac3fd4ca7890e328c3fc4ca58f7a2122651c7850e2932861068c9f81be0c8264ec6ed1937090439e4c9984360c7264bc79d0fb9325605480a7192704541c3814c991f02a4053836906f6323a648c0ab01520da45934c8f939604540a64c8d80d2019434086950cfd07f6033894f03fa08b2645c2e71009322600e801f0e11321e239846f09d5303e05580a906d20dd46074c8590721142641c4011099320610d832498ff11e463ec21b168d31ee1c789d29747204c5d14c79815a02ac3e7879d0ff131de24385a898eb0f2c18e4c738c661b92638c7bd0e7531be1c489d6865727cc28b832b139617a44f186ef0be62c744ef4c6d839a1b22635c815101931a632f883e98cf1efc424432b8656318a632c5150c610cae195878513e61e1c41e89fa865727cc631878713f60fd41954b4d902a2d32195c32b13ee0f2c068851718c9318e28b8c6298cb274c1bd832498c727cc630c6ef0e2d0cae08f8065129e20442f3810101fa0cac00e801f0e161c244064c5f85de2bb262ec5f113bd316e177834898b30e1417d833698af1004203845107ca276a626c7bf0e79311e1c08454988b18cc2e14c43890a1c5261bc6830c4d30ce1fa89d28a2f273c10d89d3186e0e3461b89cf0426086410d820d13e61bbc28b89e3186627ec3c38c0913be17ac620c9eb187f19244184c33841a273c10d8219042630dc28b89e31396274c4f986ef011a01a4032894f187e034419780fd003e02bc0628515186627ac2f589df1812121c6204c339892262c4a5809d18861204007886310ca21ec031864b039e16ac2c989e7186618c2621c6ef0e2a310662187850c66210261fc9f3188a273c106821b0432084c61b851713c6272c4e98c4113d630fc23c8c430c662ef2620c9f30dde1c2c2f589df18121d346204c3f939e083410d8219042630dc28b89d3177a273c10d89d30d6e27cc10686ef011a02244c7806900ca19ec62b861f0a2a11c41fa833d10120bec60185e08a2f272c4e789d30bc627ac2f289df009227cc3778c3f0a2e16dc2da8c4d13f63164242847d188d3136377878710621c54294847d1899145e4f986ef067a145c4fd878710621c5431984790b85145e4f986ef0a2e11e42d98c598e2a314e3c288408a2f023403485c318a6199428b4c3f87960fd461f4c57939e314c62ac3f50679314e4c7894f10160bfc18082fb0046275c23b84b1189f090439f4c4786d2262c4a5809d0b8603440978c47039e2b4a623c369188e04aa626c3691316252c04e88310c66193c2e1806301a221ec095886510c6003c623c381020a275a61bc9cf188a27dc10d89d30426086410689f30dde262c4a5809d189a27ec3c3871508f2313c4e5837d188e17942f189df13d60124242847d186e20c441980630c660f2c43d85c3066e219406882fb10c604ac4eb8105001d311e62789e3188e30241e589df106e17ac32489ea989f17cc2f489df1812278a626c9cf0436274c1098219041a27cc4c5894b013a) (ReplayFast.packedGroup 6 0x206c5f087cf18962a3c5518cf58dea2c52655cb27102233ec42d86b10d6632aa666c2e905ce292265ec5e70b7d32ae21183f707f210e404d8947176601dc41d8ca98a761fe2593c3511a0e20ec4f78785139e2c9c43389d2992f0f9441f4c8d991a325c021804515d2267a64bc09b15fe3192646c9a31492026c2198c658d662172625c83b0fbe20941b487850dda30241e58c0d14112f863ea87d7189620ec5f98c650fbe20545f04c65902a26fc04d85bf0b86023c2f286b3178221740e185e098970c3c3eb87d5150e26ac4b58815013620ec35987df1766217441183ef0866070c2f88c339a421782443c93d110d30c6236851497e700c40cc8bb297c3179c4114b41806200d42e14b3585d20c72574c42b06cd2b96407882295af304c4f94865904211521acc94f131e312a1a8cc85166a0d644fb8bf30bea204456b880d131e218c43285e10112300c4a78d2713e61bd4572898f129e02244318c85166a0d644fb881115ae203443285e117e617d46018b4106062f842368351060a0bec05580a900ce2ba441c845495af218c1ac89f7190a21945f986eb15ae30c43808ae495af218c6428b3506b227dc40888650bc2202c375810317e617c44ef85f5139619944f1894f131e2b5c37f8119018627bc4eb8d35163a083461989d305ce0db41a44c3398aa2cd2618c8110bc21bac2fa8089131e02340348c65023a34ec572c9ef1862145c38c486586b227dc5f985f1131e023443284b106b227dc59a8c851022218c4a7898f101a30cc3188d3107760efc5728d33191a1e7456c4c8d93e627fc62dc7bf197930ce1ac89f717e617c44c7808d08e2130a5f9c35913ee204459c8863190a0d644fb8b351022176c33289e313ae02244c7808d00d22c9c41389d30726272c08e8c03139e037c632880d0dfe27bc58fc21b163d2cd659a835913ee019403485e70bda1a0259acbf313f618cc6198c8d13a62cd462d8cd913b5316e642835913ee218c40885db0bae02ac054894f131e2b94238846b0c6217041da83bb199a112a59ac633190a0d644fb89fb17e6218c40885db186632342eb894f131e023462d810f101a2b5c23984c313e62cd460989ee98b7275c4e982e71022176c0818089131e023403489cb023a0db40648c9713fe0d24046806918b5325e40885db0192325a646c359191a27da64bc80d18ca18c43b88b0698b710042038c5b13b532364088b9c98b733941e4880d0eee18c2619c863015a02a403280690dce1a025f9c35913ee218c61986b717e530ce1ac89f700ca01a4340888b9022179c59c435991160d644ff89fb015a02ac05486331865315e05680ab015230ce41888350f0a0f2c3fc87bd19e930560c086c491eb1bd43df8c9a91170d64445881913ae27fc62b8c149117222c1ac89ff13ae218c47a85d70bc2340460ac9ff1a36212a47ac359190a27fc431808b011a23d43de87dd0f3a325c258898f011a1cec3758c8d159220342618ce113b523d62588cf70f5a346c5d789ee9117218c44585e10bb60d646428863131e023464b84db098611cc694488b86b204544e5888b0962321433289e313fe18cc68d873b0ffe1bb461989ee9117046460a81151036321432f866510c6175c30589e30c6623d44454c15990a0d644ff88630112253c4c787bf18b627ca47ac0ad014e1ffc6468c150b51222e642835913fe199432f89eb022a206c43185d70c1613144c5809d0116023439d873d1a5a32ac3ee868d0d1632a44258747057a27bc043851711161c6449d845911ea12e2696cc8510c60464044894f131e316e56b8d2c86b3218c1ac8cfb19a633ec3de881510ba10844eb873b18b634e625881030bc10d664fd8d39102a321443180ad015202244c7808d00d2196c4f186e710ba33ec2f585ef0f7a334c3e789df13e6302c4f7873b096217846328359023a20343808d3a9a7327ec40a8c8510c60224032898f011a01a431986811a721ef466987cf13e61cec25888310bae17843c287870b6617a44f78c65023a34ec380880d0e6a33bc0fe4d3b929e263c0118b4115f9319600f80c918c934e64318cfa9a6f1ddc1e44d35901632140458067129e263c2008d3513fe101c4ed83e507860f040b7820915ae0a0269ac4011a65340620089d7015602a420389db07ca112c09e8d009a67218c42e4d3181120194697c0cd02e134a623886311a522032696cd27101934ae06f85b09683253c4c78b409a5302240328303060e05c2693c8190bc20464181830517c214440114d2586062032691c7bd0ef534764a7898f1896203268bc40110953406044898f023a300c648c0c90785316e42e8c910802106c62d4c8590c602b4054806500d2321468086e70cf5344e40c89d69a03344c33789eb13ce340440c881513ae345c4ff4d019a2619bc4f589e710c634744ff88590f7a3402690c4c3003e00842398d1f861a2032680cd0113de1bb464288630e7612c42eb4d1d8d0e346c4244d178d0e345a64bc0ad0156022c0468ca9192e1ff2637c0ab0152100462b8c6f08a5346e05680ab0f7a1fe43ce8d198f7e27ca68bc84d18af02ac0548c569a2b1bb44024d13990a344a680cc851a02344e03280690cfa218c688c0ad01521b9a687c04904b1331e60e8336991f331c64789d69a1b1ef44254d0b85fa133a59ac74916693426390880c9a03))) (q (ReplayFast.packedGroup 6 0x24f64d380229277266c01149359326008a495c9b7004524964cb80229247268c011491b935e008a48bc98f004524564c6802281230244011408f811e008a023c047004501160228022808301040114037806e008a472c9430045024e04980228087010c011406391ca018a007c8e5001d021e492808690df2494437490b924a242a480c9251201244e4928922910324d44404871926a21c2436c93510d923fe49a88fe910b24ec442486b927621aa468c93b11a122d649d88b4913f24ec44f48979276225a43cc93b10f1233649f88cc85f324fc17c4911927e24aa487c93f123523ee49f88fa917f24fc45f48b3927e22ca44ac93f1129223e49e888e91b724f446d48bd927a22f22cec9150b392336488859c911f243c2ce488d922e1672442c9130b390be646682f8810f223c0434881911a021a031c88500c521fe43f806290e32204031400f90e2003a437c86f001d21b6436800e90d721ac0074dbf8dde2c5258cc03516312b1601e8ac4972f02a45cb4dab8dfe36aa3a1c6f50e8530ce1c38c3298570da46154bdd8e022f72084c03b02110b6e05182da83a302840e841d38142074a072c02901c9039e01480e6844700ac111421f8056087a110c02b0441042e01d810a848f00f412344b9807e12e2246c02d0919122e016848a891f00b4247404d804e0132025c027009515f6052857c8af702942bd457f814a15fa027c027009d038e01480e29b7b0e3c4484b27815a2c9a65fc5f5197d2f060238bc097ef00d45fb4bf5806a2fd2601c0431805130e02384c2895700d425540538082014a2c8c0ad0b2103ee01880fa81fb00c407e40ff806203fa028c04100a1078e05481e29613011c584411d80860472127c045049d129e01a84a6820300c40804233806608ca126c0450499094602282508497011412544ad806a12b2254c035095112be01a84ae845f00cc1174231806608c2116c0330459350e0548d429abf00c46af4c318a6630c2603c035180d36ee28786269b73143c3c04db787ca31a26dac79d107936ce2b885630ff515963fa85650ff936c628785729b1b1dbc31748898316113a43ecd910f8a021c444893f10fa36343c7878d00c536be3df8a849b5b125c23b4dab8f4a1de4299872e9b5307041e14da78b1a1b926d2c0d302512e5e41e8b97107d368e3cf87a100ed36863d4883c9b3f09d41e04d9d830e20d2443c887010d366e28187789b330a741404d97902a1a7c42e4d9585222c6a6c9c2930639124626984d508b212426c8c64f1b1f0f6441a4d8d906620c41ec83d70c9a018a6c5c2c1057e0d1a6c4c40f1b0f1a344264d8581b60f6418f4d8387b220d46c0c187063d35fe2f7814e9107018c49288829afb1ffc38a4d7b8c7229fa6bcc7f50a7a1fea6bbc1bb08a535d62fa88269ae7077c2284d718dda2a0a61acc35001d23b649288ec9adf205442d4d6d8e7635ae231880495bb018c56e88c69ad31bb439d880508c612e25e4cbc9078123ae49d88ea9acf0acc15883469acb034418f4d63920e23a649f88e89ac30f9441e4d5f818a063407f4203840608041e04d5d90161bfc38182810781356e31c88309ab318cc3624d5785320f026aac2cb0791354e12186f90e7935463438c668f5715ec3d580869a9f09f41e04d4d85fa0f026a5c20d06393526408882899230c2c6484d47897a175a6a2c6a910c1350e0da818b03c535061e588329a7f13042eb4d3d8a1a11da69dc6f5150934d6250872e95c70f241e0818f15c534a61ef844a977f1ec45df48f1927a23c2693c2ef080e0e9a1b2c62b0c4e0aa40c78b0300ed0d761b2880906b930563278c151069348633c867700ed3236339867500ed312e19d8337033203f2619c41f02220d82587cb0f16b300d43994b278a7a164257fc6ed18112ade5938ab715fe2d644a3899b07ea20fc41e8c050f6a2ecc0cd87ad128e00644db822f067a0b946934bf185ca20325acc8111a522c9c5ac8423164e2044694842501352bfe4088d29164e1aa442e885911c22fc43eb809b037e070c31586310bc219a46464ab7902234a45ec8b27061e2adc354885d10b22fc457f87d7013610cc0e18c32956f0c3c5ec88111896348400c801b128e26dc3a287ad104620ec41e85e717ee2adc1f6822d17c134864088d29164e2d6462588111a522f645938aff1a422adc2f385f5107e20f431987ad151e2a0c5088d018b2630425d2c0451749312e5938c4b0bce34041f28d209a5b1f5c216885a9a531ac457d4d278dda349a625cb2710221bb46998d2d10ba2bec62584251a5134ce3eb842310b534b635986b10dda312c694c09b1a4f26bc58a89aa9a432f6455b883d0f5a20fc3198b271022208c3ef8cfb10b61aa435886b31a02108c04d89a7135e26dc65589aa9a03301467bc031006a1702655c59318ed2f6640885f117252ade65587d70faa1f3c5938811156e2f64354866910ba2fc404d81bf038618c42f08c8d88e214525ecc3f7156e20e43198cab0fae1f541878b2717b21acc04d8019128e269c4d7822d16ae2dd429f89ab0b262f8463b89b697c31d1439b4bd990222c9c3ea87d718960f2c42e8bd9086e1094412809b0e8a267c4cb89b706d6326255bc811164e32ac3ea87d7189620ec15487ad0f661f7c41185f517c21aa442e862b037e063c55b4c4b85ca0ba41738c8c97c3) (q (ReplayFast.packedGroup 6 0x3ab42f287bf0dea1cec56484b1149e3abe40c85d69d5b25bc4f38e9915220de453882e913ca26b44b687bf0dea313439d8ac9100a08fc11d84b10966293c673886b103202f405b85d7064217a4129812b14193a9631b8987130a27144fe89ff14622ad454b8a471d321a143448e65155d39de37d8599100939d60e886ca9ccb0ba437a88050b3616646ef873d0f86339c4358263042207da6efc23f04762b0a31bc637156a27fc4c38b7499f30b8c2ba87f88efb073444388e68c6f18dc54f897313d63a646338a9a8c6f3a7c67c8a45138227e45178ab119d6296442688491776100420584090f7a1efc4438ac1155a1bfc3cd8bb50f3620644c089f9152a1c2c2cf839714f618dc50b85e9070e04542ee83610bb60c143be856d1bbd18de4738379009218dc2ba85790ff218ec16c86c51cea382a67cccf912b6274c51d8e991ced33e673288490f7a1efc3d68cf90fe61fd41718ead16b23a9274bc5790d81399642688491776102c20487bd0f7e33e43a38e651cf23a5c4ab8e9914553a5e67c8ead06f22cf474b4ead8dfe25ec5ba4e9799f23a5c67b8b749d2f395c3d6870b0b3e17a474b8e5d152226e40248ce7110e2b0447586370aea15e43fc863b05b21b1412e8e75839e39d2755c7330e5e0a9c1164ea98f5a1fca753cc010b213a966908c0116ae210a751c11506c1396e1e68217063918ee44a863b0d7e2b7c09682171cb518de360863709213a5e3d18e971076321469085b300661cd2750cceb0712296274fc5e71d3b204474dc74510453a663d18e971a4220ea74bc7b90dfe20f4152829b0e6a1dec3c0849d0ad62fe274ac4fb11f2307a749c6ff0f461de441d883d16063a32748cceb167e2942747c6ff0f4620ec41e872f0a7e3a360ce867a9d1718d42d54e8985de2cb2743c7450e613a165968a9a9d07101c5764e81872620aa59fc813167d39fe20383489cfb2cb45154e7b8aea1ef43f94e7994ee259c4ef8e549cef35445204e75842e307a739c7bf1521399673288489ce31bd45514e6f8f7e2a8a736c84d10921f143c4878b079e39ae2058e6988122b82733c80b06c139963df8e6392fe27dc72a8aaa9cc30ac446382da95bb2b7416d438b902618041c5882682af055c5694e5f8c02392a72eca131396254c72a4e5b85d218ec31b8c1f079a0c8c59a80b106ee039272cc98713fe39545574e57814a02843644e559c8a19e433b87a98f522d5c41e4e5393ce006c00b8019123539464b689ad13ca2894549821b06f238ea727c48d001e23ba726c2e91009392e1c988269c93203c42e4e2f9c5e0562723c78b132d391641d883f07f21ea2721c89f19cd3906182824a9c7f074443888b091ff074427d88ff116138f6319883a9c770ba44028321166a1bc437980e101b20f3456d8c1f1c73191c71bc4890b5138d61748d149c6726444e48a0f141a05de2c986350d821b145cf8881116207440bb86169c631b140e5844f07962cd2717c8a5158138b64ca8955139a213420584091c5718d440285ab0c2e185437886f30d8202cc2a48ac29c531b145d0864715c1389e713837306f228ca713ca1b06de2872712c2ef068d388e137877e9c432a7431c8a929c3f1ac4359801a9c3b158c2b684ee9c3737dc23985dc9c3309f45714e1781f238561f983389c27384c50e837d1409384e1ba837314013846236862e9c1f29543c38a529c1b07040b94e0b86fa012412e4e09954218e454b4e078376078a702cbbf00ee129439a4e03859e0b4c1054e0184fa368c3bd4dff9b461de26fec0990ad237ee3c189a704fd37e6037806b0cfa2d026fbc047008617726facceb1409313637a8c4c9be72a6c31c8a909bdb37b46f8caaf0f0e2aa26f7c1c102e137b65578bdd155137ae19589ee9bd31bb43c387149bcf24fc4958bdd8dde1c523bec6ff093a16ec6e885430a6a01d43be8bdd04fe025435a4b5980662d626f2caa91462333c52d4de3806600c419d4de18e0e0bfc4064ddf8d6a130c0e285dc9bbb1c144064ddb893e13a26ecc339067e0bfc1174dd7814e014a6eac1710c5d374e00880130619372e54c8639151d266e4cd8dcb106137466e7867d0b75371e01a849d1b8d373e2e0819b0b75373608c83609b9720cc1e88a3d0c7228ea6e4c91b0c7226324ddc01d060226ea6e3c30d008601141ae4dc580e605c26e1c03300620cfa6e0c80d0b7e16ec17280c701a2127418f893b060a28ca5c3c77b138f1cd44d1c1fb1345270e37f877b0e62081c4d149bf84362c824ddc0f1136f0cec19c82a5045d26ce0d188869337266c41849af8a2211da4d5c7491051269e3bc829d0f05268e14c822c933f2afc37f84a50a261de24cdca630c7229824cbc2191635008e4b580229327257c4cb498f9306264a4c6c973131d253e4bf898c9287261c4a1493f92f624fa49ec967127924ee4ad893a926b254c49a492b92ee24aa492c9571249248e4b18922923725bc48d4947882a2e1a04dc94f0135245e4a78916922b253448a4041805e010201bc945006d239601288e480a700bc0294051805e0142026c09f0099012e04f804a809f027c027404d80720132025c0390095013e01c804e8137251c04d401b8036026a00cc0190135005e00b809a804726ac0114997933e008a4c9c9c30045263e4d98022931b26fc0114943938e008a49fc9bb0045) (ReplayFast.packedGroup 6 0x26c417480d9100a39cc54d8e930f7a212c2048e7d8dee1be45614e738d221a3c73b8e2d8dfa30d473e8ac08a932a045468a271aea2a641bc859305d215245408a8d144e38b472889e912e226c455080e11cd3164c2d486170c2a213442481550a3a15547344e2d944e39444f4897113622a84319863d0c822b7c716868f0d2239cc5608a9b1cfb10243e3884a9c5b27a44d88aa1109a2124739840b08122a6c3e28ac09aeb164c71a4261846e001c5408a8d0b26289c54f8aa11bea35d47168a991da2283c06f85930b560ba418f83cf0d221a3c31e861113d225c44d882e906420c7c10b83cb15be2ccc5608a9b081209841d64e2d9c5a289a739c9eb12e63912716c21b1bea2044174832101be39f45074df590220da41bb88270bea283a6bace3515321d147484549863e0f2c5998e848a3711e42d6400785d208dc0038985138a27f45188ab515162a5c2c986350a362acc1bc8805182216ac2d48e510dd6038406c845f0a921a246ba8aa91bea2cd41e58b33155e1bf44368adb116239cc60f4df588f208343d687349aeb086c71d454988be1854360851d0a92307c47c8adb0dfa13ea28dca8b0c6a164c4088c111cfa2862003c2371c5a35d400386870d1a1a2c53f896d135a279454a8df5151e3b3c5608ce7110e22ac462851b1ca2396c60885a90b56038456f8e738a4639d272dc64b0c8e2b7a728c3791b5f0ba472d451b90f229fc4f289ad12da0de417487ff0b2a165c435821106422cd407080df0b460f340e88adf0d9615d42bc851b14e2013416d874704aa3a3c75481ef15221ef43b340079c5a36bc42480071bea2a3c54a87bd1d2639ca6fac37910360ba410d8e5111ff0c840bbc7ff0b4a1c62003c84d0812102c72b884905d2164c31a8eb702ee201430a85a90b561b1400380810eb6147407088fe9b5f38b453f8a89109a21246d78df5150536be3de8e931b5d37d64d489e112d225ac4f1837904362cd473683cb073a2a14722883d0c661e1430b87ff0e2d35d66fa8a89152a2ac4343881119d63adc52c8a17071235d26facdf50d0e1a343458a7f12da26b44f28a931d4a2a3c7678ac1110e3b445068ec11822037c1bb864b0c8e307c1e6821706493b0634385950b2e3b02768c8111cf93b064d6896d186a08447604ecf8812212c3de87c71d262a42766c211042e3142765c10302513b061748ec09d4b204434382e91d7e3a92760c377193d37d61748ceb10921ef46fa8a7f1526293c408838918ce209c54885f51d2628345478ebf86ee38ce06f8e3184360c826fac84d0812102c6fa8a87137a27d475b81769beb2134204840b102238c475b8df50bea38ca75bc6351a0138c640888490f7a33ac4f1896b149a0e2441385f514160ddc3df8a851c8a18cc7188e93150538c64268401043638c275ac5950b2e2b6a752ca0d1cfb17d47254df5904e2eac1c98df49c5b0ba45178a23144a164c34388490f7a38b45148e931cf938b634385931c5939e608a81488c6f0ba459642378c6e08dc55089b1153e25c44f4897313d6289c5468a99147a086c1748e79153a0de459a83cf079a395454d86ef1cda21a438b868f0d2217a42f28789141e29cc43f8c1f1c163afc15888869cf327ac4b985e71022209c73c8e55153539e61b485e705d23a945134e638f7e212a11bc237148a274c4ad8b749cbb39dc40289e78b3621aa31dc40718bd08de11b86371d6a3b047318eb713ce086c1bc82e9063a21346758401081610241ce8e5d152a18ec73c4ec984361bb44338bbb1d8f1c64560852b15bd18ee4fc89c106f20ba418e83cb167a167c2f485e5142e29ec0248e0b05b211440e58ba10d921b1456088870af218ea73cc32101a216fc43486330ffe185a72ec21b06f20c741e583211d8e17a42f28e571cf239740248e0b01a6096416c803d08a2072c5d0812d19ce227c0854ec7864203442e08479196e1c6a762c21b0dda219c38c852b1cae3b0e3cc80631261398e7318eb7954e27bc4bb8e551545398e73189e78d0e25bc4f38a951caa2a42731cceb1cc62ac44458a589cc7398c376821b05d23ada760ceb5145e273c4ab8e5514553ad611b8eb51aa2289275fc6ef05d2201473b859b10d6085475ec26303ed2aee40c8aba9d6b08dc31b8eb49d43179c4088ea1104d39b610d86ef06f21c5c7368b349d6b0ba475a8c670d0e2a3c54986ef04363ada75dc5e71d7320444114eb585d2167c1bc8c670d0e2a3c4b689e50dde086c40287170e320c7419080b70f121e2c22e83cf111e307a72cc21b10d108de31b8ab5152e291c11b86850d1239641748aa91462086c3778eb515663ade2f38811104e0da44344eb595521bbc1748a31043627f44e2898506f221a438b831d0bd217943c4878b079e286453e8c1f0092382c44382b104b108de5238ab514622aa411b8ab31cb2179c408882706d20ba4752c21b0dde21a638c886906413a6606885c0846f0ba45548a31043627f44e289850b3e0de4190831d1cb20f2c1e783cd0dde39dc38b88050e321e143c4859b108621fc60f886b0c66225c47582630d821b14072848b03ee15dc0e68237110d18de31b8ea5154226c454f897113d225cc4f58a27151a28f474c868f0d223ace7328a9a9d6317a4756c1150bb53a9631b86831d3e3a94343868d0d1625bc51289e714762a545498e991522)))) (q (q (ReplayFast.packedGroup 6 0xc841088efa84ab080413f41f3945e07cc1bc825483e718340f98a2e84ab3b4455841f3823e26044fc89c116b62cd44c089f91b5e270408f8b5b1e12102420582371c521a2c5608e5b110e307c43a8ef1080e29641c3840105d20f2c6378805089a07cc16c82550b52120c0264b5b9b5e08dc1088b5b1de6102c20488471c5131be3ff8daf046e047c4c089f913820ba478484010816101c204839b1c5229643458387022a3bc41ae823503ed0e8e0bf8007074628c46378ab31c560ddc7688a189c5728c46378ab305d227fc4c38bed1da22aa47198a1898df27fc4fe89c5130a261c1bc8e3b1c550e8e1d18ed518de0de477b4ef98dda2c7277bc9f712fe2fba76ac2e90c1a0e8c77e8b3b046e36bc19080d901be3c1c77c8ef71e12102c2048e290d163bc44438ac1001a21d445588c5183e396c0e886cb0af2013416d8ddf04a938a676a81d11c513c26174832101be03646d782371676212c426868d0d163c047788887158221d445588c5183e229472d81d102b61b2c1d6857903de013416d82549e0f0ba459d8f051c7600e401e82589e0b027c051825c9e07121c2d487ff16393c0615a82bf04ad3bfe15d8ae09dfb1834015821b0422085c11b8ef91dee3bee7798b5b108e102c2048bbb1de13bde4a2898b17da26d25adc84d0d161a344258237042200ac1748ef7042e00ac72d8b5a9df3253404e8bed13d93bde7778ef70b2a16a422fc45f10093bde436886b1152339c0ad82bb07593bd62d585b11d6a122460f4ef3846e2124425868d0d161024778c88719ce2b0460f8e5b08fe3bbc4354e3b85d2086c47f8e3a9ddf165c06c85aa88ff165423f85a89c870d246c58e4302113bb640c8eac9dbf11e439a4ed5915622b44438e5b197f2e7c3604c6f874631bc1bb836b1dbe32fc76a8c238436308a65fc9d7197e272a772c4c70d913b5676a8ee517553bae7688a129dbf20f441d83f706a23b745734c6f874631bc76f8d1b05d22fbc774ced1193e254a771c4870e353b7e106821b1dbe20f441d83f706a22b9c01a8be112ed3b7e76c8d1b17dd3b663d6897698df3b8c4258ac9080231bc1748edf05d22cd419083cb01be20fc773844d05463b645734ee787260e245024ee387460ba410d884b159210046378ed510260e2459f88271dbe3b8c41f83cb181a3b9676d8bed0bea254a771c8390fda1132770c81116d53b7e41e883b07960fdc1a8831f15ce037c76eced112a53b6e7688a109db3254c4af8ed78bea2eaa76aca5312be2fb2767c745104935b624385b08e5b1c1c139877a8747255c4e78bee846f0ba41e780e1063d05fe0038237074605fc55a46598036005c022417f82fe2a2432c868b0d1a1a0c174872d108e28bc55883791ada1ef440c87bf155a1bfc4068305060e263c2888e2d8f361de26b6caed14b135a6024825a8e5b28bc5588a8906f23944306898113f22704174884b1592102452c8ac110323ac450b872d063a0c7c10880d301b63b3c61a86fb1ad92336092825a8e5b2b2452c881915123ac450b89f91382212c2048ac1145e2ac4728837913020ba430683cf07362b7c6b4832101a61cb455686ff101a0c14183898f08ae30d446686f910091cb639686fb1c5935a65648a59103208346b48aad0dfe20341828307131e39b624e8ec49ad31bd4396c7610a421d9a32cc68b0d1a1a0c5178ab106f239444c089f913820ba4553821b1d220f3c75089f91382212c564840914b2221c4398819118a23dc75882db142e382c6b4417f945e2ac47368aa7151228bc1bc884d0812102c4248e510c1a27e44e082e90e5a196418e831f042205fc3df8ecf1da72eec5604ecf914a22fc13383ab0166056a0bfc84d0812102c42489f91382061c0bc817f0f7e0eac3638267173e22fc5604659909a102420583cf0cb11cb63de89fb1306083419080d10f7e2ab437f89a30f061dec28487a70e5a01dc33385c29d8f08d412b465990922eec4c089f913821834560888715be22ac3df8aad0dfe1964762c79b0e69196632c8a889d831bfc3d387348cb311e4251865914f607442bc8eb380921352736cab106f239444c089f913823a4473683cf1d8938ae5f68aa887470e8c7154ea58dde1e243b04ea184361bb443387cb1d8d0e8e3328b4107463a4c1bc89f717dd3a4e1d18665107e0f2c41d8e910f5a19945a089ef17dd3a4610d8b349d1f086c38d43a38cca20fc41d8b41072e273c1b283f916ae2c0c2a0862f0746170a11bc007046e2a245178ab51d221a0c40885e71626040c4138e8f05d20e2473f8a589d233a845444e8f86d60ddc52c838b142d19664c089f90d8a1b242928063123e196211bc2371c552e2615d8b889d0b20441b48377104e17d45054365907e0d9441d4e7398c22a12715c96b13c62fba3d4ce450cd219ac3d4423785d2199411b883e8a9315a461843a3818a37ba11bc3cb1022179c65e882701a20da418f4007846e001c5238a39147a25644cc89d1148a28ec2a48a3f147228f451d86350b261a1c30b8615109a21241d187bd100a3a4c3ad8a408a9318d42c986870c2e21340aa8409074638aa130cc77146d001e11b8007153e09842a48a9c9aeb1ef45cd45499502289c5468d7515320de44f4897113622a8417485490d1e1a44739831f07962ccc7594e73951a1a443478a811aea2a642c989e912e2) (q (ReplayFast.packedGroup 6 0x35ee3248d7a9e73388466c499b804e001c4cd8d6b944e0684512499b804e001c6b5899b151a36961e882e919b218461d3861110992e5631f8cd893370f4459a821105d20c7c6d78e91151a27a44b889b1072e266c66c852d0c8a220c461892f172a3c6473b87969ad7009c0038d6b034225b44f28da49ad706846b54f37870e37d608a881906c135ae4f289ad12da37d25adced514fe068631c8cd8804f2d6c0138a31151606841b5837906ee296c559838b143106865ad802714622a8430680071ad606820d4c1a90172056a0d0ccd907a20ba418f80d11b5e2a2c7488aa91b2227f44c286330c9a170c43f84a3112e0e9c53e8f13016606a40d080e51e6b01240964d6b96b6009c55080071ad628c2799c2bd0566096a798c1af034a04b26e3c1ab1e2535ae1e88cd91b2220cc319864d07a22a2c7488aa905d227f44e28985166a36bc18f821110fe220c06888971186170c23c84a314fa2e540728f19009213442328d6a972b02cc05b83ab100a0ae4715402796b618340038027144e2a045ca8f3106d60de41bb8dc714a13cc64f4897105d20f4477fccd9106614b46d7891d02fa0e9a5caca81080e29445ca837906ee371e54e838b141d2e562038a5115022e544458a9c9acb0ba41e88cd9106614b46d78d85123b1954438891c972b0f444f4897105d233644198d81123f14b432a891f1ca2018a013cb5b000e009c5ca8a231aca371c4264e85803224926e3c3691b8e2dbc5164dc79c4e0dec6e38a009acb2134345868d1b2226544aa89cd07a23364419864d05d22cd41d2884b05263bfa5cace85172a0da41b5837906ee35944264f2f841602541274f238032253a6b2cb6f14ae371c50a4b959d0a2e5466c863305d20f446b28cbc9e43040c0964b95972a183466c86331e4236944be805b80b625725cac60d19b218cc790884d19b21a0c35d8da5172a3ac44a84e859e463a144d489e112d23644426868b0d1a33643268daf15be2b0442582e907a20aec1d24f2393c225a43068a8706f2369617483d119b236441d3884d0c9a1a34789402796b6001c2038027144628746d2888b14593a5e3268e969b4b18346d2836906f6101c2008a23143a28044ab8cd90c663c262f48f269b4b26544aa89cd0812102c17483d11e1233646c88833166a0c7c326829301a636944388c1f1106212445488bd125e21f40ad8797075608541334f09932a25544e683d119b236444198b350c9a0a4c71f402796b6001c0138f231e5e101c1bb8f089e5f3a140134e3f95be38fc5604f2d8e8a2cfa795c0d10b7d3ca63df8aaa9e47001c5ad802706f2101c52b840119b218cc1bb83791e460de45438377142a25fc1b48f27903204541b08bd306ba0c1418385bb08d601126e3c6831d61009e6e38407004e278444589d49e13179c7844e3f8d1632fc5cf864d1c7e1b22715c75904cd009e3068f26800300a4013800102553696204840708160ba434586bb11022b045ca88a911422b7c14483ab02b638ac6d24f2799b218cc1e882e916760c7c6fa80d1197a26a2758c8191d613c9608a814a9b8f33643198f211b8d3c8e54385e914293c8617483d113c23a444f68f1f813e029418f80d10b8611e42518f1d89aa27726e3c2e91676371c66c864d07a220cc6c88409081618341748f1d0076001401c8daf1e2604b444183ab0d76230c424875504cd3c763068df49da72b7c7694df599b219346c8840908160ba41e88b351b5e3c4c1088adf11060eac56088c30d16099c43e88489b8f33643268d911b8e26444a88409081637d278dc4a30b753c6659a8daf1e0f08445694df59b5e2b7c560868b1be9371e66c8633080e10041e883971e323c1c4d4899d1d220e1c2f48819022a26d41b08305060e371c2dd4f1992d2257474885e9070e206408a897506c22d0c78bc49d0b753c4e1748daf063e21c405988a902b53c1e66c8633080e0ba41e88f13081610246c88cd90c9a3c1c6fa8f159b5e2b7a789ca4d0bd23c466b285be9e1f0024006859c9beb22b46fa8ac09e0f2064204840b0d061a2c7588ac1150e394456f4df5973e07443644b5b800e2d6c76a8aa096b7001c7838ed516b6213417483d1035a0e9a5adc96516b6289c4f48971136237d45a9888719b219443298daf183d2d6e51382e907a22a741bc8e91153220cc1d2884b0f0a1d5412f87bd16b61dec54d475d8eba099a786c0e106453ab640985f51d593c1e0038f071daa289c6fa82e907a23b446068a0e9e171e4c3c88ad29e133b445d58a049e0f3c1c76a8a269e0f1024205860d1daa26c44b889e9153a3bce1bc82e907a233644198e51166a08dc18f852d042203642d18c1f10fe21ac40288a3117a1bec0ad826707553b563248cd8997f1a2c65f417f910e3bcc5604007800e05fc76a4efd907e20f43dc8ae681af221c5608e5b1c7616ac2d484890902307c06b8c349df738ec2d44ed59daa291277bc8871582396c77b8e3b0b553bde06e80d51de7307c23f8c349dab274c4ad8bee97d323ec56041f38de61bc461a417f800e05fc54f81f3144d2d6e37f83a38f7e2a6a0f9c9eb12e62fb454c821b17d21ea43c28c61153505fe003817f074628bc55a81f316b6285a71dc5950b2e30d2715c0b9021538a637f873098df072c5f38a7a96db037c5b64b5b81be0ddc4c089f913820ba430682371b5e) (ReplayFast.packedGroup 6 0x3cae7958320850b07a414282669fcf07b41104fe581be04aa7f1cbab149d3f865d58a4c9fbf24743478e6a9fbb17bc7edcf5f14291d561d287551095247e66c83d1106614b41bc8d8108161024735868f1de6247a7ecc5ef142939e60f08e789faf190c3228e6a9cf30e1c73c4fd587a20ba47c0c31f01a23e027e9cf610b893f460f086e29f9f135c23584a89f9b196c2df4c699f9a31a45484fcd9c8a20fc32f896e9f9725dc7228aa29f9317b45d54fc7915a074a7e2cbfb0f460d4441d4faf8b263452722ce450cea3eba7e1c21b04b13f0605480ad06a21b925bcc7b716f13efe782821b13d93ef65058fbb83c20e1c2274d118346074a5fdcbfb0dfe1e8c01980350e69218e4318d109f7300c401a896b0cde1712431c0a9015a218c3744fb78cde16fa7dac88719ce22ac44f8f4f83a63d3a7d9c1e10bde324a7d8c6ef10093ebe7228da107ee32321b2c65f06c93e9e5fe801112de197c7d3862b03b205c27d6c66f107d3eae2918e6a9f53097412c82b105b53e9e32f86950dc53e96031890c9e1b0ba41e78f0c97f72ccc1fcc3f917f53e8e0ec84509f43120c31ec63d0b513e7e5cf855709a53e7606f85ac9f37196c78d4f998c9e3e5e1ea88349da70c147694f95982a3a5c60f4f93856a0afc12d4f91852620ca7c7c3d310653e3612d825905160b6a7c5c78f10650aee17783491c86165c05880b9057616aa7c4c5f31dd93e1e37c823b0e793e162368f838a6612a27c0cf8119b11b1e0e586c69f0318cc2df4f7f8dfa20127bec8050df621aa7bdcaed14b53de618f80d10b853dde3198f758bca16ea7b9c0b102113dc61068af29edf166437b88049edb23ac2454e2b8bca3c6a0fac1f51c553dae1e88f6985d23d7a6e3c88311860f441748dc69ebf0ddc6064dc79642371c7af4f67894617027b2cbc10b813d8e014802b06453d863198cd89ebf0eac10882669a9317d46a44f1586ee2ce478a4f5d9bde18ba7adcb47154d3d167a286269eb31e6c3974f578e6a3d564d187809ea70c147a8c70710193d3e0248be7025a034c0854f4d860a2bf27a5c6170a3e18727a4c7bf15593d1e02484d09e8b07043174f418d9214943624f3d80923822769c24906bd39fe0c680c501f539d6120825a9b030ba46c04b8985d20c7c1d383a501b206b45c44921910224843494e5b8f4621026c0c3cf1b010aee1d683a7050e0aec72d8ac09ad711c42b384c2985308441904b3985d20f3c614438b814a0284365402786f208da003c007004e291c1c58a3d14761a1c31c89d11332256441a83d51b8123361e9883305120e921d4c40b08122b021c5c027000e291c1c58a39075228f44668d6b19d62ce2704cb9f0ab2134a6b5c6330d061aec40885e7162632f4413810301a20da409a81291405270e1778e7e919b0e2c51c89d11332256441a883107a60f544e18ceb109a28cc2058409119a3b4a4e1c9c315922ce640885e7167228ca1d4c0271486001c523838b147227444cc8959147a286c6b583a9109a212460a840b08121ef46e0864d1c122b0456f83d310661e143c9878f051e0a4c51f8a411c161bfc3bd8a3713461d1c3984e099776291a6e0c84d0812102c41a88310d8232fc1e9852715c10ea650d860d13a226644ac868d0d163824319864d0c9e370442587cb1582229456f83d310660a241d283a905ee056a6e0c37d13a226644ac8407081228cc560881915be0f4c41987930f1e0a3c1498a3f1482382c37f8a370bca3702704c68b0d1a286c4e8899912b220d441883cb07a60f543c28e0910961ef43e58ac115be149c3c8878d0a5628fc52086ff0ef6268c39887471d6628da704c7850d161a344e8899912b20e5c2008407081228cc560881915be149c3c8878d0d9628fc52081cb0dfe114440682e105c60c14183827f15b224ea6b5ca0314860e2c51c895b1c1218cc6b58ceb109a28cc20083871e113826521838b147227444cc8959147a20d441883d307aa3824426840b08122d6a704ca031ad7286c3418eb11466389c31d438b94360e2c73a8371146628f46b58a431c123cf44264e759ad639d24e1c83510620f4c1ea89c29ceb39d45214d6b871628f450d837d1e8228f432489d113322564425884d0d1a20d441883d307aa35aa7a1c5310b213d06204840b0c9227444cc8959106a20c41e983d516b53cfe4e980170036006449d438b8716286a4e1ca3d10221a2c346878513a226644ac87bd0f962b0456f87910f1a28fc52087450dfe270c4064f3d947a1a2c3468649106220d41ea83d313a226644ac88cd1e772b7c4b28ac09e7308643c98b1a9ceb3b445014e09880e28cc1c484090816100432489d11332256441a883107960f4c1ea844f0396233456f8ac10d161b12466c7911e5a28fa1c5ca3d0c9227444cc8959106a20c465f83d307aa0e2c425884d0d1a38243e586491582221c77b8adf118a002400685270a560b6c36585b11bbe2332704c649106232fc41a83d307aa0e2c426868d109627444cc89591ad71f2c5adccbf110e38fc45585271ce90e2e32489d113322564205840915822b7c23f85270a561b042d488470ffe165c6ef873c804f001c013838b1c1233621c5c027000e35ac4cd837706f20dac1c58a51153a3b5c507438b93360ddc1b58027000e2d6c79c81a1149e0e2c5064f3993360de400380271e71))) (q (q (ReplayFast.packedGroup 6 0x359650a8a1118d30de47484bed87a20ddc2f18d649217101c200890b0bc62fb2485c6b70bc62a1c4b48e510bd62eda476c3770e160f441748e5119b220cc7b18b390a5a31a402488ed10923e7c17483d1063e034466c88330a5a18cc7b18e510b863c7c23c8e6b007e1342476c0491e7a1efc3cb892f11da242c2be849098d327744d28e6b1fbe2eea1b2c00704a60f44203840106ca33e427ec4fd18d23a4267cc2531ec20f441bb8cf91acb3a445414cf985d23c421b2c00704a6101c200836517da31a47ea4cb194ae3eec50a4c6986d20de422781e114292fb67de8a4c86cb094c1b28031006a3f4c4b54bd18b0e2f4259bc5dd0ada2f024c1c8630b1e1d1c27786e90ffa1fcc4c1856f03b20b84171801904590d960038863023e01441bb825307a2100417486b716423d8c6d7831f041a034459b8bb706ca16fc2e086710cda01dc171844d08a20e5436786db0ff220642eb856f17810d964318bbf0ce20d925dbc377150e27844d48a6f123e212466c8d651e7a3f5a59bc58f0e8e13bc5db89838ffa1fcc39882e10ade1bfc3ee4253800e042c12984071f9229623cac5f91755094e129879492df1bb44bb47958bda101c7dc87951fc10f3623c85ba84a717b4431840705d22eac4af8bef1c8a3f8c67a8a5482170ba4003810b04a60f2c1e68ab106f2178c5448c0d0bde285a1e6c3cb05d20f342f18fdd150d0f361e582e906f23a4418f83cd01be25bc2f78a1092df0f343d6837905d20f2c18f80d9004e0c741088b3b1ca2102420583f7107618cc32f8c85191a25144a6896f1cd21a3c0bf475b814a027c78e43cd87960de474883cd0bc62a0a1e6c9830cde19cc32f8c8512d62d5a129c4070816100417486b7079a27044fc898115621d6c1bc8e511672178c54480df0642084459b8bed130227e44e08bbb0f92155c3a085eb04a629ec26984d1173e3eaa1e6c3cd080e100441f86d90cbe3214319845105c632344af896f1f76164c608895297fb1e143ce8e72879b100441f866f0db2197c642896b08a20b8c646410b880e1004174800702160f344bf89f715622ff41e58b570ce6163437481e11fb52ff652b8fbb142a037c1bb8b511c622a921e6c40708020ba41cb8379079a0f2c6068bfd13f6296450b805383c20e1c22982a107fe06740cc86e9029e163c0294bfd85d20de41e58c0d1d22101c634886312ee28441fb8bfd03c23234637c58d0dd131a643182e906f20f2c6068407130619cc5fecb57005e00c44af895317f707841c3814e93071eb441d43cd86f2101c20082e9079a3a44606875b16a213f65298fbb14210f361bc84070816100417486b7079e0f3427e89c113f226043ad80df0642084459b863317da260c5dd4bed9cd60ea42948e3b0b592cde06f8eef0b5638ec7f649838d061b7c371858f18dd0d961b28bbe89fb260c27e436583be0d924c1c37905d2243e10d832102ee345227ec863073a0f341e784fd0d062d444ba89b512ee27b47e58bef17fa2ecc54788430b261a3c3198e6b09ea186a3a8c2e308a113f61ce8401107e18cc32f852f151e1eb427e452f8b26185a27ec96f1305042e085897f13ee2ac45ba8a8687f3030c07d410b800e0de408583f9151214bc74884fd150514be54483cf079a0e6c27e8a8312d6278c4b489a913c2211c5f78e4514fe2a143478ea51cd513f64b589e312d226a44f0840b17f62fb45428a7f0d1e39921fcc37907f23a444878aa7080e29644fc89c10d060de4204840b05d21adc18f80d11f9a2a543478881114222c475885c1142e128c59c8f4f14f50fe61bc8409080e102c20082e907960f3c1e684fd0a5e0fe410d83211e0a3eb43ad80d305d20c840688fcd152a1a3c1d481f310d10fe61e584fd06f21adc7d689f913f62a9c3ad811f00a215fc53d80491f3e220404388b11196074c16d812f0636382a085c10b129a02744fc8b7513c1042e1bc8401000e042c74887511512278c4b58a830f5a0fe44c1c843191a0b8c22886db19611d462038401000e0e5c3a8890f1306296459b8a1703c20e1c22982a107fe19c47934b3786f23a4455389fb13821024203840b0d6e047c028857f14f6012459c88491c123ed2487cfb90f2b218c5ba4751880e10043a88fad0eb729647dd8a168ea3047c1bc8e9105d20c7c42480d10f7a3eb44c189fb154e01442bf85bf0b8229ec338866d08f2012426a8bbf19f201da32bc2e30ff115fe2c78b3682170ba41e584fd021614be1bc8b3a89fb27047d689a886cb11443f786e88217042c424839d079a0f3c1bc82e906ca1f241d48e6b112a3d2c2cd859901ca30a461a448f84363caa1b2c10b10921efc204840b079a0f3c1e583791d92101c1b284c518d2375c52c8fb3142d0d961b28fe9091d042e1cd839d079a0f3c20582e902162eec1d48e6b1e961ffc2cd8599186a08446ef81f6821721241e683cf0796102420586b706ca1f241d48e6b10e6220447488fb121e244448688a11162195c0e98feb10920f341bc840708160ba435b810a891f123c4218e930f5a2a3a247ca95154e3e6c53d410b8642086c5f381290afe042c00580bd091e201427e87510eb614ba27ec79509fa14ba7f5c0d11fd50d9654489e312d629fc34a83649fdf0b6c12b4c6990c631a27f6c89d115a042c0e981289fd73fa47e6883f15293fa6337865b1529) (ReplayFast.packedGroup 6 0x261c01a80310b8618cc7f5866f12e6213436284010396374e22783e51aff001c4b14d779b86374c4048fe896b3370c4048b59130e35fc6e9885b10ba1f5c3ea87e31aee026a6e9c41b0842374a6bfcee9101600d4019873512ee004c00880151b8624ec414894f1afe3ed2774cb59130e004c00880151b8624ec40483cb107a263c1e88923083634b442d885d089e1f540dd809a98c3086c6304b59802a004c0088829129e370c49d8b591aff0de44ab4b598026004400a8dc312760b944058035006624945ac83cb063a086c4bb87350f0a1eb4419898e96b3004c00880151b8624ec5ac89251afe0b9422a81cb1dd224d406f8be7064224f410d874712ed3ba60098011002a370c49d8b59124a35fc2268455080221141728ff69aff0054009801105ca202c4a68945006a009401982d90fda1cd44bb821b063a0c8412e83cb01be03640708177107a263c73288051bf61bc40f98adb10ee307c02686511e052d660098011002a370c49d82e5101600c40178b5912ee249410d831d06420f2c06f89531ff20b6412b8ee903c235fa774c0150026004449288451276266c49183031dd13fe600a8013002224944228dc312760b94226845508023fde0f0899b12460c0c576895e9feb086c38b4ff3838605127f8cc0d12693fae01a8031002a004c00885c30cca19bc48d868712e5370e7f589871fe20054009801105f6257c6e183cb05fa258c1fa898f002a004c00888351a4e18cc0a88b410c5625ac31f891a9fe30bf44b182fb12be1a0c6754feb90123eee7f586b10d663eea7f5c80910ba21643eb87d5084a026a7f4c85b10ba1f5c3ea86b301353f6e1b88c5e905320a44ad8fdb1b860f2c7a7896b10120054009801107ea263c7f18fab12e53f8e2f68b9c9fb720a41c7895a9fb31bc43798ada9dd309044af4829901220a441180150022004c2fa8935104a3d3c4b5880b16b225dc1b480df1fb520a67ec8ee912ce004400980151052263c7a7896b090e3b7406f86ed0b6218cc7f0cca310753f7e2cb859515a13f7600a8013002231f44924ee98022004c00a88090be21d244138977124a086c1b48f4f12d60b947744b778482095a414c015002600444148b770e9624f25bbcf4f12d63f744bb8487002a004c0088b771dba037c4928d6d043620bc38d4b779fba25dc5bb8fb585ca3ed27eec74510513f663a289769fab216c35986b10846026a5bbcb7706d220244134f25806200bc7924b77802a004c00885f5126a0ddc4ab48299e9e25ac404880b002a004c0088b5912ee3f541b488290be217d42f68967126a25cc24380df16ed3f564058b5912ee3d3c4b588091fb217c44148fdb01be3f527edc2e5002a004c0088e3112493f664b38f4f12d620247ec80df12a617d41c988289fb3202c5ac89771e9e25ac2438b7316ee25ca7ebc607029d3f561c989529fa709044924fcb883621727dec2c115c13eee699809a9f6b00540098011193224927d6c48909022b4a7d5c64910693e6e2b4862e9ed700c401781d7022205127b1c01300220fd41f2830c9e9f179c67b4f4b89861782795c5e30b7d3c9e10e8c608f4b1e9c3d280769e3f03dc19c4f1d8e9613c2789c3fb07fa01da5c6c83d10761cc40ce8b8c9e23163c2774ef383220f1a764c21b14613a961e1829b079107be15b81ef04c936665c583c7059a366274ac7171d27200418e4e738a3a122a734c9eb0032005c4c64469900a185c30d84690eae1a3c2908e9495a308545684e6587ae38263c988329bf71bcc17588049b8f0e141af4d65807e35926d7c4590971359656f8b1699f3178c2dd4cb1900a0d241a386f7020a041c5624bed87a20c7a5dbc38d11212e060de811c962f155c0d98ac093070d2415e834a923f034c176831e91db16fc2e0819d170115fe70b8b1686cb1ca4395854484a7202c6fd4053893e3dd2013c25307a2001c029802706ca17bc6b2436587a20ba47af8bec804f009c1b28fd889fb006400d804286cb0f441748f5f0bc62a1a013c40908160d9401385ef0bc6282a1b2c3d110661e141748f631ca20de435b8c0d11da163c2fb87470fe627844d487bd123e2122029c007072e094c416836507a2101c200886309fa15fc634805314ad15fe27e8007072e094c416836510c60f44203840114a6014e2bf80531ac915fe27e82531ed633e227ec007072e094c416836510c6101c20084fd0afe295c0298a148aff094c6e3837909fa001c1cb8253105a0d9420384011b5e375c7ea857e829f07840a7457f949a282c1c381e108a6053c150819907fd13f612983d105d23d7c003825306ca13f42bf490b8d1e2eea2bfc863023e0144543857f080e295c40c890a89fb001c12986b709fa23b2485ccd90c6616fc2dd819901f6030c2ed85dd0d3a2f02476c8ed1ca225a45db44fd800e218c08f805107a2001c66c88330c661e144c1436584a6001c1b284fd1ed6101c2008cb10812102c013c90b0c0a009a485ccd90c7e0ba41e88f631322272477944fd86ca094c1e884070802001c4858f6b09f9242e1b284070802001c4858cb104a6371e704802786f20f44204840b05d239440138cd910663d8c18f863f0ca2168c2d388050eb63c4c6e38759075538261298daf800e218c2c783d119b220cc31987850dd20784028898292170d947b5825286cb094c003890b06c9)) (q (ReplayFast.packedGroup 6 0xc841cb88a31bf211a480cc0b302b111a61b78e65004a0b9c18e83d9129a20c43c8887f112e0c844a2846912e6406407280b113062d6a234c469203305dc6e1446992a6253401a8031002a004c0128011004603942fd80b708d2246c32d85bc9bf3254c1b7821b05ce0c741ec83cb0642399411e894d128a00c4017801500260094008882f1fea37e474786ef0de61bc40118529127e2b6c56f80b10692260c2008e3f15820f041e189730a8e09ec0f085fb013606f40a3501785ce251401288051bf61bc456d810501a6030280ac5ef12a53ff6207810706913f4e4b58011002a004c48d85930c6630422d2c0350062169246cc687109a185c2008151078520a606f894d004a30442d681890a520aee1ee887111b10ade4af8fd512c60adc4148fd312a6261c00a80130022253c4c78c5512760dbc7fe82bb12e607840098011002a315449d836f080e0bbc018802f0692040c2f781468577101c4a68945004a361c4258b5305753ff662a80071f73004400a8013004617ec7dc4fd3930e00440098015129e0dd420382ef1fa53fe67a780229053004c0088015056e263c62a895f1faa20a46bf496f90222032414c96305de20a440280130022005437a893f1f8a25ba7d3c393029d20a64148015002600442c9891b0bda1a547d34829802a004c00880230bf23ee215bc9631faa257c15b882912b63ff47fc897e9ffb257c7ea89871ffa101c1778015002600447e9cfd3068d20a635b898710520f4420382ef129a2514012883319b223344258ceb16a618446c0852d20272e2448e414f806200bc0a74829806200bc1b4836d06de254c7eb897e856f258c00a8013002225cc15b882912750ade7ea898712c6257c20382ef047a25344a28031004a00cc19d833d06d20f2c41a8f99119a0e946c48b53068e193460f82b7110d404619d84370679400622d84f89fab400480888151fa940468008cfaa01f20a44b9500d8c662d02805c2ef0695402643888d907b5401e2f085e5098540163578626a007037c5f64ff9847a00c40198ff8a003400440a8326a0031f5c3ea809a9fff0f941e04c55847a00c40198c549ffb08f41b4836f1ff7378c4ad4ff9871e0cea7fbc3df0781361e2058d86981b0dec6064ff1802a004c00886330cbe246c2c985aa9fd717cc2ed4829905233627f4c3d110653eee0178fb29f373e6c3154f638bca33da774c40d1b16212a632c27b0ef520a600a8013002218cc3248b410045169633285c2847b202411e8fbb130d0c9e2128c64847b08f400a80130022202c01a8033064e2d044b58829131e3d8c39a895712ee0da417285a5100a3bd477486530ca21bcc378836905ca25344a28025105e1e4c387870d183e0c742d68adb12b603541c689529deb370c41845a585ca25344a280251fd620c441a87930f223fa438985a50642256c17e82fb12c6257c1ea84071dea08e47124fe98ffe25344a280250b621c640c28fe89fd71ffc4a68945004a194432985a10e2a1c643c98fe9842631427dac5a110093d8e00a801300220b944a68945004a3d8c4bb879b12f6249462686f50f7e1cec11f823b100a212c4248e3b162d3d8e00a80130022263c1b4878510623ba44924f038e2216b2774c2e51bf2256c17e82fb12c618ec4af4df99d1e086c4cdc5a7064120a61938015002600445de883b12761e143d6879d12ee25ec6308924864f18cc00a801300220b944a6894500d60094037882912d6266c4bb8327131e19fc3408831106a0a543c88dc30d2a37e438985b1030a307c75a8213124937e6008801500261ffc11e836910120b9458e8177127a0c842c785eb12b61b9c2ed82fb071a07646014dc3900a1c342d44d7786421c4c2d84327802a004c008823d06d220a44b582e51aee20f41e583271ec624ec1c38ff09aef18cc00a80130022266c4bb82e50f0a1e744bd86ef100a164c48d865f12e600540098011197e0b944cd897712f61bbc40285950b2e30246f38717189216944ab894d128a0054009802500223fd4109821912b63bd461a838d120e24d45acc57b039e1b2a4cdc80b006a0054009801100661cd43c287ad1062263a414c633002a004c008823d05ca25344a280251052263c3328feb0cde246c426884912e60b044cd87851db21e744bd86ef0f8a201473b859b0d8a06945608c35124a084c38b499b802a004c008884506d220f46b0832712c6266c49d482999ee18cc00a80130022202c01a8033105a20c441a8785052a1cd44bb87870f2224fc5ac8d771092178c341880b006a00cc39a897719ee00540098011047a0da4404894d004a20a43e885e50bd21bb439e84c3126a1cec15e85e11aca040c0c08185025135de67b8633129a251401288470582178c4b986c5197e30540d28ae096b333dc42587bd0bc620a6405877b0ef200d4019873512ee33dc00a8013002220a44a7806d00de37e428785e50bd2259c2c889350ff20b64170892504fe382c17e821b127508f600a8013002220a44a7880b129a00d401880250066370c49d8b59004633dc2e186331aee261c774898f106220d466c8785052a0f2c1ec89230e6a0c0c4bb895f0f0e1e441b7893f15be08f420083b91a46212a11ec633129a251400a80130022113422782d90db224944b9821b197e362412b823d15813ba600980150022370c5ac80231aee) (ReplayFast.packedGroup 6 0x4c0088fdd00da08f465b83610206045449a860b0d6e3fe46cb89869ff308f401880331fda410a76cc2d31db13fb62a88977090e254c0368341129a009406f90270b6216b4094852d0ffe165c81e8183163a3fb410e8ade996f15444bb896712d6121c00a8013002201b40358401082a107420f842102e2026c4c3884d0d0632dc4c78c5512763fe448d862b0cbe25ec3054ff98b261a1c2d6897301be405265bc551002a004c0088cb716fa246c2c9863f0b5133de00a8013002201b46f1893b19ee178c4b98ff9080210542108963130e2134343891b0b4a403c4c74ff999ee178c00a801100263fe46f1806d047a01ac1b0811b0b96078c42e8ffb131e16940b989471afd3fee22783cb201a20d27fccffb00d9311662288349fbb259c00a801300223fe40098011002a378c49d855112ee121c7ee5047843638c44008b1c9ff717a47924fbb88fa1bc438c4941820625027b5c4b309a13d3e3c28afe92ff17e4413495b8dda1cf24a9c015002600444ad80231e9e253c1b48de312760dec4a985e900220054009895b00463d3c4a783691bc624ec1bd89531e4a01b24bdc97b12e5256e4ad897f1ed6261c036881306d23e9e11e842106be216c0098ffa9ed73dac4ad897f00da10544b188450026004400a83691bc624ec492837712a63e9c0034f6b8026004400a836912b625fc6f1893b00da204c11e8361124a0ddc08a89529bc708f46f1495b9f7625cc4ad895306d2411c4bdc06d1ed601ac00a8013002210042108415083a261c0b8809b109a212c343891b16fa1efc4bd504780da2064036823d1d45256e1b4823d00620054009801100660dec4ad8c55066a263c822c3cb1f553eee1b4823d00620054009801100663eec49a837b20870cec4ad4fbb9f7601b20a7c605029d410637b86f910d540fe31385710ef140f60d281a7109940ee06f9016a0730e1c81bc115170940d608a85ef173140c6168824a8aa315444bf8f2d00d93fee169824a9d8b08d41b34e5d85da2012612c24b06cd154600a8013002224947fd806d006a00cc818893b184a3e1c76286eb100e1bfc39d873d12f6154439b874712ce12cc25a8e5d0802108442589869cbb08d40098011002a40c449d806d047a25344a28035006200941af8367070e040c49a8049025604b406980df1bbe008c0e685c10bc625ca2a8c015002600443c287ad131e20c441983d10ebe0f5c1ec855108c23972762c015002600444929031127630947c3803500661cd43998ec50f0a1eb43a3897b131e259c37a883110660f4439d873d0ebe0f5c1ec84b3096a397628f8e5c984b01b43de8c251d8a25ec3df8c27130d30963de806d100e1bfc4bd87bf184a261a819c3cb07ca2cd44b1503180da08f4018803307020cea7fdc23d06d20de47fd502f8c6620c272ec94d128a009443f8c1f117a23e40f7876709f221ac1768e5ca05b0bcc2cb8804a0571bb438a454b8a9615f22a6c6cb0a9a15ea814c47b15a5409e2438c090ffe16b2762c03500663b12812c4810b51408e312877ea04318fc41a501f9732246a80bc5930c7e16aa7eac2e708022bb261cc2e718713ee62f485c09e0f09ec1e44edd8aae1cea76cc2cb0ef5359e13d878292bf085c78345bd806a00c42f185bc92af21345a9892087bb04a40e586e2856f121c7f0406d856e0044009801500da263c1ee897f1ac200cc6de893b12be00d401889571da224d42e0836d05ce08f400a8013002225ac06f88111046203438e89251c6225da4abcd610026004400a80331b7a24ec1738edd0bce0db44b589251c663b62036c013002200541ee897f1ff20f744bf895712ee01b44b9806f8e8a2dca036c0130022005415b83dd12fe359c4ab89770b3e20b47ea898700d601bc35b868110223ee4036893d0e922daa7dcc3dd12fe20447ea8987047a0054009806f00221a0c343891b0c4e133c315851517023c2e2b385e080db1924424884d0f7a1004262859f00da005401986c10aea1d143fd8b0f104a110c1708d5c9acf0f74768897e92af004c008801500660adc1ee897f1b7a24ec4af8d6712a618244b38f0b12ad3e9e3038fa69e17121c173894d128a00941b5821b163a38c474786f30de2038406c8f0a8c130e4c3048de78e9620aa6b3c95f0026004400a8033056e0f744bf8dbd1276255c58fc0df163d0f7615b823d006200cc1ee895b07be0cf265bc977002a004c008897b08d31e1c6f343dd92be3f544c382b7002a004c008892507ba11a44bb4b418f8a221a234c035002a004c00880330482313449f86ff1d890f761cb801500260044234898f07ca2d0446a821b06de0b9c190831d030a0f7414a8866968300440098015131e086c1b782e7129a25140128321203a2d044a98cb71fea1ffc37986f115b602cc06c80b100463ee44c185a512e6221c48d86871092155430e4cb78022004c00a8cb7131d2d061b782e704360c8418e8185203a228c4a68945002a004c012801101be034c01181590b4a405c48d87ff0b322d047fa871915b618cc33782950a5608e40fb8973197e2b7c1a382b9158111a610d836f05ce0e5c4a680251cca0c8418e83d920362b7c60f887f118e228c475901d08d2037c0698159202e1ffc38c845d0916382c6b382daa03b103c1a481b11099406e3c88e8f1bf314a4418446986de086c173831d07b2))))) (q (q (q (ReplayFast.packedGroup 6 0x33044eb4c2985d630a282ec62b1ca5416e2bd86c8a0b3189c729505781ee16fa82ac71910020c82694c0ab015234a2829c41520a20634565505187020ce27c1cabf1f05413e5248a6d11ea299a035c06b06c5413600f80fca09709f43c0503386760cdc0cc9032a0930bf419b904787ce0fa403b504385fe1c0c19d83370e621ccc0cc854120670aa403b50238c721a1c30c501f86120c2c4c95015900e1dea807c27b07820b543bd500d90120f0c1e4819d053601da7fdc7030e693fe62f385ba9fe3150c0ce807693cf16644f34fed8d0e340c2d48489090e14bc4268cbf0d8206ac16087aa9fbf3f7c33a8c8d17663f8e1f6883c9c5f187430a81ab02fa38ba7efc83f10760fbc5d94fd38b1e17dc36f4c438f22310a0eacfa7089e075403b4fa785c6113246dc3d107ae104446d8c1e9ed73a5c36086c50aee06045704f6393ae006400b801b13253c964088fe29e27196c7954f098b1e1ba238dc02d00561c6a77ed02d05e221aa76cc06312621e5a748c70f1d25395607880f902e539164e580190036005c49a4e1b89c22fda70cc3cb07ca276c59a857f8436273a008c0110afd38160088f1289fb004427e4b7980222de23d2c0110f4936860088da09c03004472a4b8d80222e32476c01111d937fe0088efc9bef004478447a980221ea232cc0110cb1378e0088e049ba700447004da380223862048c011012135fe0088dfe811f004404740438022010a049c0110125011600880449a4300446fb40478022011a67bc0111c352e5e0088b96997700446904bbf80222efa646c01119192b8e0088ae2996f00446d14c4b8022312a602c01118091eee00887ba976700445d94b7580222dd25abc01116ad2fbe0088bee95cf00445734b1180222c4203bc01100ed31560ce8191078930962a084a895a311e481549878a66144a4bdc011122e2dd24bbc18f02e125ce337883a92d71ef45644967853209fa4a6c3f5129a258e3da883c929b0fd44a6883e92a7064c228494d8022245c5f7891b07ea34840118593107a1e745d987ad127e066c495822f0dde0cf41728804928b065c0f14829832205ca2dec36f19751696117833c8b070044722455189121204568423d8dda0cd411e83dd0aa108f658d8997047915466ef8ac104ae0a3c56f43dd847e3c0439e4335843208f61098ad280db0044022804305ca0b9c17489931246205c574402f8e9600ba035d03106c100d606f904680670124759854b09a100be3018822804b121c7a3401580923daa009c645106900462a889770dda00bc4a9806d047a01ac00a801300220e241c08387127624d44928ff50066009448d80351246105419a8173128e0f0c4c783cb106a18cc6e4863f0b7a008a19ac06d103208f400980950236309201ac987121600540098011124a24ec013803501371a444264025802a004c008802f00da0e0449d8387126a15444bb892504361bb44a98ff5066a009400a80130022263c2d2896b01be0c84192880305d220a2012c011002a004c4a9802f00da0e0449d89250aa225dc3768ff50f0a08f44df8787124624fc20a802504f61f4c04d9023079100960368011002a004c0178381127624942a8897712a626fc4918415103208f4125802502360d9a04dc06d082a20641c4855104f61f4c17082d70fea1fe41aa84d90e9900960368011002a004c0178381127624942a889770712254c4df8923082a1bb47fa8033130e0e1c49a8819047a092c04d83670a8e040c012903d025204b406f804900463d8c49e403380da108440c855112ee005400980110066263c3c3893f0f9e216a012c55112ee005400980110dda24ec4928ff5043601b41a0894d128a00d419a80250e7a212c11f889a866b15444bb80150026004414a8e65064a263c06f8334804b25344a287cb158224443df855112ee086c5a3852b004a3a843cc82b587b2036c1924035908a00540098011129e15444bb8925127625344a28025004e2ce47288ea1109500be0368819005d00ce2a889770436219c3c29033107900be036802f1f4e261a017c01500260044492802f0066254c2a8897700da08f43768de3127626fc7fa89230f0a10541af8235049600d416982c512e6163c3fc414f9db2092a01ac55112ee2534012821b203639946c882571106232c16d82b50566212a017c01500260044017898e8063350c227402f9ff2261c62a806d029e00bc0188035082a35fa01ac06b03c63fe462a8dd2806301b411e841f02360d82017c953029e15444bb80130022005462a893b00da00bc20f81d9089e0f2c1f289631d222492017c0330bd600540088013126a315449d803312a601b411e8031005e00d41b081031f6e25ac06f8ff107b900d60098011002a315449d806d083a026c2c186df0cde197c7e9402f8d06320c036823d006a00bc1b0835f0ba61a74274809b0daa0b14229414f8066053c036823d12f63a8a19ac5a5004500ce4b38cf712d60054009801100da08f40188033196e3c9449a8ff9130e0cd482189730aa225dc24380150026004406f8fed0b5a040c2c9901e866b15444bb8487129a251400a8013004a004419a898f18aa24ec06f90270b6216b4296864b0ffe3f7c58e4ff99f4e01b219ac55112ee08f40188015002600440198649208a35b419a80df12753f762108d96996f259c67b896b002a) (q (ReplayFast.packedGroup 6 0x100456589daa0ef420462b89fa993b1ef464e502382a20cac4f5808b01120234279902320ee394a841c32b210227ec4f5864918ad42061a88bbc98a70d446294c1997b230644f1870b06a201940348811197a179c7fc8ed1173a12a4719c01f01f5345e5d58ed10239306660c808b0112023468b8369071e0e241c98f3f13ae273c4e582e71c65345e05580a91a2e114a60cc6ed015a02ac3de87f90ff61e143a58c18a0ff0adc406507d865627ac0458089011a1a0c3438e5320ee18aa83dc52d0a4e1b2a83cc22f066d41de288906e9b8f0bec6e350758f0e1bbc61e87170796083419b50738c72304a838c1f9045d41be044806520de007413e8170a0df022c033891702de09fa836c78515e941ae40c8d2490c700740b8432b8656278c2f1886286570cac2f78862a04f194c41a4fe18ca2120c2d44e4186c239041ae4fc19dea12327dec4011a193676206884a990b037c1924c6384520cf2195c32b13952b5e15b862b101a0bf4698432b86a20cac4fd898b015a02a404e808b0112252c04688630dca3f042f586830d2a27fc4ef8e530c7e164c2d580dd0b524084418852f0c2a21244268483052a06ac2aa8fbc8dc31444313432b8dc21e14195886315ae27bc2f785e30bd6272c4f189df204e037c61dcbbd13a52b5e3d686e1865620ea2bfc6f50ec10cbe34a86e08657197c64242b795ae27bc15b857f13f60d4463142b7856e218c4f542b795ae27bc19589e30afe27ec1a886eb065e0adc4ef47718676030c625432f8afe27ec1a8883b0dd62b5c195806920c602b405384e909621cfc39d87710ba611cc2bf89fb015230ec4e5814d028e3674195857f13f60d44032801d01fe0cbc41f4c3b95ae27bc19589e30f0a2c6c0f386eb0e2a1204244808b011202347f0870713e61efc4ff89cf0d5208647298c3b200f164c7454fe195ae15fc4fd8d9d8f3a1c223b8c57f13f6201c37585d709621cec3b8879d1b3938660e686c49b3b1ef44f987bf19f627fa6afc473098534661b4834a98c720ec3c2879d18c50cae195847915ae27bc2bf89fb06a21bac7f04c178f0a20ea195c57f13f62b5c1a885c313de16ec19587070e0a245c07589cb182e27dc046808b011203c479f837b1c3220fa664c79d10752b5e2bf89fb15ae02b405587ad0ff92b5e38e877186a215fc41d89fa8aff0d442bf476b82de0f1a2bfc57f0ed6278c2dd8cc915ae27bc23784790ee2201c37587150f0e27cc38389170186176a56bc5bb08de201c0468f1b0986175a3b5c77101a233240458089011a01a43b586ff0e021454313906a8ed7332405480ad0afe1b844f586490ee203442d58771199202a4056857f0dc227ac324859f13de022c044808d0b2620c472987870c5627cc3b58d5e8ee3201c664857f0bae11cc2ed8d19139602a405686e113d616fc4f18649011602240468ad7122e03243158e530b261dc44188c1113de1e1c4e9876b13e5346666480a9015a15fc37089eb0b7e278c3248807014e051c08785d708e6245c56bc7030e0e2b5c4f74725912e038a2bfc0890116023466480690afe1bfc38085150c4e394c381891700ce0a044058807200e272c3b889e30bc617944f584c30c72178441a80c301920f2c2e183c70e4a276c19e8cd91e7d1dc62c9863f10161bac05680ab0b56034406f89d30b524084418852b07960a543c2833d0e421fdc4e787bd1f0e1cec22c8c3a8aff33240458089011a34643838705122e36741b487711e7e15fc4f190071396037c80b8e5315e2276c5f6c2e917d9401e40385f3021e3d2a7d2c791106104060a181008aff023404580890ee23cfc68c87070afe1c1448b8cc90b86030c3828807200d15fe4f786eb08f215fc38c47719a321c14383891700d241b43b585c30bca417a3b5c7050e0e245c8368cc9101602b4055808b0112019c04689e3045e0cf41e590211ca6189c3b587710ff136763828707122e3e946ce506d9992022c044808d01a20314078862b13c641ae80b8e529f4b3324405808b011202344dd89b713c60344062901720b936764f78c1713ee1c143838917015e1d3c40588070dd6022c044808d1e7e3e943c88793139e092c1bc89bf04361c641ee84791b3a41a422c84810e7e278c12085c313ae030c1b150699296027443f898b20d208ec4354d9d87b236741925069931602744a5887f183e21ac45e82eb20cf09a40fb5065823217827d2c867139d34664f786eb13e6145c683c7870e2d332666489ff1a0e27bc34180ad015621244268bbb0f7a1efc4f987f90802202c375898b013a252c3c2876d106220cc38a8717079606241488529078239ac4ed4d0793fe1a0c42486ff1a313326664878518f620c2664cc7b015a02ac05487f910ae3322653cfa50af531ee0458089011a1aa434f8e530c7227aa60bcc7b182e419262ec63f1061305e60b89ef0e8a31743c28d0713f631ec2f38c3f13c5317605680ab0ff9305e63d85e718f6278c62e8c7b0dd6305c28b8b1c982f1bac05680ab182e329a832c5ed13d5305e63d83510f7a1f3c3b889ff0bda27ac60b8848a0c711bc256506182de18ba63dc80710461d144f788071046209c1a886eb00d21d2c4e789df20be16ec4f184870e32086c63d4cd5815a02ac3c2878719a9417e23784a8983702ac0548c1a984b11bc6124fc18d3e3f02660c2e705d2) (ReplayFast.packedGroup 6 0x262c05680ab01520274045894b18321e140fe8c2b0ff21ef466987cf13e6273c3c7878d1f0e1cec8348d910966090460f8adb13ae108483f84511836272a196c0d3064107f619589eb13fe30643c2830f00ce031c4f782b7015a02ac054808b0112023400389db03fa1ef442588491a06315c3fe835108021a0c72986490e561f74228862b13c641ac5808627204605bc24e824f0416245a0fec30f13ee27fc19589eb000e276c4e7837918321e144168067098a031c4f782b7011a01a41a881fd0f7e27cc3bd8779157e408c13e84a70a26245c63d8e090c56133c835884d0baa275c06782e71b1241dc068882f063d07f660c8785065627ac15b808b011202344248d030d06394c3138c3120fa1dea033c2b7018e27bc0338e6d0e5d019e06389ef056e1d144fb89cf1cda019c1b4837906fa0dcc4e989cb13ae0bec40c811521061cd40fc806a80cf39b406389ef139e0d4415b808b03fa274c39a820d0452092c7b8908313ae090412c832d102a27fc0338801068e100420389db071a34a2033cc4d13e6031c4f782b70e6a08a419589eb0116019c39e873f0f7a132c3bd877904fe41f43608c7913f60fac72d432d856e0cb40818bf106950cb606389ef056e39b439a80a9014e203419683290289420e17d8819022a0e0c1b14f71818e27bc15b8e6d0e6a08344e5804904b209044eb8819056e33ba0fece6d1ee207f44eb507f903204541c38e4083fb0c3c06389ef056e1cd40fe881920fd420600e80fa9ee3031c4f78e6d06a20adc173908113c61cd47b885c2a103031c4f78745139e0904173834b068e06bc2008351065627ac83789fb0c9241dc40a906910b541de19589eb13f630642008341061e262c054809d129627fc2068d91106a0f2c14a844f16b6047c1ca506f907639b606389ef0f0a1eb473650698f7a334c39e505d85f6312c3b8801d00d539b660c89fa9afb007c0b84c418e8a2cc260ccc191882278a63dc32b13d6022c044808d0d061a1c1a8905c9833273c19589eb013a252c60c89f71afa275c120837318f641a439f8741106620c44008d310c9a193c1a5834715be06bc736881513fd41a619589eb1afa275c1b98241131602744a5881513fe20c46c488330c9a193c6988adf1cda2124425840d162d39b64c5809d0f961f245604d3185220a3412b4c7b983227dc19589eb139e35f44eb837304820adc0458089011a20cc418880d0c6618e41728e53068e100469889f30dea313439e89ff0f7a31ec4304d31856e20346988e09818e27bc15b806706160c2417e8917045a39b26bec819056e20340458089011a0c0c17d89db1fd23cfa698c9db1a620f443178d7d13a530662f380c713de1d1406389ef015a02ac045808d15ca1ff43fd879b0fb9305e3a28e80981f203c72f40c7818e27fc60c880f181e272c72f8c169bd710841af4d4183f608ba66ac3eb1081327608a8bb098f30cac4f586330c92278c07b85c2987709f43bd4c1993ee303c4e580ab015230ec4fd8c1918f20e346a0845498f3031c4ff808d0116022479f8c2b13f6273c60c80c713fe26fc63c4c3b93ee0d4441d883f0f0a0f2c4e78c3b018e27fc615821b1d2930660638cd513fd303e60c89fb018e27fc0458089011a33546078c9d1e7d306e1e5891e981f1bb460c89fb018e27fc66a871508f2305c6f589f7181e306a6f5c3511ff1306e60c89fb018e27fc60d89db19aa02ac05488330796115422883810802273c62f89d698370f7c60d4d7d856e144468e4d1b8f9e330620d885a993b3fa463ccc9d1065306660b86ed018e27fc385835118f220ec3c2871508f2306260bc3511982305c4e78867187533064fd89e3018e27fc66a8c418656310264ec9db0796306a64ac01d03f2312a649cd7d0b51323e01084ac98a70b9c1a54c198b7637ac2e143cd820e04b2063c08d011602241e68f3f0656211400389db139e219c3c280c713f60d445d0c3e51081031e5d0808d011602241e68f3f139e219c10d8b470a561bb406389cb065627ac4c5809d129636447328dfb100a307c03182ed15b6243422c8fbb0e761f24750857b039a1a343644ba1811a022c04483cd1e7e273c433821b183227dc5a3852b018e272c1bd86ed07ba0cac42280071006117418e832107960a5406d80d320d2314c3c389fa891f1a2c5dd41f38f96212c15e895a818f02340458089079a3cfc2478c8f13c6047c60c89f7065627ac4c5809d1296031c4eb836f1b12273c10d832101c203640bb880503e62274456810903a2260c5d08ac0818f278c1e6832b13d602a40538065070e325408a8819028a17cc06880ff13be031c24383610b621004324884b1a3627ea647c2e519820b9c79b89d6891f17a4046808b01120f3479f8c1913ee02a405383511926323c4eb82e7091e273a1e6c2b7079a275c610c2fb15a32064406451787a638221e6cad1210227ec4f987870dde420c4f190770c661c5c38a851707992b465688c9d139d2b4619589eb2106278c044808b011a42044fd90770c72394c31982b700ca42143c28c210f0618bc313906f003e05c417e880d0b922b442dd4c21865627ac84089fb0f0a20cc1e58d890112022c04690770c72394c327864d0a221dbc1ac90870802101c6105087931602744a5884b16a62c6c3e5829115c1421615b87790ef6408c83e884d19d6))) (q (q (ReplayFast.packedGroup 6 0xcea87ec5e920ad055e07b8fb882a7054c0ab50fb860a023a87cc11521ef0e1c1ae50f58bca39b2219c4310866006a879c5c11b9e03ea878c11b083e0d9a877c415078543b616387f8a1d7005c00d8942a1d3107c06382fb0702107427e8362a1cf22d443f50e58a224162871c19b01f9152e268854b09a9438603b84a50b75437e62580fd00e208ba86ec37d009204aa86dc37d1a1d43662fd906f0b7d435e114833aa1ab375c0a65033845640cc39a50d3897e17627dbc69b1f6d434618082ff12850a8e2a182a308a211340cb839300ee0a741e283c11a8606d4185865f02e50a8e2a182a300ee064462a83c305860c243ce8280a19f1dfc3bc820904fd2d063e38b40a19b34b442d87d509f9432641c90c8a19703cc19c50c9867203cc5d945df8c0a0bec40c9083022a3a8c61985df018d431e31f861aa18b0fcc1f88076a18708d4120908314a5430665e8ff90332150403b50bf8c56189c0b3850900ed42e640885e70bad42d660290b5217142f62fe90bb8e962b9285cc83d107619dc7024967871e259a85bc671196d42d63d98e0484f309e400c50b3882e0062858c68318cd42be1f183e100ed0fbe1f783ed00ed395672a833ca15b10541af50ab84e20f02811c3bd204542a63e887d3002d07560ea87050e0e24920eac7790f020b3c3e88e8480cb01940ea4ff180ca3fc2806c065201940ce0329032a09301948244fdf80ca3f7a821c0652085160e0328582802301940084e0580ca38125bcc06516f11e9603287a49b4301946d04e0180ca38025c6c065171923b603288ec9bff01946ff4de380ca378a6e9c0651ba5368e0328da29aff01946bf401980ca006200bc065002d006e032801a9c3f019470f4cbb80ca32ea5dfc065177d32360328c8c95c701945714cb780ca32da5f9c06517e530160328c048f7701943dd4bb380ca2eca5bac06516e92d5e0328b5697df01945f74ae780ca2b9a58cc06516312c460328b1080a301940284b0980ca2c2203bc06500ed429e14a900890530f1c1e081bf105142962ca85971589428e295887ea143087458d82950639427e03286670cc601da683c6ef1a0d42763808703129d426e0328e05107a0a9c19e4f2380ca006c7915099989e20041a550978482294284ac8071e35411e0329046a12701940088f1ea12303cc1c68dd8a11f19246094e8580ca006c742508d8ad6422e3188b4d0c4e42260c88c18a10f030c08e4da9838e36a23bec4910efa1b22842c4b50aee134a83ec21b0e3141de2df85c30bee12a2837c0650cda19c403b50698cc618ba82cc7810ef20b3c13f504b80ca006400b801b124540d63bc877f0e0e408e166827e8f5301943d4501980ca1eb469a8b8c9e3701942518f1b0e5e1ccc6e78543054e01da801c80f104d3fb6010850d05013ede032850900ee19840b0862a9ee304641b34f2786160c2449d4f1d8c6a164c7f64c19837a306277ec18515bd3b362008b8e9ce7059c1e34e6d897e175a704c2410486087a6fec1e10dcd37ae30d8615035a40626efc2e308a9373603287f50fe60b8c2c68c8d16ae210a08bc117011d36760e180ce9a53157c7a1434f880e0bbc1a74d1d800e28d2689c0650daa077c65b87f89a0b17c46b54cf78962316a678c5ed0bad334e15283c0998b291c63dc7bf148131e6032874b0b1e180c6f386df0726014478e84ef08d62fd262bca3505de28ca615c5350a293096532821b143d306e0388680983303240b844fd80ca005c27e4bf19af62a0431f8a8c95ab165410a8ad4974b301c3188627032214fc3404b81838a2b5a3ecc6b10fb221623edc7db10b52c5e03280190036005c4c74ad785a602b24ffc11b0bb502b603280ac82170c3c0854027861e009a4f1c30f13c527ee3c58f2693ef201c67b49cb860e272a4f9c065031a01da085c845021527be4008efc91b70f6446d433580560cd22a8c02b0aa127ae0158ecc93c7211400349df807a377a4edc2e92005275e0508cf093a715c46fe49cf807e2c5a4e5c8191b9925fe383904a92cf203c4bf4917903240d232cc5e31f6d0d6622d8e7283eb0a240fa4255859609521a8c72318490cae0fd8966856f03245c040c780ca2e92056c0190cb102ae116873480cb019405680ab1cda1ff2032c06513be031c3a389ee83fb0e046f540a9880e389204ec11900d502360688338811700741148c4a81131ffc64d406992222b02033c309101901967368065018e34144f7406580ce031c4f782b703fa274c04e8065093a0d646354065865627ac48b89fb013a019c23c84c501160224032808d00d2278c25386810c9211b42d485931ca61aa4313409d9cda07f44e98b2313fe0cac4f580670116022404689fb013a27cc61883510f7e2124341868720b1029e7cc8e6a813b27fc4e7835103fa274c03380a7013a21243de80a8931720d436282950d7340f47b540a9856e2afc8428d131a39027619589eb173e3064293874f018e0adc4c5809d0116022404686830d1a1a1c35c8e53106a189c14a8ad720fa1e5c40c877b1252275c3de8d9d110d029e19589eb03fa274c0338479098a02a4053808b0112023403484cd1d6612d44e5838d1296394c4ed86830c4e11b466284a693b70cac4f5898b013a21243648c150f9640f4678494b8d0e18e436041fd83fa27ec48bc35120dd07f64fb832b13d6) (ReplayFast.packedGroup 6 0x21948d791410d2a461a8d7c33f22ee18ba827d04f143d46a640c91a8a35b1c7c06651a9a342466c1ad91a92357107434a86a721d6006c00b904b21d2278c49d51a9959a1c7c1ad80cca34f14cc23684a6a34b306431651a1959a0d6c38f88152341468e862833ca3431aa4066519f855601da8cec00112a1466e04b8c311ba946660038a6c967b2cf44b040cd901a18ac31380cd23252b361ad840122f62b34888816f2326189c20b841b232b1a0c3539194a32f1efc4285195909a43aa8c9cc3108da024a566c83b1599458e2009162a3230bec19d518f984a28d28b5c5e3231544a652d836f148d449e1c089b6959b45ac566840108f244a4893518d8d4e206400d80171a412af655e85e0a31720642ed85d709fa046426080468da31b443fc5189a2ee44428b9c00714ce29945358a1f146a31863c38c60a2d72b3488881bf22ee45ac35684230036005c8b98170a30f137c29c8590a2d72b34893d111037e45dc313853308da45aa566d12717422b328c2c2310555458e23c91429a4b204c6924acd86b6458c566840108f244a46038626a30711a44c74acd980e375423c8acd0036005c8c0cb1708d324fc234892aa2c7105c893d163224d45fe17d8bd4a24f301c6ea917f224e37128bfcc070c5d371600d80171b8a12b28bbc0c522b1458e16382d521661fe28a5caa9151629f455a8df115fd42ce26f8539095d219616382d5218a14e43fc435b90ca0d6c8bd90b298070894155486586b6300c8bd8019058e0b3416a91770e061cac3bd916318624444313914b031e062c43280c700320b34381820b060a0bfc17284010d521a0c8b4517d8f7e2b228bdc1c722f306fc3155163803a458c8885177a2ee1c1c8b65177812a300c010801d222205c48ac917380e645ae8ab84a898070d6c0108c0322d61c0c3959173003205b40e3862d186214248bac747094d45ce18482d122e309dc105516b98060d6c6038627038e42ca427ce710e3239bc42751659552448c5574c0380420074601871f095a301c0398f5d0c4d300e1ad916509ae1384601872b0e9245ac618916d0032071c8b6801922df070c2ec516d85aa0b343bd516b8802189c34181c70032031c166820b05ca0bfc182842322d321347bdca311566291c1bc8f7b1461300e01084ad180e37540398c02a2cf44f455951658042129c03985332297300c6eac1c7037e18b2601c01d1ba90d6e1ad914b1806138404b801d1f36458e8ac85bea27f278c5358a1f14ca44fc5335161860a453c07c915f844a01da8acc18d02e1300e1ad8c0322b2025c04c84350e060c14568515d8ad61fe28adc00714d5456604b835b00420074254807302e23e6a601d14b06b6025c00e86ad0c4e3e6c280856702e20634601915789c216fa5e5c2e91795300e01084a90e06300c2df5155901a082c40b824e98072d3463585e9060a300a8a5c35b0132025c010914b0a02159c2b484a709c233f475784348297052c0a6819301fd454e84b8a26a2a33134542514b86b6025c04c8acd086a1a9c8a5514fa18a45361c08336a297025c314c021003a2064314817100e6129c8a4c4e109ae175a892d125150544a6341914286b702641848f9b077a44a4381872b06b5451e73891458e3237a4520821b145544a67cd83b11082100423c841b22521a0c2b4897f2287213489d5141887a1fe289bc38d1e3d44a68948f9b0762106c1de80210c4e14042b3850f0952138489b513f8f0e3fd289bc021095221041848479226d44f67318aaaa27737b455a51379ce2026404b801d080243d42ec85bf100e206408e824f01ee082c898820d226d44e6737884aa26f39c442587191cdd44a63539128a2572ad4545912b154144a689480210e8e129c299872b0e060c2404c862d077a082c20a824ea26744cc5235131a2622ad289ac719155144ce518907d155144c65188aa91be23fd4523512f867a2edc07e512d954e28bc63e8a449ce31bb4738435b8416093c1ad880ca25719242d45129980e449e3538626a24b192454c51238dde1c6273ec2e715d932c632d8fd28d7b32c4402840d1cf911fe039801b002e064435e847f201a248a23fc47f0c66005c00d80ad09fa1af466c835d070224ea23fc19b033a005c00d8f6308fe448c49182ef124a2bb4203881521d51af60ce819b0c66005c00d88090d7a0d4c19c8f3f19b2105449146bd8336067423f801b002e3d8c891840112460bbc5768e8488ff0644039900d08fe106c875447f80e220240ce8191078e0a04039900d080218cc00b801b100e20c4425884d0f0a1ef434187790a2611fc330898c88ff3d8c038817500e6006c00b8037122a23941cb81670c5618cc5738667201a066c0ce8b1700461004426868b0d1a448c4258c3f106a0a543e58ac10d7a2b7c1ed847f05ce3bbc5628346a24720241b4836f067224ea890c275100e01cc88fc0770a1235fa739c2fd0ef61e7c65b90471ce54476039807507fd446e2018405158144662ee85db0ada357a88bc1cd0d8a44560d8812c8f8708fc3e1873ca22708ec7f750eb803243aa56ac41d08a5258e58e8eef0b622b542d443fb87f6258a888cf9b186218ba887d0d1067944367cd862f1862170a885c7d10fa613f2884c49309d614c423b510780ee431486551058a7e43125ebc58f17ad440e5e085d6a2030bdc40250ff9016)) (q (ReplayFast.packedGroup 6 0x44f48e8ce272397212c63d8e63228f28ac73e8a549ef7296c52382e71ef536e61ad8e1b0cca10cc84f85b910ae032c29f840108f23f3c20b8419082a0f8417191cb225a451c13a8db92309451e7389131228e44e28e5d09f07c20bf481a913705320f1c31091bf856e17628c6c309046145be3548cfca06b0bf481a4e1b86b636ee8de8bf493a7070c27e4853872a1152219c41b01950ebe1dc83af05550d4e35491ca81970d6c219871f10a645b406580211b76274c0e3801a81970d6c42b80cb10a610cc38f916d237e196c84f8353038e10d46dc918c90af16cc70d43538196214c219871f22da1cac1ad8857094616e42d9909f06a645ec21a81c3098617621a9d16d06a610040038a6d10961ef420f872d23150d4e67783532321215e5fb8e1b09ae3abc8b784348197214c219871f06b6032c30f88570ef1473e5348cd9148547361b98aec8197214c219871f22da0d6c40a880d1b76472c2d9909f0bb6070c0658db9008536ee00f85111b75472e5fb8e1b09ae33f28d4c6970d9a43b400d4853a352214c0e386a70d2a006c8c390eca393198403b51a9a3920d6c8df865b0b7210cc429872b0a7e071c20091c3235232cc80882ff012210d28e4c6a910a546a68d4841d238f1a9c00c4d1f90120bfc1808d2090a70d6c68f8852a38b2a147318a8aa38328cc63d8ac8a36f066c0ce833ca2f7025c8bd4853a3820d6c8df85b90866196c395853f0802470c659901110a60bfc8db51c3800e299c7318a6ca3830d6c219871f237e213c2d98667094633f46b58c6b1a5e18c28dfc43306b646f63a38bf6a37710fc373514f85f6453a8dcc383232146de8c98630a36b15c400d4db984e600643838db8a367001c532918f168d46c617d9126a2c729ac52c8c5f145d10ce1ad853f1f9e10cc40a86a90bae13848b1443388660d6c29f8fcf2362071c30f86a7171e10d400d84fd103212b459484a8a36310cc1ad853f1f9e458c27085d71d5e176440381c3235f45b421a51638a7e12bc7c286670b664592432d0c5067110ce8d7868310ca0d6c219866522c543b616a90eca35f0d6c29f8fcf0866199c2d9886522ca3abc2ec8c31038645ee04c8434a2cb176460c863090cb0d6c21986650cb611e443286ad230e1ab442b81c721da11a658b801b0032005c234486586b6219468fc01f08da36ea432c43306b6427c29f84a909be108c68f88649bab0c1418380929a3f1f5432b4865909e30c400b8dba909f025c0df8c310c6110ce1ad853f08f2301c8598bf520c6007c42988650c6210cc0e38ae7109e006c42ac5710cad213e5738683058e0b342008b570556083442791648867008400f88550d5a10cc41e8e051a3d21961ad8bf5180e11e44328f831ba9450e353801a9f071a0c20091429bab0d6c6038bf5003e36ee429863090cb007c4298631038e1ab4211801a90a706440df817086b710041ad88651b76375438f872b22da3e0c24e917b10a646cc8d78093236146ce85f862b04ea0ec43bd919b8fce0aaa429c85310ae21543bd83b91019214e85f862b04ea0eec3bd8853099d3e0e4328dd50e3e45b46dd835b08023e0c8cd81c7235e46cc24b8acca367466c0e38dbb10ca375438f916d1f060d6c20091a72365466e6ea86270e8e469a81ad047067937567c18dd522f636ec81a919b235e21941ad8401236a125456651b5a2f610047c291b3a2f215c400d91b0a337105c6dd50359baa45ec6dd886506b611e43708af1217e189c048892b012601d413a8f8509c2137c7c1919b0ef61bac81a519b9f7a250a7c1c41b1b7537566dd886506b610046038dd520c2189c7c1917910ae15c400d8acca2f31dfc1de862e9f070b5455f80909b773e0c8bc849d06b645ec432871f22da1cac2528dbb13a610048cd91b1802e2b328cdd17922f621947c1871f06b61cac24e84a50d5236ee8b684010c56189c6dd815102e2143c491818f1082263c8cd843500222f2c79f519b9b76010c0238b4ca2f321947c1871f22da0d6c8bc89d3038e005c00d868308021aa48d9517990ca3e0c38f916d06b61b8471184e109ae45e46dd9195808617626ddcdbb002d388e8d38e23094d3e0e8cd835b10ca46548bd91ad2362007c00b8f9b0ae245dc8ab8f82a363466c1ad886522f646c421a91b509c246328dacf850c5e05c4039807120be41628d8c35b10ca46548bd919b159e006c00b892b0dda11e48d688570d32461c7c184e1093e40d62df801b002e1c64492821b1e7e03e432b80769f073e0c81a84a8a35b189c3158f8522ee455a8cdc35b10ca465416a916d171e2afc7c188070122138426b85bf01862ca28cacc071baa2e3c6e2862713a615c4831903580ea40d26e2cc071b8a18ba711c07520b12e3e16a8e2320692b365c7894290cb0d6c566872b10ca46c48cd8401235a46528d9c84d128546568ca91aaa363026416682c71862418431780910762059c24d919ea35f005c2b49060a35b1aa48d5caf12326189a659d0c5060232ca8d4c8192355004617d838100220cda432cacd0e8a21928d0caad14b223d451751698bc2175c2fa82b690cb46848cd91a9086a02646188acd0e56100443288090c4e18bc8bb901122d121968d091a9159a0d6c20091ad10ca45a6341869522d2001c6668a3490cb0d6c56691ad2342466c8d48435013230c416a8acd0e56) (ReplayFast.packedGroup 6 0x29b43df86f5109206cc34587c3113547761ad88190e3e33ba314c6290d061a548ee80072332319c53351dd87023a8e17d88191d464172697cab515162a8432485b123ba20d2314c4a700e6469c40c86290c5a306469785e106ce130c04c824aa40b1efc62d8c4d109200fc15e8557240706cc490520186be04d41b351ff815a13f41ae51f78bb647ae2b684c2a313462478951e38d2a189a066c80905fe03328eec3cb23a7034419e4e23800e413a666cc4d14cd0326064804295a3001c53146d194d6298c3248a5e84df05ac1374279838a09e2186ceb3143109e60de862c84df025c6188f4482d710cc1ad872b0e3e032c23c874704f2129481f8ad102d633343bd91db04de18ac3689187207e1a0c66691db0ef6167c30691dd0bd2172440682e51c46001c1868961134227645348a5d143e298c5368a492096281c0578e27109236241568f3d233f005435e90a9910a339a711ccb323ed33363e990a91ec6006482590eb1d0a47e44a7416b95a20d6c38f8279094a1d1c39580cb02d647548f5416b812a093c7a2903f09861f9c3ba91eb02d606f40da919f011e114c862820b072a20245e94ad186b61c7c13c903f094a10cc39580cb15a2388c8a78007199a412c3bd91db23c6024413783070c5620342ea80ce9c4740fc8a78ccd0ef6476c137862b0da31b4432b829b05c61b5422846d184fe474c17086d10b7d33363de87d32152412c8758e851e7e009c425426fa3de378c137884e95a30d6c38f8ccd15a109e61ad87470e3e469c71187790f021f447a28278a33f47540b08775233d47de6f091f721a140fe287903ea3fb09bc8fdc2dd055547e617783731d0547de4918993080e2b328fac2a107fd4636531918d14a147ce0c78d2ea3d71aac315500587560e940d5815a8d5f0eac1d382b904cd10ce21986af0c560d6c0de809723d6128c2618b4c959f1abc04b90050c5614cc61887cf23a910ce0658acf0d32189c34c843323e31f3c42f4acfa3e22b3c8c3835b0e3e1f3c8ed877b0ff20b8c170827ea3e3032c40a91f09113063c44451f18d5225ba4a9c19912a547be0388165012209fa8f6ce5713d110ce61884330d5a217a8f5c6a9102a189c8a491a6843f439c10f51e98b5a061c2d451e785de295a8f2c0c30085478e8ec850923b61dec13791d2a3b31de41678780a1f729945648a529b8b09bc3bd4ccd860e43ea4b7c8610c4e10ce2b58c3086b7032c23c896f06b614fc42b8bf5213e10cc7e782e323664314666845117be06ec2ec4ccd8a7e43145fa909f05c610cc0658451089a0e344a2435b92de0d6c23c8dc51e8a14246038f8509c233343f3877523c246cc8ec85bea3c3076478451d981f203c486280771806023a666c35b1b8a3d147c284e10a12301c4b7847923aa18ac2df869b236603e40788ccca35b0f441d54dc592de0d6c8ec87bd0fa61f448758dc5173646b28ecc35b0e9a137c26b84e123b2127c2df91b50a1e476c8ee877b100e477e2ee80c31a4147762df91b50a1e476c8e982970ff1476e38382790ef547662568c0700e6189c31787791bde032440385dca3af1c1c1398780a3ab05840b58ccd999a01da8e9c07704fe03bc04851b58c4e07043174ccd8e5a023a62bcccd18ad09261b0835f0086092427e513f880e29321adcbef06b507060e0917686b70d6c34a913ea30333ac52b513f86b61a0c4b780cb08f21d3427084d707621a0c8c091d31ce244fc8da51d38d4e1aac40c9173139613f47698d20a36b21241c08c7aa30311e489d5173903217728a1c37314550ec689d91b507622132849ca6b080e29621d8cbdd080e46021adc96f22ce0d6c21991d286b7459c23c8ba506b644ec8a184792276127c26b84e122921764404810307620da470990931c4d0ec682791a113862f721add167174a127c23c835b22e643141c083b10b720ce28e9c4e109be1b7a8daca6b155a45f452c5181a30229925eecbdd14a5463617784071a4e2b244e1901d119a2d4c1ea8d8b00762b828c0cde914cd2f7652a8e0f17b9459e7c284a90a7e189a8a1ca6914ae101c8b34dd5843629124b7c96f0e9936e617087f888d31ab4357846892df138426b916e909f005c0b844338cb62fd21d8c627235a025c618435b9baa0c141838091011e4602065c35b0a7e032c1d88db908da11bc8da884f086612748a18071082e006c6b086810d2e18c41dd896ea287450c03b4433819636e48da884f08d60ec41ad918d0b66105c21951a9871e0ce21d7c42d075d46361d8835b0a7e3e0e3a584ae9b730ec41ad853f07d910ce85c88111b721772216c2fd23190fb63a2874b09510ec6065835b085a0ec457383bd87da37fa1d8c42d0e56032c21991b5109e11ac236835b0a7e474c3308077235218c41de83b105561fc47c151d3885a0d6c29f80cb086611b48da884f093a1a048a1c1670c62105c8a151b588de11b43c0916d157e0ef431881c7236910b6219842d227b12543a64e1b84ea1e02216cbef06b614fc25780cb086611b423590b309c210b45d28e1b0c613e0e15590ed0fce15cc00d4e1b882a37f48df442d819610cc236846b216610b42378479038e3e0c8b68abf0fa2006a216c42d085e006c35687d50ae536e635384fc909f071c427443386b6386c219909f0b72032c29f84011b721cac81a841507c20b8c15582751ef6)))) (q (q (ReplayFast.packedGroup 6 0x3ec3a642df8ac615c43fc4279a15e0aaa07dc1670e56126c03b86a7003609b416f83e10555011602280fb19a908ce38f880c83ab203c69640fb83aa033413c80450d3234dc2a4862f076a059c7a290610e8a1d2c1f684ab00ea14e411986a71c06201c72f80fb197934de35485491a6d1a660ea8045019a032c34c91ab24160c2485546998d5215247a28d3706121a626a7cc67145534de3a290610e1224fc4a189251a4a23d44c941d5808a075466ac6270a660fb20eac0cb019a18940ea4acf877e1e02234c781077e20320eac0450e8a03343a58f8520c224ac492847904f231f449d404583aa032c0668469159e18946dd8279008918964bf8625103d01161e58cd5100e202c69b9061129e24ec0228043124a24ac1b3821b0b7a264a69bc80b0c4a34da66ad1550a66355c3e78cd50ef5075623480cd0196135c0ea4aeba312447c65290ea89af0c246a741d59b762b3c23480cd04f2032c23c84d70dd6202c1e083c31b521ddc0b781d5127641f449544d79b761d3426b84e1159e11a406680cb207e1f3c3bc862515d540fe34191830c4a301c1e185bf1012477a6ddc72b0e3e2b3c23480cd04f2032c6dd8e5b0e8e40fc184827d0406082a81fd03f0d52130c34191830c4a469c1e1880906160c0c793894f008600dc4728915124a250c49e898f13262b34120840f081a21243e488870d2a2f4c4c689351f2a085c86d5183a0c2460c3bc4dbb8e3e2b3c23480cd019636ec8aa85330c4a207c6abc6831aae0c2c1d98943194a1dea6abd1550c4a355a8aac62f076e1e026ddc71f019a1f3c3bd827507c6447a40fc309103d355e1e48cd584ea3352567cacf08d2033485f827501960f841e08bc9085a466a567c0cd08d242fc13a871f0ef61cac8cd8469019a0f8485f44699aae11a24d9c7bf145511a623489b304f2033456785491e8a36ec18480cb22aa0f0410189a3041248328aac5490c5e0edc1e58e7122623d1418483e104664554403820b046a206462691bca2ab1a0c40682050d4e00641708ca505ad2b3e0668dbb0612032c5674699878209dc8e344699b7626cc3a684df0d3220ec23c846912df1f5c6dc4699819a0c24065896f2416201c1388cd30d3126ce38f872b1b76033418480cb22aa15243178f451366059c03b853906121a9c701515586122b3e4d9920a8d3303341848acf22aa1ab434c91871c0545561848627241630c4138809922a948363539170a417189c315853302ce01da6ddc0cd23561a0c2a49061127e1aa46dd5209808601141b4836f06ba264a8decaab154629045158a55043616f28b3c271041537566ea8a2e9aaf2e840664d2f87860f2414d8cd587c601da4d9c3e12155207e13e83c884f3033406582fd1a5e09e429f85b9213e411c6ab903484f334bc4d985e71a5e16fc0789057019a26cc40f82fd01961d2c7c284a922ce41a440886a7098609e415b85dc903f0bf438f872b094a203440f90489367033469789b309c216dc66a874ca3270bf41ef9136a3071ef4424894299ab1cac25290349367033469784790196335482b85bf01f203c48c980d11366460c24f874ca3070bf48238077078209c413a918293670bf438f872b094612946f19049208e0a0c1b483c104e209d44a7893d006e239448a898f131a46ac49a8925127e1a0c37a804921ba3e5484287c3136604ba8c9cd2f019a032c2df91bd23263e148f151938b7e03c407c82fd09be127c8c9904700ee0f0413a8271127e46ac8588942a37b03c407c82fd094a411c03b83c104ea09c449f91ab0d061a646ddcc67128534be6dd8d2ea33f19245424d2fa33e03340658d2f20c212b403a8073237a44ba701c01922e2380c16287f8a37b0bf411781fb1fed46960f98ae084f32dfc1c28279049145c68b88018a33f1cac06680cb1a5e41843a384a700e644be17e83df225d464e34c86dea3131f3c88f4d2f85fa14cc60390470e560f045c5903502de27cc13a8271232503360668d2f16b61d2c1f68f850a7e179c89cd1b50b7d44467c291b4a1fb47940354d2f96b603343a584aa9967294c61bc40722712d6e3a280cc9633286c64d8a328c530e4c0a64433a36a4444618809722ed0e468d285da86b7181c5ce435385f60e148c8880d03fe26da0b5c33d066e0e4407e40cd86b603340b58665237909be08185d882d705ac06688570a7e0d6c395871f08f21d1c5fb85b90cb609bc53480071966468c17f894e84df18cc84f865b0506167c30682e304de001c8cc89611342276452e8a1f14d6298c51a8379106a20c46c88cbf07960aac1a98c571c4629241398d8915da248c20680af233e2d6a1a9c819101a0c141838d2084df347c8d1416b8196033442b835b06a6128c40a916f1a8a15bc26140cd97de10cc1ad872b0e3e11e40b5826f0e8e18a461b91891a5e481c8c48e2308f2462469791dd0f7e129487e88490d06033462d8b19234612c484385d89a5f27f44c289c514da2acc55a8a3114fa296c550800721fa0dcc12082ef14322bb402490db080a100c842825b09aa2b047cc828b0af22b7a61bc62906b61d1c0b584330e5634bc61b9207955628b447a8a56986f34bc8d38c3718ce47765338a2b238747e452a4d2f88f2469c8f1919921a234ba314c43306b61d1c137816b0e56032c1a086292312477400391c3134227645338a1f14c6) (q (ReplayFast.packedGroup 6 0x40fc60d80ab06061054648883507960f0c3b3816f1ab932464c089f9153e2a245568a2f14f6291465f87bf18b63134777884909661a344ef4767882a0c0c1e183c102de188c6488277040641fc1b3860b02061d9c2eb4c9185020b2c048836721f211dc08187678962316c67240ab983618cc8d088350796474420080ab101635740b783c28157306c319903f0ece0c240554c1b80ea306a3b3c633234220d48e8840107960f0c0c8868100ea14642008633106a0f2c1e089a3078605b4311816f20fa079410191710a8e18cc4188835052a422c3b389f1137225e452a8a851482362420683d91de11d9e2008633106a0f2c1e0825f0f7e1bd462d8c4d10921d9c01f84b120c20af434684610bc22d7c648508b944e2a6c47a8a50a0fb0a04156809108ee12c44188835052a316c4f889b912f228ac52a8a85153629046278d89197e0f6477786f902fd357638087030122357281fc8071012206439a89a3234220d41e583c1080247427f1c807019a1782489cc4d122619248304c91992218341e183c10c46097c23b8767008613e40f2890310e6003c81689d49cfb422c5594d098c6214d4823885397160f1c16682808287050c57887470062478c315816702da40fc42982fd1cfa34248974853a3c635ac27986b7072e18347f185e1020641f45458853156541f683e8a87145a29e45218a1506ee01247f250aba40a398a83ecce520fa398a672ca7714562a146728a40a0fb1efc90286f5109201e44fc89130ebd3f8e403880910321cd4106907d1fc6422e5188a7d14b6286412090daa0fb2a1c5168a4314ae2854831c36b05ce327a81fc5ef1fa13f8e71391a11fc610048e54fe393460834315816d23c613cc35b83970c1a0f041e582a5215e20cc11685310a0207e4372801903c2111c16b87bd109621240d9891314562954120897692271bd46268c5b0ece1e3c2ab81ef0d26244c4614f0b819a203273ec80710321cd4106822b045201dc28085050122253c7c18993127a24942f7824121b63912429ca3114fa291c4298a1899cb284c429c0df21b913862c391ba828719743308077006213840a182fd0456468c897816f19ca030c78586308287197433080770e8e050c2eb8b991ad618c40b780cd20d620341dd903e82871974330807705c642bc0a186d90bde105442944e18cba42bc3308077100e202440c8735044e08ac4d1903f078e100420b816f0c4633c4270847699e324ec4c9894f124a0dcc73e4b5b9ad62f1c02344e189820112257c2a50789033638087030085032e62d8aaa808b006c0b68630806303340658c07006214fc0228b5b0cd612bc2708fcf22ca00c45ad8fe315cd2d6e018853f019a032c0228ba50cc2301c25784e11f9e4594018853f019a032c8318c07008a2e9425784e121663f3c83585d90c6237f415b417190221782065cbef0195050e33086d90ea201da065c14316b611b4022846b2116050c5ad846d008a18c400f8031032205c40da80cd0a7e01dc23580cb19e22afc56c87e705361142678c631032205c404a80970fba14fc0c8868100ee30642ec86d70cad1c7e4088cf0877b1b6c22841438e8a033402280310a7e1d1c8d384a7003e11ac318819100ee050c1de871e82871cac81a904901fa050c09a85d88e3f0334018853f0e8e469c022863103221a0438f8077019641ac81f506194460904526503f85c642bc228844d03c20e52066c0450196033472480cd008a00c429f874507da007c3a58f850cb6427c33380cb0c6240fc8308171012e02548c387dd0cad418617190af08a211341c98d42a07f03343a2874b1f0a011431880310a7e417c1f6909f01962afc56c91d90fa21f9c14d801b036a11427aec6f50e7d03367ae913d008a00c42d9853f1eba3f3c2eb8809213e032c066900d02de3e0c13890af07813d76018909f0b66011429f80cb0e56128c24e80cd1eba18c40b78f8304e209e27c1c04723293d763118d6b201a175a118d0af04ea135c118827985c609e230fc7451f0511be515824114a90ec65118a4d04824542022cbef0d2a01146f780310a7e0ec4340819d032e032c42a43b19eba00c432d86650b66011424e861f08de11ac341847922de40fc61083b0a07f11e48d94f5d819600c4310909f0a7e01146f7826d1c0742bc1e2461f808a11bc018861f23b237ba022c0310196033429f804522ea12b2022c53f0c42403442b909f1c0601147524e03861209c41e4404586163482018c04508da00c43134d379a6e29126f7c6a70d56006a6e3c8131b8d36ee34b869b0035355e17e880c9a6f2a245178aa71d7e285a696ca510c92293268bd19f153520761e082c308991a66857869900ed03ee136807680630114236803101f6007c065874b0e8a207425780731eb9207689c88210c5e22246f740318d2a03ec022846f08da032c3178d17103a20341da88210bea00c268bc0fb008a11b47a2846b003e204468b85dc81f7011423680fb0c4d25de53b8a2b21b6284a07dc0cb008a03ec00f846d0c5e37bc0c58f4512ee1a9c66ac01b10ab0b8422844df9472086c51144ab9cde212207dc04508da18bc7a280fb02ce032c25582fd0e9a124c03b9047078209b414b82df003512ae022846d0c5e3d1407d81670956137c2498077215e0084118885500361a6613691fa89570114236862f1e8a) (ReplayFast.packedGroup 6 0x427c3154d7594de19245394afb8fae0b8416b46ad8d5a2bea6aec01b0776142c3184d098faa1fe2672c5810ff101a65f780688ed70c2c3b54aeba13e170a566c4bd08ed271e31984f30c4d12be0b78af11d4a0f0c318909f1922067429a868088ff097c1e0442999221b9427186e280d300c403486ff019a319423f90eb0d561bfc0668c6521d605b421482fd0e6a08ac114862b099e18c4284851100ee4034672894288531bfc0668c6521d605b4214881f095d10a620084291ef512be39a89a3095e08b223fc47f00d21bfc01889c70e6a08ac11486ab0d061bfc63280cd0036005c566840115d6059c1f48b8a99f30e3488349c78dfe271c6ba877a88ff01a437f8c65019a00c423f84c702da33e417e8735045608a43158631099e3edc84f85090a224034340894f19cb070c6724cf98dfe033463284c70e6a05b44d18ad919f208b420c881e99f30a9411383c716030c2c4a744c7802e3c8a23fc0690dfe1d1c0188b010e6a0834115822905fa1bfc63280cd098e42fc23f8a2f14f62c5c52c816d048218c486d85090a22285c03b808f022633960cd80ce96032c040344cd38606407a632c7d318c911fe85f863305fa133c37f80cd0e1620c441a82950796403c23f816d08322e2a23fcc91213e18cc3a7801b002e39a47b1847f122a00dc65f8d890d02447c28c87bd0f2e212c494840d110d324632e91c896b717bc6fe4b018e8e00c437f8735019a268c3bd87810f7a1f4c284884b08022c040b68e029603268c198801910122b76669822c931735ac2f04331803613f47a540cd8a1e1f443bc406986621d1c53e8aaf00d200c4066885492ef105487b40cd8b3e1bd455a8a31156626144fe86830c1a1a5435386ab154243ac1568c151d2e25dc52d83730482313c5c18559096603340ab8a190092436c12d828b15b925de181881920d6109c3808703128605bc6aa8f7090ab28c437a8a8b0f862ad44e2898513fa1a0c1cb86950d4e1aac55090eb182a3a5c324883510621b141e5878f03963dac0d281cd214e286420b830f089e0e1c7bd477d882e215235cc65b0b7517261eb8f8a866301a4341874700621a5435386ab0d720bf43be868310921efc34a868323da26e44bc8aad14ee2a6c19885bb0b861724078880d0e021c0c49f477d8e8e01a4341869501551ae635c8a2d1556313411a824114ae0c0c40c906b213a3dc421380168d7302ac385859f109221345dd91ed058231ec3df89b912f22ab453b8a2b1536305474b83310b76170c2f480d1142643740248be7035e1df456086bf15be104e1eb88348663213442482c10c66427c41a86c505061ae20a1cc67155502ae42487bf109a212416091ed137225e45568a77150a2a6c324898b187d01a63a3803100d202ac5188aaf0dea2acc3e18a7d0b3e18342638a5b0482313c25884b5096603340ab833114323f8c57a90da819b28c452d824115660dcc4e289fd148e3dec1738c53165a06bc05e90a8815701a401884130662033431586270b86050c055433185fa00740b78af101e23424331822b2069033617e8663213e411c115833d0e6a16d440380cc82871d1c03480310826055c263814314ee28ac52a8a130482436c10687350e021c0c49f8af101e2198c81a414388260bf462d8e63096210040a1801d02de2bc47528d08828701a4018815702863f8c39a822b213e18ac2e18d4306620ccc22744138e8e131c903874700d2050c0188412819b03342ed44138826131e83587010e062d6c40c90651fc5104e2098e63098e1004185816f15e2244e752909e8827422c7138a2b14aa29048a382e704823624206834b0206244c2f485bb0826176a489ca2b14ee26e44f88a1312ee012410b908504b6237644388c505b5131e62d8e63096210047f187351346237426385e90b76104c2eb48dd8c560f14152909e898f39fc15b85c30bc2104e319903e828701a4018865b19f102ae84e8735045608a44f98505129d01a60a18747072e00c4055830f082601a452d89fd130a2a2c5578aa1146229f455a82410c921bd441a88310e7e1e348538185030216c426386ca80d301a4903441390320e046778721112101a60348af10c4e18ac0b3912f045608a403b85050197264c49288f5127d01a684591a10e1618cc41a8831197e0a540348401109647144268e630f961a344f889b914ee28ac52a8ac106e609041a3891110063f843cb406998360f7c17e870b15960f040b781670c4644bc6ae86810452146414082ad012211dc2588c5b13e226e452a87971b1201a2055c1430e8e0e5c05589fd130a27145458aaf154228c453e8ab5148e1bd43248eef1b2220d441887c307960a543c68adf10fe307c46e80cb060610541e0825f027a21ac75a847b225504f6108813b85d608ec0fb40cb9566291c51883791ef6296c20982e7048206bc1a540ab82861d1c0558a2d155623d452b84151556032c62684b1046a3abc87c860a8157050c3a3803101562bc4313862b1ad604ec7f1891310323abc2f081150c1504ee40483bb1602175c2f0860b027604f4227491382861d1c01880ab0c5605b40b3862715e220348d084f3072e183481f87351346324403b822d0a0207e400c841705c20f0416b83cb0f7a20cc42588490366422c489919e9923268c15282270782100420b8cf10ecf142c00d40ab8c66))) (q (q (ReplayFast.packedGroup 6 0x9048368c5a88ff01a4738874d08fe239c5518a411456416c67b507d91de122a82dcff50f221e4c3c28979137227c4262900f0f7a1f248198a9b1b22236c031903d0d1a243482d500f9092427439d48e7a01e0d042cf8e71098a18343df907d228a341c5a78c13187a2c2c294829103120d6447388ef11f2018c03e9000a13b12c43418f8aa0fb1efc4f689b5145228fc4248c5b0f8641b673185570366009c44d447f9ce211fc4f889b912f22a8c5208a2b150a0de47fa821b0f0a1e4c3c89145137e0f74240813b153640fe30690330f7a404a09dc6491b223bbc441887f118621ac134813aa067163c2f586950cae324436f501390921cec7c3884b0aae06cc750c0d7124133de5158a4106f22a8c7388ff50f2625e44dc89f1237a29548a383d91936103c46dc7c91d4111fe8078e7110321efc1a08cf7000e236c6838c3d0f0e463c1e587610606105423f48db8f7e25d45148a99224a212434687c311b6398a67bc5eb0d2a33dc2eb500f9ce21efc4248683138e3ede5148c9b14a53e2e2f28eae938f304c4e38b0a91b720c441a8c130f1a27b446d8a3e9ef704647b8c4bd008d0d8687483609c2b01d48194d8d8f7e299a6a5c0f10b851c9e1b487271c25348e279875e80d32fbc0344ccd8d2a17ac2ec4ab98bfe2ae2086c10d00851c9e079833e89b7178426d85da86af3fa48368b2084c718cc665410b87a23fa43c28ccc80d301a439382630dfe1e6c0858a6d14620d5c39a822b04524164284851100ee43444a1816501da033c61081031566296c17785cf84820dcc1a54357956a29b43cd86ff0e4e291c17483d10e6a2acc5188a4706f2352a085c2630f361bfc034872702161cd4115822920b2142428880770b9e28b4534894f06020594076880d019e0d5c0818a5705de09040878a1506e20d2a2e7c7270216098c3cd86ff0e6a08ac03482290e8e30842e74c5f811e317a1abc3571c29317e048838123fd175617791cc8b9f083482c85110a1201dc69185cf143a249417784070602059407680cf0206043c70983488b9f416428885090b9e0da4709837313260c0488345cfa0b2142403b8511041a348c2e785d518be292a575c0f915d5175682c850900ee14441069163109621345a98f050f7a1f2c341877b065647bc0488f230c560c0407686331922033c41a8103021e0f4c4e18a05233a26745268a5121b6361c11d8ef68b9f01dc84984070812102c862899d12ba2754525899306020594076880d0672033c1c685cf0baa28146e7862b149a18cc64890db106a294411d83d3197e3bda691ca5d143e248c5248cf1060205940768241019e043c12c8049140d042e03482630f36042c6918ab090ab21cc48688549a47290c53482e907a228b437f8027199b0e94425825f1a45042e03482630f361bfc06687470e4e042a5cfc1b119992e1e1e882e90749042e3068b87138227e45358a2f14f629148ad810b06f21adc8b18917142e0124425884d16a61f2c490903d22292e1e6c688190dfe18345c380070d6e1a5448b8f71173e1ef43bc85111ad641942f0811b23b6010a7b8ca1b14020f44174837b063e30340688f1314452e7e4258027173e28da7a5c37906fa280a5cfc4090816009c4e88999140601245cf8848970f1bfc5c38a35143e0de452e89d9134220641a0884910961a0c2008f4b14c63dc450381150bc235ac8ec907e9ee31a2c0d9837900923ccc44d4f4b836627644d0860d0d6e245c50380491e662e7e4908b9f096a134a6c6cd8d0dfe2e1c4258ac9143a009c5194d8d98ae389c5b086ff1342276450f8a3514920904576834b081a36345c3c7bd170d3636424873d1f0e1d044e786f7186a02c457acaf5064133360d3812c90ab134426985230af9098e42a80690e8e33345368d8d155e1bd453e8a31156627144c289fd14b60bbc1b9824115da10142018b2d1706313c1a587c1096602f488d808719ce30d4465889f04c607dc107810905b635a2666c85500d21d1c3938ccd1b1b0e0417d881919de1c04381872121fa43fa666cccd240d33c650f8373149133368278ccd23ba23d462d8c4d1cc625744ea8a4b096a12cc20589df05ee2cb42cb80b7017a418486e815714091c9e3938030999b28ac8be8a1c90ab01a43a3860d10aa27f44c28ab314da466455a8aaf1462291c17483d10d6e0de418f8b2d19b23fa472885a31b0214b448e48558c1a33344fc8aad10aa456a666cccd155628b45218a69004e398a666c60d19e236343068ccd000e33647f486b70a5a3d2c4e690ab14553d2e1e882e9004e39441bc8e63109621345a98b3b1b0227c44dc9012999b25844ec8a5d143e299c66687bf1cc6316c42484b10aae12cc34181b313be206417685e1165a040c08a80b721ba281a6c6d04f1b1a290451988f5143536368ee87bf1cc62b240138a1c99e3274451a8a41000e215635b90aa8edf33645234729a15e145238ecd8d078d02ae857862f0ede144470183c70ed610041848cf080d301a4394871d0f0a1e6c3a387b10f5e2efc3f68167215e3d2c28a80ab05fa2b2c4298da9082e471a28ac30321dd02ae857816710aa071c20b80ab213e18bc7cd801b0a2902ae34a80aa9e9742bc0b38f4b05fa46dc3154f4b82ce18ac8358855080218cc7bd883123412156226845103b60e52055c68301562abc42a8a7c9e47) (ReplayFast.packedGroup 6 0x37a43768b4f1dfa21243e587c9109a100417c874f1df62a7c7808a4522b637544338b470f0a14ac2408231138242fc0d28d589e0310048628b5921260e0440c82fb089e37d45b281b71a8625143154efb909a10043768efd169e37e479c8e5d205e28f45ac8a631cd63b2e3298f969bd31a546f44eaf8fa60b8420b8d1308a137a603482f90e9a163c06b805d215221225acd04705fa138e1e183c102ce416a02ecbef00b904a61418798817702ec094447f9e02212c15982bd04ad097610987130b6216a40c28c508217337c37240d78f3e00c47f7405d821601a417c874d098a01744aa8995139a288c51780d7144e1a2c34686491bf230fc0f987931582221c12e8adf120a2d6206bc58f0d6e273437686830c1a328c7f790aa80bb3bec08586ed0d0601a417c874d194601741b9837d08fe035c52c8f89142d035e8688f3901ae0294050906c88ff1a0c5268f891415035e6fc86ed1dfa2d3c34184c501ae0976345868d0c92221c71f8835047b24140c082198af61b2a06bca511f12283a02ed0d10dda3bf45a7874f098a11fc4fc8a89153e1a2c34680d71582221c673805d00c2265c10c828f10ea2cbc38c825d04ae404c240804d046a090471d89c1047a296452280d510320bec1c085ab06c61aec765447fa1663ce46fc90d10dda3bf45a784c508fe2a04345868d1582221c56f89050c9e15ec41a81810d9511fe79c90d10dda3bf45a78683098a183406b847f10962d4c6f487bd1242294472e819f147a272c75784e320c9272e1c082fb103212fc25e90e913960922832c38105f620646d8906521d209244d7c705135d427640c8eaf0bb612fc25e811923b63e0a06bd0d10dda3bf45a7868b0d1a035c84e8ce6a167029405089e120db27a432486ca9df701a43a6858f02161bb434182f919463bec7f7906d2165434611f87cb12b5430e2968714a167163c7f790b2a0db163c861837d20da2722861c0a3013e3c1412d820d0482453c4ea50b38d6e1a0c30690ab88fe212c854c7bd2147163c21487a10cad10a603b81df0851416e13a80769fdf1e7c284865d0a8937e63c88df920553bee77b8efa9dfb00fc01e873e9df7183435b847f1fdd39763768ea11e722d3c10d90270e322b7c60f887f090223cc8098eb51cba21aa23fc6ed03e6211c0d9895b0e7600f423f4ef793a20de47df410b80d20be43a68a2917de042a5ebc65f1991042e553810b150626d44f6897517ae1bac3ff90a31dee2a64892868b0d1a30fc41a85a90b562b0414a852b1df93bde37590a30c1a3bec82d8ef6a1470ab43e5884b080210242068a6514a60bf41ef8acb20a60e040b68cb7019a47fa82dc55b0aae1d041208c2114a53bee34181b320b53bde35b89b513da24825ebca83136a27b44ba874f098a2f5c54c91250d161a3461f8835052a3bdc3e5808719ce2b044978b2f0f2e404c2958efa9def26d44f689751f0e1cf411f90c31dee2842836c6051bf93fbe42587bd0d063fba085caa7150626d44f68975147e41b43ff86f70df2409c0858a99224a30fc77788350b5221ac1eb90a28217200437589b513da1a0c30686b70216211c0138a652152480c206906b14a5409e1ec9026a153155c3a0906b0482294a085c3791096042c57687bd14ca294c181841515c609d421481df223d41b654189b513da25d42628bd7153244946c8868b0d1a3bbc41a83d720da1f2c673817f213b2cbc809506d9f0e1cf411f817e97af26d44f686830c1a1adc5eb905b90961ef47f7c58f0bd640cc36f87a119212f5e42381b30e7a1cec11f847f8aae248217cc0690e9a39c423f82f9154628ac5eb8fef16ea2ab442487cb177625e44dc89f1098a3ce465186b91536305481f8fa58c9a3e9281fc06315be2434560857b207a1b2235cc5f70d71328e23c8ca300613fbe5158aa31ce22fbc7f74d41853235027f7ca85155a25e44dc89f1061e3a848178a9b13e226e44bc88490f963fba817cc3f0c9230546e090a710693fbe34a902e97af0be40348aa308fe39c43a68bef155a1a0c5158bd71fde0dcc1be8a551d62284a7f7c68314563fbc51585e5201e295440c8f8b2292176c25e85bb0b820464021866322c1403e120873f069a12c41374fef908e326c8078a5497af1a0c5eb837306fa29547c48a1297af2a140f98f390d0625e44dc89f10c1a2f5c5a9902f15361a3406b8087042608ec4658feea05f163c79c903f0bd61e1481786de81af1a3406b4de995da09041788de897af3ce45eb5013801a08ec25c873e9d4312243c887149bd30d340d88ea097af2a144bc89b913e2211c80943a18aa6400217cc47f00d21d343df82f9074221245f789cd12aa28bc6838de9182630f462d81f31cc60a4429481891ac90e8673884c517de398c62d8b4f0f7e256c120884917ae06cc2ab8241047e00f40438ce711c62cbc2088cf70742201267bc55708c612e25ebc9d513f20bec1c0907487430bdc1d089df08c22c1217ccbef00d228a43df847f1ce21d3430682f9201e3eda17cc30f098a0be21ccc1e117ad0be65418aa7136a27b44ba87bf1ce2212462d87c311ea3e1c7318557139e06cc71d8ce7100a2cbc67b82f907323eac4904cf7801612e24e0c379110e24a43cc805d21420bb411e48e78b1e17ac36f447f97de01a423f89c113f22a9c5568a2f1e922914424895b047e)) (q (ReplayFast.packedGroup 6 0xbe40b38c9101560bf4823871c85f330fc54e4143992242fa02ecbef0022017406bc0d7028508c6658800681af01a455280d7156106b64338a4281af1a0c55587bf138d01760088069145a1d3402e8a43085206b41188a6901ae001a118c0690e9a004402e8429035a00c41d741ad868600c43418cb1000e29a411890af05f2135c0d644298022017403480310e9a18940038a69085221040d6c1ad129e2ae60b7830b095e2df41e486ab04f6005a4e0c7070612368a312c0690e9a00444e040d7909a035c0138a6881af163c06b90af109221343de84010ff2428c31284e305c236ec58049c18b1e1a542f5903304621b9c3e981d9098d21064bf84d70a1242ba094c30b095d0176008806900621d34094805c8f57018c56f890d158215ec6364129868643142f281ad1eea170484f80f105c61fac4a7405d80222ac40348aa50dda28b43a68a870252017453487ab177621024ddc81906bd210679c86ed153a3a844fa89bd12fa029c42647ab802201a45528a2d15622a1c3a686ed02522a7479c805d14d23a844fa89bd12fa1a2c34686b9a1a22b047cc8ade80bb0bf41ef842916b22b2c1e0850900ba05b413d8705019a006a214c2f90a1e1f444bf91790efe306c8118b7c85f3105c20c84c684631f442c284bf1b6104a62c781290d361a5c26387d31b7104a62c780d7218a10a485182e30f7a1f443e984c703b2311c64d8a5680bb25fc0b7894e802301a43a682f900ba0d0c09480110f0a1e743d08cb7154e427c46d8a3f1fd202ac5324011825201a43a682f900ba0d0c008866517ae1eac4208de8802300c4034812900ba0be43a686b90022001c53283af00d204a400882f900ba1ae40038a6500621d341a1868313821ef442584010462244684f90be802304a403482f900ba1ae454c8aa7006226d44f689750e9a0d0c4888c15177621342008b5914ca370467586330c9a294c2e180a700224584141822e92230d0c86286830bca3dd42e0909f01e20b8c0d68f830fd709cc60141ad8e0a1444566412980ba2dd4034874d05f201741a181290f421fac65b909f035a01a43a688db000e427c3c286ed015628d47fa8a1e8157059c1f185150155236e84f8aeb01f2455a0d6c5f70dd2064c7e6412980d21d3417c805d068606b401886b9025228bc51388db000e287c1d7c8490f7a0eba46dc9cd132a25542628c151bf207cc5dd903f05062bac03b412980d21d3417c805d068606b401886b90252236a471c8192071236e0038343098a3bdc424884d0f7a100446d83af22b643443768efd169e238a1d7c343075e3dd246dca3d14c6086c1bc90af09c60ebc1728af30b8504a626290c50dda1d3c5a78efd21a22eec426840116b2236c4fc8a9f14d6424c1d482fb07020044488844f1c2e08340e5807716363d0409448db909a2eec6fc8f3911b647b4471cf391bf22eec60a903e91b710045ac89e914c633ac7358a5102ea0e04008807713760a641128ad913191ae601880690d721d320d6c0690e9a0be402e81ad06871e7c284858b093e198c2a241ad85f2017434181ad0f42427c79189f30dda328c2e141ad806201a43a682f900ba1a0c65881ad145e289c2f2868d0d1627344ca89551bf207cc560808719ce238c5978343143e3e6456f8dcf050601da1a1c6ed098a0e5c4e087bd12b6212c39d8411047b33dc1a18804835b00c437680690e9a0be402e8683196218345a78efd21a233840d688470e76326c2588e5d1e7237e411e8f8b13a908f62ab81b3010e238c20880a7124106b63768efd169e212c0d6800722b63bdc51a8a631e72364434688da835b212c3de90d10dda3bf45a7868315723a14319909f05061cb411e81ad014a028436589e8847b2ae43418a170bca0df480785c11cba03c47b841ad90961ef45a984c51bf220d411e8a0f06fa06b211ec68d1582221c11e8ade835b1a0c53183d515be2b040cf81ad231a179484e4ce18d0642bc4e087bd1096326c20084e30606338480f49c1a15e1a0c70283af217e0b8c13a872d23090ebe857909f138208c417183ae9d0b18ac3708d4b0b8647548ac4e5d8d063e2c52c4e05a08e0bf47ba89c1a13e09d44e0877e80bb2fbc02e484187de1e744204de9800e29926acc0171d09270631183c68f573814420405d80ba01a417c874d098a1eac4ba89ed136a2a0c55389c11532449460a8c3f106a21245dd86c1052a1f2c293903e8f57017403482f90e9a13143d58955132a27345118a2f1382289c60a8df9187e07cc5dd8793207d27062c780d710921ef434a90a28f5701746f491ed1bd20174034874d098a1eac4d48a8912d22a046fc8c151e7243445dd903e8f5737a4376805d00d20be43a684c510921ef43e487cb19463bf44e08d5900e601d428c879f0a12162c88f8545101618cc3108e5d153e1b14360903d0f55397642684010dda3bf45a78f391cba20d481783cb0786298c1ea8e6a9ab3213420084c51df61a9c3558b171ab229148ad8867215e09ec3c28bc89ab31aac3538b1705c210048628b5921260e0422649c180d21d34262805d1bd2213420086ed194621243de82f9138201cc03a85190f3e14242c5911f0a8a202c38387050c6618c41178d59131e12bc062915b224e424a6acc6ed169e3bf442487c91cba20d481783cb147a2634062833c938301a43a684c500ba) (ReplayFast.packedGroup 6 0x1c5ce838f0bea3bac7ed8a55211341741068b1c9fb7101c7ed506d95e21d1426d8dec938f2a14541901f138d419600f811ca07f2bc43a58b98a06f44fc52f4b99902217b45cc85d7206735ac7f7502f94ee1efc53e50239cde2aa280fca850f7e2a2a809c29f054a11423dbc80710b11dae3db876aa01f0dac5214fef8c4e42243184fd1871a0ce27c5c423084a131a7b8c22b0e693d0e29490c29e771bb451f4f018ade423277dcc1b0c553bde40b842110c136a60dc81c30299352e40a90f49a8f1f5c211885e819b1bfc066484f8dca06d40c5884e9a8b297c8308e251499347e79f83d1209532c640a8d4495e3136c008498b86f226fa489c019003624aa26dc6a909b6262a310c62112250d1639f83451009274e68b8aac89b7205457884db0d5a21743eb89d293171aa440a8af10d5a21743eb898b066110c6218885a93171aa40e181bf0c62205426d898a9947077c3724c2f840e20325c4c80906712bee2118afa95e31aa467d410f821e010a575c6ed1636154438a477585960804128476f900616aa3b5c66910751b4e4268b53171112be2f98157095e125468f44af82ae3a148829136885b0dbc617439f84fa082a1acc193032a0ce21a1c8091a8e347a12ec65d0b121b7a008cbef002104ee05b80e480d31fe47a1877e8023004455a835900d22aa4376874d027629b434a825d196210b212ecaa114da0974545413b80d21d340088a31156a0d6455486ed073e2a8409d84af148e44c47fa83430f0a42bc0188aeb0d4e1aac3b544af95521bb417e83df1a9610b66518f7482770e5c1ac806900222aa43768ab3151619246518c13155e10b45238379027510b617e83df1b5210b40b3816f196e12bc38e8942885b0bf41ef8da91716105c35390ea873f0044034874d156a0d6434b869b0b1e43ac170842d14622aa41cf8867148d10b617087851be21f4c3fc439f8d2e1a6c875841715521bb417e83df103a1b4c1c084b11bc90d665f7801115e21dbc2cf842d14da2ad40348aa90dda1d345188007098a32c46518f390b8603e41ac8343218a1dd21accaa1156a3e644c289fd1be22abc89d88331062193443f88eb06b2122c3b2845d073e20123baccb70ee93a162ff9056996301a400880070e9a2ad455486ed0c66199c84f82e307e2328c6098831155e1e142578cb10fd6250a658c0f10bca1702578c76f00d232c43a6476f802210b45368ab500d22a2c3b78aa104bb192412e476f80d21dbc473874c8edf00442168a6d156a18cc3b78633002210b45368ab500d22bc412ec83515422a2c7cc8aa90dda3a844c289fd07a6307c4788831138a1d3451884c504ba44d42408bc71cd308ec7c38bad0ab212e25e3ceb522022b6a578c01100d22aa4376874d0b1e1cb40f081d90db2014465184e90962272c6f2472d8bd61b9a311c4b1175910b6008806915521bb45e3842d22622bc477b86e1215e250c17cc79f05f110b60088ab500d218cc3968a8b213e198c73483e10f4209d406b82790c4610b41e3472d8c66004455a8c1d0c6600445e38a47072e2ad40348aa90dda2acc3968aa11946304c557813b2252105428a84d7032205bc257920882772aa460986ed1d42291c4e2898513fa39945189133043612041ee813a978f0e5c0088ab500d22aa4376898513fa0c3c17e83df178e352c77b8df1155e1d346588aa110661c5c148913b182614a432790089a971bb43198667213e328c6098aaf15d632dc13a8623078d2f1e1ef830f072e004455a806915521bb44c289fd15162f1c77b8df1155e3a8438b8c13187a0a443299008978f004454583df156a01a43968c1b00d200445548a311e7218cc6098aaf0dda3a841878835072e26144fe900902ea32dc06b817500ee14d417c8bc68e5b18cc55a872d1cd1300e18491668c47188c0b791d712852f1e5e389428eeb189c284862b0dc200c474287e70eea170c6a589f31806250a77bcaf10dc2250c13e830909ae0f1c0df8167196e1c72734cdf110611dae38e90eb128609ec3b5472d8cc2324465b872d04ea035c3e887d30ed643ac4a1816d1cbb0c241e3472d84ea035c396876b1285381616683c29a270b843e98d1297e719946028cc910762ecc5f9818f221936c62fd8fd08da7114436981e100a2328c2744da38f6a0fdc4214d9d803639a267bd0af082e114247fc8ff10093226644830b1019338645f88fb18e307bc6164c6d94c60ba451e4c5198ce29da5ebc7930e2e2d6614888329603206481b4aeb8a2212bc0b386670c5d2b3662187ff1fc1263618c85ac814f145c0534963890e258a4a7c5b10b52038462848db8d161a347cc80a71e7521062f786e28fbf399460f471d8e0e0334312c62500311ae6010870521c918963e991da895f1c14288847718e235fa214c1e108a90ebe3828511134d0be6284897e8463008c324898c835b0c2c2578d9d002d035e3828511019a319402240ab83360cfa02ec1670c6100465f7801101ae00440558a69156201a402e87df0fda1e14552874d0f4232dc3cf8231035a2a740038c3f11b62a1a0d6ca2d03be06b453483f3188e4602118ca69145a1a0c17c88db04610be65348ab10dda27d44de897d150e0be454e868b0d1a3a8479c86b885f31a0c85140ab8022035c008805d00d21d343d08cb70f3e0be484f88db01550be65588785150e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed466a405d9da22e944088745104a04a421e8419082e40cc198868117b60172021c0470086178206bcbd901ad06b62f888110bae176c25f84bd1ea23e0c8f28ab9082e06b206bcbef059611a406b8d67126a20447a88ed1004624f44958925090e36f44d5c20d168d24d635586a71572105c00b4925804624944958993126a2c7c49d40d790222df47a889ab0a121e7c87780d7008d26ae4d58ba4825320440338c1b0252011408e81710bc218c4023816708e611ac34085430e5d011604b809502da023c02282810a6a380a5becab902de106420b8b7d066126ae34081670c6205c428880428597105418183891bea4454692820504960b1416583c91a86114a151c2a3192d0ca640887450dfe1e6c6f4880d0e6217c419489aa9df33be45535149800e412a033c70300cd381670283c69acf1c142888def0fa6359a239c47508e643ba8a3ca89154e29ec243912ca28b1e1c520513f823613f24e9c8351066274c3c39124a1df43bc318513d94a6292c7078afe9ea30c247a851399412284c6058a10a267018c477848ca25f175c2ed912f097e44ca895c5d70bb635ac895446990221bfc6ff879b234e319423486310c5e37bc5fb5135977e1cba063cb25018e2dfa899c2b7185718c4615862a9e433c842f051319516316c542512f8bae176c238912b856e18c2384c453089a06540f143b7876e18bc384880c9ce70bcc43542f985fa1c1c13e912b1ce61f4400c816d078e0be4823512b8fa609ec7394d358f5e34d2894c6ff05fa08a41cf4b1180e208ac5885127a08e01dc0b38838a0930bf48239049067208ac0798076a23f1cd4018873095d302b400d84fd1ec6334c57451199d4a0a0288ac81306060d7a6ffc7451eb110be217885c8ed737fc3b583eea21b213442484010f7a2702883ccb70ff13d6637f8f58a20b182450b50a9a1522012880c6030e923ae25e7c74b0b1e2f3a593c7fb164e1fd23edc4230fb543fe4078d32a1f7005c00d90faa1fb005c00d8019127943ee00c8022a1ef1bfc3cd916ca1e3038432585aaa18f03842d5487d8f8e21f204ec01d0139430635b89e285470a8c6b050198e8e4062848c3f321213dae2c990c69ba73fc486047d9902a1f621f4c3e91ba5395e1fd8c8d17792ffe5a88bff16ad370672b8dc08f57395c3d548dd9cae3daa0d6c16f0359009e4228026813b0c1c04e424987020922429c0a311b9207620b881c90730bf442942a390720a8a84dc075213542661209098a12301c48484d9985fa3662393c7271c4d09e603a827898bf024c62f44338b7210ca877c81122d11f0e37a87c28bbf0e0c2ef413d8df204f2872c16723dd435e3da8656a1870ba48d650c185524302859c807223139e62f78e78a0a720648784c2986f230a26e9c2fb20a514763838dd2874314741d050ab870245fa81fc2ff21ad3fb604c8feca003147480043b5876a47ca793c2fd1e4d261e23689869fe30aa47f84f0b8f4638a2066c79b01993b6e05986ae9a6f1cbc69b87309a0b39c440241719022176c68281708e1311d438446ad9db62aa22c8c7fd0aca164226dcbef09b62dcc35649bf82323c2a356c81109b6208c81f8389137e1ab41c784db0be2388e7aa8e22a153307457c50438452410a851c53f0e5d3fbe16a87dc9eab1bfc3cd872f0e62469c7aa4e81841a0cfa6f4c6ff0f361cbc39891a7045608a482c4d37a34e0cae8ec832b0f0126fe26d8b73137d2c1e3038e80806b0ddc01a49c790ce289a4dfc9bf0d5b203c26d8b071c921ab43eb8ae5101e17c419881bf0386271c31849bf89b6428c81f836907120e4c69b8a9f1532298c51e89bf144d34de62b881110463fbc2f88d370c9237a281fc4db207d428e26d909d90222cc2164c7fd05921f72846c0c5031a03f2845ca311386287257cc2e510062be419c508994b228bc7ed8a16a0db422c55050338a8640ca81fc811104940ce29d87fc9fdf001c52f4eeb87e6066c5c444db97de136a76dca4714623afc50c4de99bd23ab60038d1d14be287c52e8a07090e3afc40185a8974b204431586271ad645a25ccc6031755271e6b58170922743ec554408b85fe022a470c48714f9236e00b89128d730834068919089b72bc43a588db15e21d2c5cc8af10e8a136c47089c715522a2c55a8a6d14621ae452382e907a23afc64c8a1906d63ab452d49c795e21d2c46d8af10e962e644e38af114d6136c47080070d732bc43a284db0e961ae24e3caf10e96236c578874b17322e944e3424985f643a41244353870a0d4a5d2caf10e8a136c470874b0d72001c4b089d9143e297c4d086d1146a29744b1cf390dda3a844b146b990220e3c6f08353174a35ac31886270322306c65b822f0d72416402380c521fd2e964088de1174a05c48b489af1fde18ac8f2850918361a040ce8dd8938f2bc43a284db11c229940038af1102228a4532838f1db60d4c7ed8a5286a7378417d8353101a01ac38291e489b7136c578874b11b72c4c81990b889b740fc26d8af10e8a39c43a588db14d628bc55a89c714b23f6c7688a16938f2a9c53d8a891da20e244089089000d236e5788745207e136c4e38eeb12ea26d455489ed1546299454c8c3f0f1a30fc3c788db18cd3bae578874509b640fc3a589c71dd629dc8478a729dd72bc43a284db207e271c738848720da20446058a671456) (q (ReplayFast.packedGroup 6 0x203c55b9121162e008c2c9863f18ed010600d8019002e2c940208f3f071e052c3a28811195a44841948f270b8d052e020909d1e7d010678890fd0032006c00b9149004606b46ac830f008213f430f892b006a39141c985f50295187e00c801b002e011c3a2861f16e63f8a788d149035a006400d8017008e010478886b50be23e0a8a4c8110036006400b9120972717f45c94b2589fa006c00c80ad002e2c9479f8f2d12562cfc3a58d5921fa086c3769149163a008a8a4c4fd015a0e241ae842110262e145928795229144862f38d209fc71ad47f14f118c061d2c78841dd81ea07740a350358b1e13a24fbc0190036005c02384fd0b7e45cc4fb8f830b7634847b18683094a202440a90eb19d6319c491893f215e212442687bd080211a44f983c289c70f7c1e088070036005c3de87bf127e38b489084e29c5b2b2c0b98073031a144c81a8e2d1a81455e40c82489f2b3a5c60a8f951c7e3cf4443512b8ada12fc89551558b8214fc65e5151833a19fa8a5c5390a7e1b928a3ca8b0c922ad289ec0dd0b5544e61e59020995b2044656513190060dec18f4b5187ea2d42897c56f09dd446624e85c31fe21cd288ac7cf184d3f064f281c313f91d5e2c99021106216a414a81850a56307c4388063113223bc49887571f82038c18b91151d5a20127e0c00b016a3f023abc5930b5214ac243847b0f2e445407180b5016620143ab8f6aa22b16a42958eef1d562b6a885c6150c2e370480250fb936e030c2e350f39a5a2962877ca81158e16a2707ce0f14b137c66f88ab4a1bf2a3c54a87871521434e80b85ad211329ec2438aa681fb03f40cd8842a0972cdc5e08097210d383634a8e0ca00b20c441a852102f6429a800d001210d3fee2f38feb1ff62cde2f38811166e2c4a7fdc5e71ff6400604b81c5178242e27fdd087023a16fc00f867709513fae40885c121e6030c00f8b1323d6177261ccc3914b53efe11580769eab12cc25a8ac29e432fc454a8a9f0c6a2a22780c69d21a53b061738b149d5b3f6437d87969d5737ec1758f7f0f2d1ae635c85ac9d4f107c5844e23901611da703c5430cf50cb61bd82ed065937be683821513f61bbc6098c3d1e860c541ec880510fe279c48e4ad3816a06145694de98b262a5a6dbc59f03590d265308fe9147506960d281a306911d9680082650ec9238654588e11551302e6058a868287201c2348142996308ac3984c2b8f1a1e3c43f4ba5902e10ac42e493f8036005c00c893e88631f5c218416ba36e05aa354c16d1855070e35481c3174a3c0467d4ba58386106c3ea8cb08387070c3548ba5102a0edc21291f0969b044c7f541c38d522e9440a83b710ba070c0df8ae916990ede00b83b69acf0bbc68a4d5d87020bec0464cd582b60eaa659c2990501314624385ac981729e42438aa4958f2a045638a98926721ac4994431902e10c25edc2e30fe90506228814108992ba65748630974b1aa46a34b7d93a23efc4e64b43975e2a9a587c13f09d12ba62b3847118552b861148ffa9573201c42e49af8a52148c3604963955a1bbc553494384563b0249ec25f200924ee57488171ec524d625884cb1e41249638182270e611ea622791f508a51d9e5538a451fea28ba384caab154a1e1c55843519f0a1dfc7c283510f05187e5878eab045a01d425345c7a1be26da26dc297050111ce88c83c888d309d43d0877a876f006c00c8042876b026404b87670c4d0d4e51f82e714a50b365458a7d148e28c450c8035155106b606388110d2a17b426d8db71da22eac89581ad225d0b2e8858cb70efd064e84683c682e3064c22a40c7902201143548fcb09b501a6846833c808b2f64034804509b61a0c5f78ed102e2031c165914b0762082489e913918a2302c5338fdb145508266598a64818f2fbc0b88ed11022011426d86ab0d4e0e245d5809d01ae172c0568def21fa006458b90fb1ab2236c06383631686245449d80370462258a0b8c811008a3cb43a28c411c45032e3808cee80d32f643d4804509b61aac3538811019605c47688209071e37845988b9d0b8e0ca4034880b0602024428889af23b2150430f40699bba26dc3e982e1012203b465b8e0700d20b342294329a0963d8c8758d591fb63912165cab5211229aa104c0070da23ab45324171808a0ca43a28f548203037c19140cb808a136c35586a710220e247968ed106a6035c8258f3f05d2032a06bc2e1083a1c22065d0fb1ab2391479f8ebf11b501165ec82cb17de035c02286831da21aac4088101191204743538209049a032c6f7841705c205c416b8b27076a251467b854319510ed620b8811076a0ecc1df844d0c5e20846b585dc876b2044644880d076e27dc410881c84130c2400c880d082e0b8413b820505ae05c63de88492295040616580d7008a3b4435586a71022019c3a28c41104a208c2e58101019637bc380841705c23aac75387fb09360b3c67b8d431c050406185816f002e033c70281990201032e0658942825325e44dc89f115c101764ba89b513da2b82022cbef05962e9460d863301ae2044768805d19120114184880d03fe08246de91470252106408e85e1096244c48a58c5b12f226e44f88aa3148228ac4b18a768253451c1e083cb13a501167688811008611cc40680450832105c6ae40459022010c0228945023a05c42f086310982) (ReplayFast.packedGroup 6 0x246a1dbc02311ca00dc37587ff10021be437b8469069621ac05890170b56246c31982310d2a42fa124c1430032006c00b8011004601042638d5900da43ac48a88e5006e211c0d98f8704920acc1b982410086326c19888010dee21cc1a5886b124e02c480b85ab0653192434942b38036006400b84fd015a0bca124c041098e356403690eb1f0e10040a188eb0032006c00b80110046239401b84fd015a434411f840d0e7a264c3ff86f718be25dc4358f3f1c8a3d2c06c8eef1e6616b432880490919050e00c801b002e00440118041098e356403690eb122a239401b84fd015a092479f8379204e09fc1cb8143065221240d983b7047e1034159873d1326095c3ff8977042e391443f865118210ede46f8ce708220904198432980da43ac00c801b002e0044011824904fe050c48a803709fa02b43e487cb19ce103c179c9931032052a13fc041098e3cfc8138d5906f2006c00c8017122a00dc4918d1f004e3694369884a849301b487580190036005c0238915006e13f4124884b109a2d4c0a187cb0d06248c6738d871b3a17642f783b710320ca2124c06d21d6356400d8019002e245401b840118be3d8c120840d081e0cc4673414380da43ac00d8019002e245401b884b109a398c5a987bd0f961a0c49f8ce70d1a1a446ce891b02860eda008c041098e356403690eb0036006400b891511ca00dc124837304820cc4008880105ce0bbc17982f119363cfc49187cb2326391413f886b19ce103c083834c84ff006c00b801904920044177892305ce3cfc6ac824100da43ac400873f19360b9402384fd096643f459485e509c63b347c140118082131c6ac806d21d60924120833106e6004400d8019002e24544728037100a473480e834b0dda1be437b840d080e236c4918ce710d6041413f8e4523263cfa198cbbb0f92155c3a0427f9ab20104263806d21d6006c00b8019239a101c491840104820dcc1a5804709fa04140588e45063e2f4c2f483cb101227dc7c183c30322188470686b48493006c00c80171326206400d80170032264c008859f0082131c6ac806d21d6245447284fd015a092479f83790c3e20040a589231a3e43040138da51dfd052e20a8cd306cd00466ac87ff002209fc0a584630e7e20641208f6284ff200c6ac8041098e02f440c85cf1ec5052e0088809100e0104263806d21d635640a5893f1006006c00c8017122a239401b827f10922eec42687bd0f96100440c8f6306e640746758ce7124621ac57184e304be04f479f427f8082131c6ac806d21d6006c00c8017008620644c9404390061ffc64d88472399004602084c700da43ac6ac814b127e006400d8017008e2454472803709fa34845948bd30086178c87e8e450d06367435a804906fa212442680110f7a1f2c2008f311f2a0a0c79c88db1b561bfc3cd80770ef6203439890e504fe0ecc5c5822c829701b48758d590032006c00b804709fa23d463389930d062064594833080db13f400d8019002e070c72985c7125601b42c98023102a2d8c6ce897b162e41cc6b78d1b127d01b600d8019002e010426385c712561bb40a58b17100a01b479f88451ab2239401b84fd1276341c5a389331762264a499c6ed06e6090464d82f305e20f745d6855908b224cc3e6493b8036006400b85c712561bb40e18e5302962c5c4028d591e7224544728037041a084c4cf80231276006c00b801905de248c0368f3f05ca070c78883df1ca924ee49d8d6e933f18fc80b8ea10b5212043898ad3106d052e00d8019002e171c49586ed0296006c00c80171299171e00d8019002e37244c7894d0032006c00b899f0046070c72985930b8e367431a85a908f237244c78f3f00da2cb449f87a30dfe2fe439a851300ea08b25fcc7a30dfe3d5a2e3c5c70032006c00b8dc91fbe263a2e3c0190036005c6e4898f133e008c5fc89930386394c27e801b003202b400b894d17fe171c79f8d9d070e3adc7224bf98386394c00d80170032248c6e4898f133e008c2c982ef100a1bac37a8bf9127e1e8c59983f720b1372602084c71ab2006400d8017133e008c0e18e530b262454472803709fa02b431f9017204220c42d48185052a14ac56f8dc9124638b47f18f63048238941ce911b1ed6154c30b4dc98032006c00b899f0046070c7299021202e061431f8831052a239448a85930b5214ac441892f183e228c43f870b006e0e5c49d8deb08b627bc5968796933f2dd458b899f1adf006c00c801709fa35bc4c98b631b9138b600d80170032248c27e8cd917623cfa6e4c1c31ca613f46ce8b4b1762347a6b7c01b002e00644918041098e070c7298d59008e239401b84fd06e609047128405080620545b18b29066236746e490fd0d062d2c1e988dc933f35bc37f81c30036006400b879b0f9e267c3bd84690e6a08b420d8e2c9adf356449d8241127e2e0c3de841b1add3f8e1b483730b8e264a642c21513ce201248cc61b0a4220c232ac9190a5a307c32a829319093c9e65f89d70d89104e31c84129e23006c00c801700da0bbc79f8b69124507360e688dc964b20d43198c6e8c3f3934402892305ca10541b345c788420d720a5c80500da3cfa020c0190036005c02081c3101e394c0a58b311e7e3aec55b8023162e164c31f8ed1182239120a5c0410036006400b874512561d2c87e81c31ca6))) (q (q (ReplayFast.packedGroup 6 0x3b0c43f89e717a708ec75e4b8d90063afa2e3c5c714fd2e2e538859314dd2de6547859315052dae512859314452d8e505859314192cfe03a80710cf6368a07ed0ab05f605c407e8c4a965340dc5454b27832628fc1a98a53164e2adc5544b27832628a41b58241068e100420382a314c92b9e5f981ac93ef28cc50e8a4d140a00d452549f3904a293a1f7c3ef180927be54b8a25141a29847ed8a4e904b2a3c5128a3b141a2c7c53f45919476164c51c411d8b222ecc08e8bea8f77025c04a87dc8d5b287c1748a1a819f033c047411d8b2204743f186ad101e216c21e88248d5b164408e87b519762b9c0c9879d0c661e14408882510462cc42fa8389087a0a8c62b89ef0d5a315c4f987bb147127ce4f989f7147d27ce7388b170b2630444f98a10962f2a44584c8f51449047655b811c95ab109422847bb9506219c5114207832231541e18207050104762c8879d0326204441287b51766065c3dd8ff10f662cfc5b5839308a22b5408e917a95ab3fbc593411d88a233dc1a280111b66322408e85e10ac22c243fd49f38e2e27cc26f4ad394da0ba452349f393e627de5208dbf147527ce6088a0d1b7e284a356c6ad151527be5198a53143a3b9c75f8a4c933f37a4545499385aa1142480c3c31c0a02422c8c811107620f45ab882509bb110c81941938e8a1eb426e8193100e2094221883c83271eb43a2819289bb1eb43a287fd12021eb43a287fd100e208c41d883d0dae40cc0ce859100ee13741528be0920330045c643a1901e3302132c55304ca230c48080870d220e8206bc09501ad263e3a38d3492f70bec210881706be25ec351885f0faa2b5c12581d903f2114c8a7905d0fd219b4372497b8d3e351a4bbc2e10846114a49dcb5121222eca07fc0ff14360dec5008e271276287c0038421086241fa49dca1b06f628047138369160105165158787145103fe50d837b1c4e0da450081e101fe0514159c93b1919051650081e101fe18cc50d8a2f028a113c20a8cd9143d051650081e112660acc008858701fe3fc40a28401084210e4518894d9a1a1fe20a2c19d140207840a284528567280407f81e1083e0acc2278453033a051615083ff060637d207fc1e112662534008841f0222113c1ae89770c0a17ec6eb8145033203fc00e824a92ef078478490d4929b07842c385ef0dd124ee1fb8dde8567078420f82b30ce61ecc41d493385c22b52495c1e1071a0fd422a909105c62ecc646891a924f078430286e88287050c50549238cde210a487c2ff121d246e1fa8842907f20fc703883c81fb0ccc07e417187ea2ecc3da87ed02e2376248ac83b1d1a20f2061d0e3003e030c8fb91de86030bfc180808e8d4b18cc30b40ed81da023a351c6a30d49243e17e830120b211b404748e58dfe1e6c74348df960614fc5fc46a58d4a0042185c30b011d236e2fc8eb881cf04b409780b101cd20e63e887d3002120a617e83c68a6f1dec3c185370a250ade40882fd1b7a0f7c1c78d4106720f0404983c7082a105c00880c5031a423415b81730bce44ac2ee46779fd611e45a34427884e3c1a1f7c3ef0cee325a1acc18113ad03be077808e83c70d640f147db8b26405c2d48fe101ba035481447b984fa397238dc7cb0812212a369ca5119d6298a359c42508460042349d06f21c1199607c86710b7d187e153822e8b9f20c455a45c78d0e2a0227ecaa915321a1c54744e38e3625d2263c809066d024e20c83c081231064008408f811e024c04880108823058431743b78f3e16343f94345a15e1064228432987263522022ced1102228640228a8b17c63aec5c98b9d0e8a28c45238feb18fe2aa2022c8111542167c0228a970b2618d475b8a4717b2310453e8c7715510bce543863f15250b062f185d6857728cc6678a1a85672d5c227429d870637d213fc0f900ed092635986b1002108c642482c11099083e1c7882a832720ec397853f171905ae2a085ba8287121c50440ad867235040c9406d8b7616fc2a089f2806f0fac41f803700da19940d6403787d620f441f8543006e0bf400e80ad1b4201dc6cc80c5213502b6038819b0b4901b61f5883d107e150c01b82fd10520a7465d807702d6066c0fd85a4806f0bf41f5883d107e2ccc5bc87b9032246dc1148838804720443ed87d9008210943598e4880371e34418401986420c740c282950575005e4d785a8802300dc00c801b002e00444c780231246011e1f28db4806f006c00b80190046248c6ac806d21d624fc47a82b2804701042638d59002e006c00c8011131e253479f837900da43ac86082e91b3a008c49f802700da398c87540239c023f14011890f1255004603690eb1ab20104263801b0032005c0088023006e248c13f91f922ae264a01bc1430032006c00b8011004601042638d5900da43ac48a88e5006e011c425884d16a61f2c1598373048247341a68043100227bc1a281b108b221cc2d489270c7e0ca2023c0190036005c27e80ad05e60104263806d21d635641248bbb10921f2c00d8019002e245401b840f158209041b98c67127e1ef41cb8143165e227c008802311ca0edc39f902d008e200c71d8595069612e4084804921b6096c1078852808f356403690eb0032006c00b8023205a090439f88490f962eec023891511ca00dc27e880513de12cc22c846121fa16a47178231199a) (ReplayFast.packedGroup 6 0x6b486f863f16f217d472a8e0692f70e044bd4e559e4a30445d145f590363b5c4168709072617d2724c63f0ead17d641687091c9237c42fa90029c9320b47078e71028a39bc64d4e4585c641ba70cc38d218a03cc7f9844e99cb0bc47bf4c899c8a2a625bfcb7f15461e4c0944b7f8f1e1e1c02e4581a18a10e4672406596fe16040a28e190e120dcc707806506d21e148418173206207e43b8811505f6322421c83369913159416f8c890e9939163c38a9a9c5b18147844e1f8f0e1e4c4f88d349c333b440324b7f8b0201940a28b7f1745383654287871505316653b878714e916060328a2f0b0229145bfc3791da21c222c0ca2f00ca16047078373195a1c22409c41d083e00421b0c2fb06c11dc640c90e902e516060328aad02e610042108e631be101967068e0f0ee2381c0a2837717460df438483690f0a1604409807507e201945bf48138ee20514703837d0e120ddc7068e0f06d22e8c3c285811b8e2eac40990710bce41725d1d145147d160620e841f00222eac40982fb0b011dc67068e0f06d21e145178a1706ee0df4522870905f6204c5d1877121d2107c2c0cb7f1c323164808914f20ba10e42c085b50b6e45742a24e1990260bec11781ff10192dfe40982fb00ea0fc4171914f188e08940f1806b0f2a43ea3b8ca17145e0ddc52283690ee20fc47d347719c1a383c5178a1706fa1c241bb8a4516fe371c5d1836905f641c42f387709c1b38345178371142d38360a283711c0f284c3c38a109bd34314227844d03be379e17180769bbf1a8c42f4dd99bb206f400e4dd9819206f400f4dc9900e399a56ac1d915a936fe6fe8db392de1a8a5ddcbbb0f923b726d5c4870ffe1c64604821b043a085475a8875183e14b429385b109aa037c0254d9387ae364c4194da5a07a074a6d0c2150e3135261b782e7203934663e48b4893370e1c21447118e22266a5ccc389105526860fc822c87df0fbc4d081ad14c2297c01b8a6b0c7e164c6a48a07102231046d24b639fd62d8c59b49a19d3e0fba413c701011d188e4088e5e87df0fbc2f38bab143e292412083ef0bce204453288270206188c2ee482787de292412085e710222e744138c571a310fbe0d68a6107de298c52f8635134229242c98a6507122e6463b8a5c973317c46f343ef934229247688b991e4a0fbc51a49a1835a29846d08a6d1da2299452f8a0713423c941a085930dda315c4024da5982228d24d0ca630c6a1a1c2c9896113b2268401b8a6b182a30448854da19b4217c485d4da194ca06b45308a5f006e29ac31f8cab14b935261c987451a911ce640087390695367610a8cd31bf536660f0838708a535be7a18e369ac712346b1857a9acf178c3714d598ca644f269acdf92349348681e81d09a3f1a3481e86c49a1f1a3470c47578eae405a686c2ed01b20c82669c7ff100623fa666c5e51e35109e2f78eec8007000c75643079036009a0a5c3410295082e17f820a853b0c0c213417385f60a72078c30502e5023e078808e82c7058c047416982d2023a08cc119011d03ae075808e81d303a4047416f82de023a062c0c5011d05ce183808e815f02bc047401f803e05ca00ec01d02e5330651790db14f532a6512863f1445322625f85f30bb131fe2c98fa0979b03d43388bcc832b0c2c267418b832a062c3dc4c5f941a181c5d54c4b81a2405a602ce1f0bad300613d82d6885f203c124842f00812ff608d8e40841708a41054bf9a28e2a825f9c649182105960b2808e86170c241854be38bd63c022d0c7ff1062168438a4be1900e202c1b1820500d52e364088e4a97171bdc4af4b638206314a593c0f50cce16fa573c0f723712b1e17386ed06d6396255bc24106d63f0a4a2c1f90499245620d844e87470e8c55041b988aa11340dc89448d630f1c70282808b9b0b4412745918e8a2b9227ec69f19f50fbe52f8a0714ba287c01a8a6483271ac43ea8cfa813b027454d4171941a29fc51d8a4f20c6289204eca8514262a4475b8a40806f2dd404e803714be05c40c98a831472164471a4037806e0a8e20a82a2823b08d462640379da2047485a811d006e02742c88193150629346b38a5e823b02742c8811d09fa0fbc5268a390dda322a27ecc57023a164468a411d813a04743a581931ff62a0a166d0231f6d027676882cd02e202742cf811d0e9627dc27e8c5705ce35847a78a3689fb164468a82cd82e202745934171823a064c0b841438db20aca04ec389023a2e2c41e883b013a03f63398b56813b04741c48b8b10762eac409859f15ce3b5c06b8915160614ec04e8e410b96046c2e68011128a15cc3f38452813b064c08e874b0b223b5c55b859f0712204c04e80fd059a2b9c5c5883b0c6610045b187bd10a213f42d48ac70b3e121c0a18a711d6e28da5c5c7b30fda2d5c5cb845496c7167c573883d1076245421c8ca882230044088841f1c8127ce0e290cc8b233b445b185930b222b9c5ba8ab7032627cc01b89ee96c704745738b7503262de45b184df02e30e3c1fa817110792d8e5ba811d15ce16448308a4d0e962e2c5b58ed116c60dc4687459195ce2dd476b8b63023a2dac0c98b791022200c1c4809d01fa16441bb8b3b171a2b9c5ba8a7f1352278408e8b6b03262de410d83770e962e2c40187ff105a219c38c831d064212145fe829501b6358452f88030ffe)) (q (ReplayFast.packedGroup 6 0x1e1434390df1da220445ec8ebb0bce00c45ce8fea81b720b405a80410e1102d60948683016a1ef467d8129016a156c0858e0703ba20b406d8c8918b239546f8902303e61a345bf864f1b223e6441a8ba3030606148c98d6d1c1902d609486830216381c73881dd105a036c6448c591dfa395439e873b096212d405a8df1047a07cc346884b0f0e1e4c5bf8b7913e236447cc89cf11362e8c4598e0923262c7470640b59c0e070c40a80b51c1a17a42eb41298216381c0ee8e710252070c0e680b50f7a1f5c706873b049217a467f412983ba20b462c8e711be234640ee882d01b6322462c8c151be208f47388efd175204a470f41cd83ba20b406d8c8910361e140e190df0c721b042ba85768253042c70381dd105a036c6448c59047a21346c4840116f2383c1818f36821739c40ee882d01b6322462c8efd10362ea43c281cd0f0e119c0858df10252212460a87bd1c3e40f468786c91be615d46c7412983ba20b406d8c8918b207340858df10f0e119c7388efd17521a3470f864f039e20d40c2814500ca2f92085c0db03ba3164644882d039a1e1c23387931caa070c86f881502161a0c3448fcb03063e6412e81290faa217c20084211c1e0dd41228e248217036c64481c303ba37cc40d87850d8215d4085825d0faa15de3a687f288cf3224738882d1a3212d42bb8df10e76070c2ad8df30d81073673881dd105a036c6448c591dfa2ea4551878f047a37c40e190df0c7220d423381cd010a1a1446e446795461f0c0a241cd9546077441680db1912316411e8df10386437c31c88350f1e39c477e8ba908ce07343624467905a036c64481dd18b208f46f88e550386437c40a86830d123f2c5bf8f99030508f6551878f13da39c45d48e551a3239bc6268c5b18ce398c68182bd096635944e78f9919c107760ee882d1be2131406d8c891ce22ea472a8efd091e119c55189ed0f1e319c6268e6318b61a3415e8d6510e63e6447b823d1135119e06d8c89105a07746f8848f098a2ea472a87870f2627c410c903d1a6a193c0c08834843307cc24784670d1a34d4443864f120a0862233cc15194e1b220eec78508ce077440a8fcb0306036c644882d0386437c31c8e7119b22e8c12e87d51a12352c42f8e0d087a164c854425d902a0972233c81503ba161412ec6b310b9077606d8c89105a070c86f86390d06042c2ba85630d660924170883507961b1c228410b8f0a25bc12440db8f0a042c06d858f1b661e1406d858f105a0774028810b0d06206c6f888490f7a1fe43f9865705c22bc486f84671c1a41bc2fb86e923c2077c00880770ada376a06dc10b18b21a7c06d410b8f0a20b44c981c31a8e437c0858e590022076456a83cb106a40843198d671c19042e085882d03ba381c62c899305b20514032804904b609047ee8e0e821720b44c981c321be07747038e71175239543c2858f028a019408582d905c621ec70690210c7e164c12e8c11100a2e8c4bd8e0f04820bbc12d809f214d042e6a38e59002207640858ad49327206c7388785105a37c40a28efd1776036c62c858f1cba0b8c32b87fd0f7a2bc4424884b0e7a326c86f8e67047e264c02a86451f2e226a72ec0db18b2163c4168e711be22eec0a281dd1c0e206c3c2887b1c1a09744c98e671092119c72e4e6790361e140d986911096397686f87bd1b1f2bc43f94c918f1e319c7318d6518b5264e7388efd175239545bf8e1f0f862a8a12ec87b1c1a20b40ba807701ba405c86f85eb04b921ee8378fd281b720b40328e711be22eec77e814503ba381c35b881b175239543c284c500921d3406d82d905c60b84705825b03ce090411f89930fe61ef4424884b0e7606cc5bf80551eaa248444d82f710f5264e14985750b1a161c759807700221c4c0ba819f00b9036e0ee8e071ce220b46f88bbb1caa1e143fe87f512ce16343de82ad05aa21244258c9b0366383c5bf80db17460e046f445558c8a363a0eec1e10aaa38340ee83991cce36c417186331922206c3c2874d106a1fd44b383cb132532462aa8e0d03ba36c42fd8dfd0b0e18cc73382e31a8e004460e8ad483bb206c3c281dd0d460b8472e41dd8f0a078434185551c1a17ec40d882d1be221243de81dd0dd2210632b906e83bb17ec2c6858f0b0e1d346eb87f505c60b8403b8011038a07722aac8410d06047c3c2882d1922437c05a858f0c0a36fc6f884678b2618fc72a8849109a08c42978615035615542338b7e99231a0c40d8785105a070c578869b0d2e37c400882e1194a1fd2420c1e1023e206c3c2882d073202d40e18df115e2210403a82e312ce1fd467b87bd05aa060c6cc8ac91c1d210608f80b51922210205acc59105a39c45d490df204218fc2c99017100a16a40c280b5062e121c0718aa313da225c6154e67a0de36c272ec96f0fae163c3a687f49cb3161c6844be99e4a2e8a193c4870c120e4c2c98dd71fae03442d74041901e43fc0c9832700811fa60ec87e90b1a0d12233c0550c8a20d40bd86190c2e119c2aa875309f626e45f4418394ce1e1c53240db87b2036c41a818317cd39563c8878d15452de63c38791137227c44bc80a714cd2b9635586a70021259e3fa85650fb917d65bc882d0bea37c40a287951c1e1c7e47a8aa28beb17e43ca85f512ce42f4572869f0e3e3fac8258fcf0cda32f25bcce0d105a) (ReplayFast.packedGroup 6 0xba47f488350a5a18cc7908dcb1c42054c4b68a8d1b220d5c615878f112e22d460f893d16420c7c596859f1ef202dc23c84a301ca29c4447800d002a088249ec30f08cb0de407f43578386054c5468d9105420f4441a8e21101e372c4168f211522252423286ff12da0f4441a8fe90a5a1e1421982e916420c7c1ab8293016e129424e8c1f0fb6228c49e4949901e070c1e8883502a62a346c8896d054238847f4852d08660ba440289490d623b624a4c1c3152211961b79115149d054e0e182a107a220d4710880f1b9620b47908633169625241e88b4b12e226c441a86450b3e3fa4296843305d22c8418f8293110621fc4618897130e2014375898903da0d5c23c84a314e6245c36386af009211940a949179cee1d6448b49878c26279c0f490c288cb1194268494986d20dbc1bd8a51141e10846fb480f83861c2c150880f15262a347f480310f9e0f4441a8d7b0c661e141748949130e1f6435949878386216c42f88170ad2293c4c3836f1ef125263bf877904be201c65a83a4922f054c1d5480f83861c2c150843307a20ba47f488351cca2d2c018852d1c4219144b887cf10fe25c44d88c2714a20dbc2de8e9119090a864a489171fd200c415083d1106a18cc40749898526439c5d4480f901e42f43e7885b08022e1c12f83511ff1252602283d105d20a844f185f91f02278c15085f91789245e74f82a08a37020c0ad42a1835a0f4417482a114fe3b445068f5f14490a861508b9515061d140d08b7315010a861e882e90dda20141508a7f16d6086c0bb8322854333642c983d1105a0ba418783971e42184c06383a70802137c65482a1166a0ddc50544338a36278421989f5122e2c844e6821b1d3e27b248bc91713fa278c3ca89d50c460db44e44917981e27241bb89cc8867016402a807b00fa015c03c843300ba262c4e644339036146c4f083d105d20e5c48b89e51fd220d43c2863315e210cc4a485c288670344191820d223e1cdc37f8432922f0f445a589e90a3627841e882e9122e03447b08f2a922f245c18f494988f2128c3ad491786f22732387c31f01a23caa28dccd90b3e18fc4f2851b035a27d228dc63f13ca19244f483d105d230344e4851b0b460c7c48b836f13a9146e17483d10c7e3fa43c2881b13ca20144a480d90646083438789ed15e2146c39b494985d220147f4807b00f201544a488a71182056c0fa90c292930ba44028989129241025d4c70f1fcd01fe25185f70b8100ee1bb83d1123e2ce41878f151e3222b45d4807f00760ddc0e9812c97531adc0038b4b038626b222fc45d08bd2e8e2958529106d2e6617081e10852114c7f890ec8eaf2a2c55a863f13fa26144e28756971b0bec84190311be92dfe66c8a6c96f3011451883791565267e4cf872e96c7296c1b98a30862f0c5c3b743b598360ed2577c16d15dd2c1e180880c95ef04141a54ac78be62bc427849ff85f645322e7cbf90b9d209e2f281571eea17046e78051011e01dc25e8826939f40fc087499f8e0203a24c9c6f305eb0bd4402441190160b9457b4199833a06642088511019d25ee0c08185025d03ae07585c09283008438387da91db1e3464848dd8b12128427847498e923b8246dc99f0b511d2e2fe874b1d7121ee185880c904f14ec2744227844e01da3eec49d0329083e07b833a826b04d459b4045841e011233bc5e702163faa254c5e7102242e42ee81c50951083e3ee810b1462291c3ee88db0e8a2aa410d85f9041e19dc31187dd9e4a291c2f6820f1462204474d8aa911c231f2303c0eb0b7d180e3038b8c89cb07641a241bf837e0072107c74b0c06083c5838b99148e286452d8a310e96236c8808a8b163e2aa2150cb0707260784229844f223a0a8403b819d03321ba47eb84e51bad1f6e3bd87810ad6144a3d8ca3110ce2aa2094c5e7197a04a42e046b98d721c62399c5f91739031e2f385ed018e2fc2358c3d71f223a4a19dc33b045623b42e08339093a0c0219dc33b0d620cfa363c0e500123b6a358c80b22320c02342d0dd1282436a304c703104d17d624e87348a731ccc39b87030e022efc3d883e302c61ac2255ce332102477a254d08720ca12a42e0446783320f12217c64510fd0c9e2f68e4a857f01dc83786df0a7216ea11ec23d1b2d09760ec8010847b108c21280110d4617b42c391bb2005077631f87da83ab283406f8a7e839b39fc2e04193a25e1f720c1c64f1069051640c86a113fd04a629f905e81b71cfc15f873a816b07540c9842e806320b405a87090062179c06d8129174620b405a870900622eac0a280651c1e09047688b62825320b405a87090062042e40885e7173900c641680b50e1200c4706838f035a437c2c9863f1ce242a206dc82d016a2f643844031905a02d43848031008237c2018ce0d105a02d438481ad21be164c31f8031108a036c644810b0e96316463b84aa821720b405a8709035a437c018878510921ef43f985751295036e5d180db105a02d438485f51c1a06b486f863f0c120c9c62c40db828a20b405a87090bea38343c28e0700a200d462c874b0b1e2f3c3018c790fe638743ee4031905a02d4384868301b637c40188e0d035a437c343863f191217d463c8f2518b22e8c1938145006a381a018c82d016a1c240188c890bea1e542fc8e0f028a2b1c5f44031905a02d438480db1be2)))) (q (q (ReplayFast.packedGroup 6 0x29f46eb8eb3143207842fd80bf828e2fec0818c3880070f441748153000a2de418f80d105422acc518898b15520c3c00380d3041a2a5c0018ba3017e20dc3288525151601fc7e68a7d0bf60c3205fc78d055e2aba001c153000a0a845598a31152e0f441748b79063e03440698e51061e001c4e28433017e20dc0018f131515000e0158883125e307c1088eb501b22014001895e817f034c0158153054200145598a311ca210cc60f830f000e1adc1e882e916f20c7c10889c5123a3ad406c8b8b1009020e2fb8f088103161c6fe403b8d420042002c2a1000a26f401d80d3005610cc1e88fe9106a0a4c2968083017e2e1c0f4808104363b643ac80d300563fa41e888350a5a0a4c2198c1f02a60ba418782f3100a001c75a891681033fa41e888350a5a034c149802b086621fc15089bd05d226241ab8081100902fe069802b1fd20f4441a852d052610cc01d8005010621c446988990542047c1748407004e26241bf831f100a168c09d408385420f4441682e9061e0e5c0ba864f02fa360454e83a706d2078420087a8800b0f441878835000a193c6c0810101fd001600289e28103034c7f4829307a220d429684330056220c461887f116a21c445482e9044230f435780bf02b6020c0d5870e800b0c3c35b810101fe001201dc03b02a60c3c003403b81a60a8421983d105d2020401d81f5142a083410d8aa51ebe2a1c1bb831f01a2247c6c2828902aa20dc3198f2a855f1e6c42b41558f0a1e340aa4289950e26f4015895f1ede3c4c54941f5854200ec51641559c522aaa01dc6b707a220d4080803b1b02001201dc30f01fd0016174843301a600ac1e888351fd214b44c488050526220c46186b7063e168c48e81f50c2600144d4803b0d5d04060698fe905260f4441a852d005610cc174898b060e0de45e5831f1b023b6414485a30201020635b80d3005610cc1e882e902aa3fa441a852d052602044c5830706f236043aa8ed881030a84040899103ea2bc450641f581a63fa414983d1106a14b4015843306ae10ba040c0d31fd20a4c1e888350a5a00ac21982e906f630346c281f5123a21fc040835682ab0a8450a8a2d0542034c5788a9308660f44174821b06ee2a946c2891f0e8e0c8c53c8643106e149c2908155096a1a3c3e4855c82ab0a840698af105d20f4410d8aa5152610cc1bb8d85123e0c8c32188370f1a085c01589bd04223dbc43588c10d5e055461a874714f201241d489df084a2e1c157825a864726f40158f6f12bd07d60698fe905260f4441a852d00560a8421982e906f6361448e8611004e39ac4c48efc830f03242f041018c262472069c2e903ea10cc1e888351fd214b4191802901a61c2c0c381010f6d0a267f482a105d220140138759170d040617483d1064620d40c38fe9166a054c1508289119a0eac0d580b308ca18fc080815b114e234428d8ab3080e1b1a28dc3d1127a2cd2232c3d1166a0c3c23282e907a20c8c7f48289075602cc4668835030e2cd40a982a11566101c28d80e5112a233c363c02706fd146e15083d10a362cd20fac2e907a20c8c41a81871fd22cd415084330b4602dc0fa8289119a0eac0d5861302b6229c44b86c683eb02dc2d181870a5a00a443888990d8d034e17483d1064620d40c38029166a0a8406985a3016e07d4363c0e506f6146e1bb8a2c83eb0f4441a8fe90a5a054c21982e91126226445188711cca0a244668aa90756102c309815a81a70ba41e88323106a061c7f4852d00522cd41508433100a07d41bd80d3137a2a947ec87de83eb0ba44028fe900621d3c1e88323106a061c296802902a610cc28d89b515523b6414488cd075602cc37c86f710da21bc4548899118607d481080e48a370f4441a81871fd214b4014843305d239946fd8871110622a444c88c30d8e1abc31f851a922f1adc48e48578dfe447a28dd02707a220d47f482e90b460364402815b0356146a0fac409081607d466a451b970e2f2c28d81f486af0f4441a86451fd214b421982e9130e0d5a387c285170d0d5e4c4880485e710cc1e88fe9106a19143878c2a82a7070c21983d105d23fa441a87850a5a0d5c3c782f3127a2cec590831f1b0230ac031893102a6215c48b89ad204226a248bc2e90e1e29fc2d180d91ef9215e3c7852d000a3aac38785a314fd054e0a98fe90f0a0d5c179893d00773fa42cf878f07a230f441a86330a5a1adc21982e916762c8418f8d81123a03446158e770b7e22d42fd870f000a00e44c8803b04411c3e296843307a20ba437e898710090bce1e888350c66054c0e182a105d20bcc38783691fba295c1b68a1503c236c4407c9770d451ede5968ed88dfb1bf43c789168b671f5c3518ab90faa004439885b30e6910964de897d15850d5e0e182a108660f441748357084a00c454889b912f22a8c3db88371642190c322821d10fe261c682442582a61f3c6cb840108462e1c351825f202a21621abc2a107a20c3c212820d166a0d5c3dbc30f08ca2aaa212c153101e109421180110d4639642c387d505c611043f986e50dce41bc3a388570f6e1cd242bc857234e11ac2b9480f82a620b44078d4723e2217c3ea893f129216cc55c87308b6707648a581c30fce1f9456a86e50dce16cc8a8494995721cd2407c69f02a50d5e37f87cf13461dea0a9c80f03860a8421983d1105a) (q (ReplayFast.packedGroup 6 0xfd452c8059079643cc41a405985f20dcc302805914b20eac52d838d03c20e643418f0919be320c22743ab871a0eaa215c38d03c21a8c211844f079643142c48cdd124d0eae0f0880f07310e9e01c82f906e607d4526830108ae0bf467882e512ba13141d383ab14a234b41978593149e17cc1a18f99084b070c3418dc114b50eae02a8039074e0be41b981f5149a0c044ae838d023e0784302858f07323c245cc8dbb1c92293a0fac3010bfe07d21d3c2f906e60e7452c42f98be60be2197c0550c9216a477a8f99106220d4295829522650be601c805505f228744aa811f0716288c1978a31038628941ce8e49145d0e761fa893b10790c3630281e1061a3c221c5c30103eb03dc0fa432f85fa287c675868306850c362c78dfd173200ee34e803a80b307841c6805885f312bc1c6832f07160e9c17c8a2f17aa0cdc84880d1044a01dc5f783ab073a14f42a18927144d0be61d3838b095e28a4511811f0dda10940e18a3117760c3401c80551452070c5188955106a20c414a878500621c7417c819f143e0f5469a442580aa00e451189551c9228921d3c32f071a0ce407480d107160cbc257838d066e08346a0822f0c3e0a7c1d343ab96d6289451190170b5628bc319891a874f28a4376871701a6289c1ce8bef15b201921ceca23144a2dac745438b865e0e3419b8339045208ac0748cf906af1c044c7432f895e43141fa8a2f0796288c41a86330c9232a451381e10b121814197430d8c661924513803f83c238b201ecd47002100e601c8811007a00fc77e86eb0dea1bb44dc89b50f361d043de874518821d2475d872f0e62469c4d1877e819b32b4408838516de417201cc9bd007203344e2430599d210c412440cd819a26e437a8efc819b20543e787d90d66216a01cc0cd133a00e41b98994807300e44ca40cd861a0d5c1ce89b1019a10041c583051bea26541b4803887170d5c04c838b13290e7634e8426819b00f401f8c5b13722eb45b389b5019a26b21c5c30d0072092c1bc908313310d5e4ca803906ae0de417d899886af0c3401c8369102637d2186c991132a0df401cc03d007200fc12d8743175a1d0416c89b9136a1ef43cd87f50ff21d1c4d2857509a50bce2678f59093a03c2075c7030e0203aa164c2f11ce50abe1ce884c8543297c535902114c10a2613e827502d2057c2838076820304043ce8b23006e2a9441d8b33024f237c5ab41018f3a20f401b83e514d22fbc0528e01150e164c3ce8b231c6a290a063c6ff2031029601b8a928147194471b40a18f5a2d5c491409f8cda31ba040c16300ed01f63c281010061015602a89cc80f3150c4a6405985663c2202bc6830731015606389f500ae0df44e4837313aa0de44e8830d06d2015440c9083022a05cc3b88b8d046a2f8420081f9055e27e4626884d13e21a0c14485ef0101015e02a80590f7e27c43de80a3013e015c4fc825b0482275411a881900f20e044e88b7d00061e6c37f89d9060610544e08ae30ef2414c1b3811904f61434008407980f22724051809f00ae27e412d824113aa08d4782820d014201ec4ec800313a20bec1af83630206049c068901080f70c0c85640798146027c02b89f904b609044ea8235070e420c58089d10006276202cc05510961004051809f04b609044ea8235103201644f090f91392028c04f80c713ea096c12089d5046a0284179812d01be040c4e882fb06cd0166051809f00aa096c12089d510322124341884b080208d442280a11d622724096810306ce176c18182fb0bc6001c4ec405780ae27441fa80a3013e096c12089d505f63c1410680a1066e0cf41c180d10541015e1878f0516fa0d5c10689d500aa015c4f490c113b21dac4f2868723d9015e06389f500ae272417980d101be19644f040578f5a015442285ef022a015c3ad90b31dbd015e3d6858f0e8e3c047548f0b059101561c589f9018e27d402a8369061a0de41be89d113922ef41fa90c9107901561c589f913fa2dd44f08fc100aa27a431a80a3013e0284052825b0d8609043418ce913a901561c589f913fa01e403d805700fa015402c80c713ea027c72b8fdd17fe27444ea8e2700ba09047e1438b93fa031c4fa838b13a20e9c1b9837d13aa32744e443a7871627444fe80a3013e096c11a824113aa07f640b82fb03f90e2e4fe80c713ea028c04f837900060d5c12d89d913aa08d42158303102e0d9c4f98fca818f031c01b89f8818f028406389d117b227743ad84791da219dc4e489e106ff037c5f343578146027c1b58e74818f20445ce8f25018d0c8e24a85ba861b0de41b989d105f62752179c09f01420df409742af86d22ee2150c12f13910a264f491ed07161a0c319863913ca1b8458340c793d2031c1c54237911237620fac4950b8107a655a8f49168505f637f8cb082b70bec82841558a9a1b120a3c1d90db6040641c87f881a70e3421440bf84ea0f1a03fc07720de2e42002c5f91d39000e1e882e9061e0a840a98005156628c45bc800713160c7c55480d100062ce411b8a19151607842fd807f1bae02fa001c3d105d2054c0028b79063e03441508ab31462262c55480d3042239441878007138a00ac2198003020221fc4f38805028e20dc319863f1e562a2a0a3c6fd1db104063068b79063e03445d18643106e149c08088db151504065bc8a3100fe) (ReplayFast.packedGroup 6 0x4fe6838aa71512258c8448718827325fc29a8940826741bc13f9076826341bc79540b1a3ce29a2046c7830ad214da01ec38d061a00f202cc031106100f6257808d00b2131417c81f5007a0f2c86283df0a3204cc38580391e4220d454a898115122a7c53590070b260bbc7b788050b5204c437c80b11c9d04ce1e58f21106a0a8454a8a89154e0bbc7d74131906a0d2c1208a2e807b0e34098803d097a04fa01ec38d0262131c19f803d0be617740998139027f0c0419b4139892613a42988e23066d04c601e8075071a04c4117835706020d62098c20d007a12bc17c81f5071a0bfc11481fb03f207fc0988139027e1744406413f8d0617cc08f813f029209dc2c58b0e829311e42a085330f0239c489d87192046212209fcafb049104e617f8fd0826307fc0fd822905fe31ac17c82ff03ca00f403981f5095e023402c838d023e04c400e83c702720e4425883a68273047c215844f0f3e46ba098c5f3023e044c04983af0bb100f60fa85f3071a0b7c01e813102920e740eb86b51c3a04e409f8b890bb9052609882f903ea0b7c01e84af0be60e341a183a70bb2044c19c833719f203cc099820d05320a9c115829f1bb213b422583c708f2301c21a8b8f1ce244ec38c8208826307d416f803d0be6023402c838d096212f425f82dd0292076c03b81310bb62e2421784c6826304c40878225067d05261c6811f0756410c1c881490226004420b82e1089505260a485db01e6457c26342dd871a1ad42e981d7038e052422580f31bcd00f61c6803d0492108c21881db00ee0b7422644318492108c212c38d089d0ed6647822e807b20542f98cfd169a00f216fc5f3073a076c0eb807705be0ed467e803d897e00f21dac1db00ee0e3412482dd0846113216fc1d703ea023402c838d023e1d1c171844d05be1ad400883a7082e0ebe258839085bf17cc25f83a7075e0a9c16f43af867e131c09885dc874b37642ee439d83ea0be425785f3071a0e741a1833719f20a7c22a439d871a047c34182770492108c2274277889e10044268757152d07d640d8af10be60be413b839d218a0e94219808d00b20e3421883ab076a00440fa82e51012177408182e119da112a0fac38d04ee0e7486285f305f20e94219843107560ed400881f5095e119434182e10896100416a83af219601da1d7c1c300e2306c1d78d7d0c5e30c423a8e15109a1092232c433218a0e3419c8cf922ee3bea1dac5f3095e1a9c1a183b519f110c62f98277073a43141d28433095e0e340109043095a139c2c284308867044c35585d88863004417084548857413c14384259be2173a1d2c1c30be6023402c838d023e206c25884bd15e20c041d5904307222bbc1d2439d84ee0e721d5c0e9021e05221cec0750be60e3440d8af10b160e741ef82fd15de07d41d28ae509ce14fc905439d8b16206c57881c30be6023402c838d023e0e740a483ab09ce12c425e89cf07210eae0398c190a6614fc317439d8b16206c57881c30be6047c1ce83910962139c299853f23690e7603a8073177e263c250838b0e6d0e4602a80391bca0e441778ac919d6101c143901d0ab60024721439194ca333c50f428780aa00e41778ac919d6101c4e18ee9203a156c7218087017a02e446188051a4e0eb4143875c84ef0be440d81c3011a0e340ed81d715e209dc1ce84b1097a12fc180801105c20e4409f80e9208637941d5858b158e150438e87f712d6413a1d5d0c500ee089419b4391897a0c041c6886503ae12fc00882e1097a0c0440d8af104ee076c2f9838d0b160eac21286830bb604e456385330a7e0e42212c33903860f2c3fe8d790f0a1ef4424883315690eae25f801105c212f418088070ba2263c4db8863206618aa1cecaf104ee075c2f9839d05c20eac2c584e70a821ff21d5c1db0be612bc1c690c50d0201dc1d5833f171208942ee81391832043c70884ec875717cc09f813109da17744038b11180e46d21d3c5f306861764098833884ef075c1d28277073b2b940088585073909de17e83df071a105c7028d4d04da09ec13b9127067205bc2c5813f190e44221d2c2fd07be12f425f8011082e38146a6827702dd0e762f985d915e204e427742f997de0fd425782f8871707fc0748701045d0cbe0e1838d07be0bf45b4841b065e22240eb801f003a0d660748338865f0f7c48a42f996a2424441f42c3807208c460a8f26843317fc10c42af804241620bdc3a5075a05ec0d441f5882e3534161844a811b02340fa869505f107d652782f900aa0234302839d14b207d441a83cb043229342c9895d061e1a0c21586150c2e296c157900485f30e640464219871644da0fac08d0c0a07843198f08811b0e7404686331d0a43ca046c03914a20e7452c895d098a20d41e5808d05ca0bf418081f51492115c52683d5065e164c52785f3084a0d0a046c38d073a296450e913721e6294401c8055149a257408f8e49149e070c52d8cbf106a30fc3c2881b15e2086202cc2f906e601641d3838d075644dc0468a4f17de206c1b98a510386296c5788a4d023e29648798c3f106a32fc3c28219867203442d884790a560864821899e8433015401c829512ba131452990d1043240f41ac442f844a03a2046c2f906e6016452883a7226e29341c686350b2616ac0468a5901a22f52046c08d202d0eae25782f906e6))) (q (q (ReplayFast.packedGroup 6 0x167c01a88d3008a1a1c2c9860d02a2167c32488110b5211e46ff8c4111da0e4c633809c82b302cc0bc815882a32f6446986491b6e05c447d804511a61a1c67583ef10921ef442684010b26192448a86150c2e20c441a84f302a21e141e58cd6922b40bc6558e6e91f7292c6558a52806b06b401a48d397b2234a476c8111d9d234e76888d3147a167c4088c41035a05c45f8859321dd237e35e890491a7167c469903b141d0e861d0881107122e9403d8b850ae22e02469c1ad02e1222e1ea84348d731a1c67545f18dde3022194ce711629029601b802f8652204401785f1111606b40208f21151202942c98329182244122f8c3290be220445ce8a44870b05a41e1432991a63b5c4458a890082237c05285930652422450b83851f3a29121c2c8d3070a222c544804111be02942c9832921122a9c37686b891b7236c54448df911606b2469c8d30bda222c0d68329154e29ec4458a890082029446dcf211955234e4458a890652234c844912d10222d72469ca59142e222c5448329154e20445ce8a2f163e2912445c74b0652188c445867790e6179c408867710de208a468c5850e31233e031890c86531d14194804110221d145b88a1716623aec5228a89035a3c84680803491831a4442848b583f2092a42eced321f5216617f8c6281c31ebc85140d981b203843d447d586ae1f7a359c85d10b21f543594893898234f2444c80105d60bb438c800f20f919e633c8bb29057128c0758bb4904b0de4718425184a21dd43e9877a90430b6c399c2a111950f4613f8531100906d60da81bd02990d6e18682b79bae3eca0b8c041014b0adc546889302e20fbc40d80a5152a0f441748a2511122a3c15b8a8d06d6293c64c837718bd05c639983e3215e0adc54683cb06b628ec4128a2511122a3c40888b502e2110c410851d06d60b84125807b149d0dae10d82e706d60c72410c7e70bda20aa0b8c79f0b1a28944448a8f1476086c3fc87fd1072076466d84530726208404f8170916b42bc3cf8419082e10e441c84e48e670d6c51d8a2511122a3c61188250e6622d420b827b17911cce15b8a8d104a20e420c81d90e66114245ac2b7151a1394399c2d906b628ec5128237149e0dac4448a8f04362dda272c7f90b0e16342728010871f01d417182751282461211bc81107122e1420a82370a290d6e44482b7151a02b617e8811071e0f7c6de835b0e6602b2412c2b7151a2094449cf25147520965488889151e224c54a8c6114490ade01a8a7f056e042c51d42b7806a29fc4088e5f141a28941bb8889151e086c5c98a710092206c0528a9512da39946c88fa504ee231c7d44035806a167c52788891da2209415b89ee806b167c76b8a0d11122a3c512881107122f645388487006a28ec4d5905c90e721cc7fc489b93462b72391c7010e062efc39180ef02c6170c7f883c291130104444489390360292444c74510363aec54988111da231045498f2d144a293c120804502e2083462688e51521221e711830a91070bf47fb43fd83360ff419c488186b222ec123487f86e22bb243ecb57108521ce65e9001166d21c6078811900d521be29f8fcf0951216e42d84fa90db23e4104486b811e16fa432c49d061506e65d9884319760b8c0dc485b91f60e4219dc0f7070617a419d48579f7e453a42ac0f90c123dc403b48538e0e1e02354c5e3153d085e10b83d70b7918868238e0488e70a4414bc189086506660cc802102da025420c862108e620243558ae9052e06dc2f04297883205b4355862b0cc6380c79182970689188620c819902da14447a29069213e09d470141c592b62aa20ccc16d03323c8c18584191d490666354830b038e071431081991e891aa604b86ab0d5106660b683c31d4a142440f819900ed205e0b7862e901f02c440247df8f1e1e3410447d99c4e28b48078a568f9308a45db47b7874e0d623d5c25904b60a2c32c46e18c2e185467586e08f530e74104476b86ae0822164d06f02d601da01cc0390591015602a8ed88ebb00e402a8daa8eb700e402a8e488eb301544764757807201544ab47558072015444d474980aa00e469a426580720154132471d80aa00e44af470f807201547aa41dd807201540ee46fd807201547d6465580aa1952370c05520091b1e02a80391bdd006602a8018843f015410f46c380aa3b0a35ec039178d029e02a8039014d1abe02a803915d51a3e02a90088cb300e4429461380721eaa308c055007224822e9c055007221522e7c0550072253a2c4c0550072446a2c2c0391fb1157601c80551681154601c80550d79153602a90a68a830154852453d80aa00e478e45378072015471745318072279a19ac03900aa0cd2292c03900aa154228dc0551ac913b601c8e3a89cf00e475a44ad80aa3c5223ac03900aa3bc21d4c03900aa0ea2232c03900aa27aa21ac055007239aa219c055123910c601c80551c7d10be01c89d682ff00e402a817e885700e46e0442380720154721400f8072003a1d7c03910d90eae01c8c34874f00e4435439d80722b6a1c8c03900aa2b021acc03900aa339a1abc0550072221a17cc03900aa21ca16fc03900aa2202043c03900aa021a16ec05510e10a8602a888280c70154031427f80aa21fa13bc05515bd082602a8c1e83ff01544ef41f580aa00e443e41db80aa2b120a4c3df0125) (ReplayFast.packedGroup 6 0x1ffc8418819022a05cc11a8bb108022a5c42686831579078e07b8a7f053e078c0fc8dd701ee20b47d98f20853f03dc53f81f91bae41147d98a8c83f31dc42f984bf1575078e6ae85aa81ef03dc506833b12bd03de07b8a8d07020bec70b8a2503c629c40fc820d053e431442b807702b62a3c6a082a7044a0344299808e853f05c4549817701ee2a3451281e314e201240fc820d04b208d40fe8183152e382c158811f070225b428c829f059220d431984a505f6170c06888190d090b2616c830f07960a340db868f04ee151c6c38390853f1464158820d12da2a3c58d828f1041060e4bd818283f301240b88a9302ee0e0417d896d066e22448c8914f079629840688519106620d486e812f0f0a040c35f86bb17623acc54b8479109a21242008f3d1b92029c39a8a8e83c70e0417d81e3066e453c1e581f883c7078c0ad83cb218a07e641a849f1eed078e1c082fb03c607e40fe8a9713761004409884d0d06206487a41e38666023c24a81e30456209a0f1c495041a03dc08f8a8f045e341c14f8a910e0a06dc25d8d3c836f0e0417d88130896078c0db8095116a0d7207bc38105f6385c51280f71e3e056c19b8a0d00a2034410682c922c2215c03b808f0c3e2a3c6a0829f0bf614cc538849507261fe481a8ea71bd114ce0b88a93070205dc02490db1a0e08d454887050a6517ee0b88a93070205dc2fb8d0714e22a4402490db0e0a08d4299c12b02060d74409850d0f010b262f1866d07020bec70b870d03f608a45479075152219b403a82c90b7614cc42940f7870228941f890c520de03dc506813101a2178c2dd849f14e2178c0bb8049025e072c04f40f787e241bc86281e101ee17ec66185c5093e375a386cb7b10d508660f085fb013e330c86282191bad05de0b88a9302ee293c1b98a2482ef05c4549870d02ee283415b89490bbe05da386c37d144905de1b48171152628941be8373141a293c5808957151e25240b88a93144a0df41b98a4f12be29fc1b4882d1e422a34822817710621c3424087910f2628344b68a611f32082435e81e51719257e50680f715ce46c40fc908292af05c45498a2506fa2834546894912ae0f2c8628fab14fe03dc2528c4492af25240b88a93144a0dcc52782fb06fa28341b4833704522e320bbc5a90b6203447408176929f361c4a6c6ed17761d224a4ca3b02e22a4c1bd8a0d06de293c1b48b011283000c530493f925e2a5a48bc30f045924560c2868e891b149c13b43af875e22c20f6c00314c2409c2cf8315063612343288917115a07b44718a0c83db25b40b88a93204e09fc47582a1116e0c6c18a89150b5a117c0f6491588ca2892246c00314c2409c2cf896d106216ac2d88d7710321654295903904fe28344758915091924ee527800314c2167c49d882f103240e40ea876f064124ee527859f106a2fc419280d11cf207520bfc96d02e22a4c54b8a2505ce3ba46a490270006167c10b824111ea0cc41c888bf122e09a4777813d02fd24be20d8d9692572ffc54a4923951e070c554439f86120e7a490c5bb0b7e127c0778076923f347c65f87548587347c1614865a22e1f52208c865082122063768bad01b6220248cc64312311d1648f88110e8a2e4c52547458e8a247c76884c50ced1d163a28ebb123f2934020803714b110ae60a86c1106220d421585270a9920ae2ff882a923b33d4543491b8a56015248bc9170c8618fc4b48276922f25b453f865104ed07b606f837b0b56194c3288bf30b5a0c54402871103da12341108be71a22437248ac96d14fe05c454980df06f6200c2ca85971b0a0c8448b84831229245e0b88a9306f629fc06f896d0b5a16c440185950b2e19443298321122b1c7451248fb86fa35a2476c1e107060f7c20a844e86eb28345308375080e0bbc7fe875691a70b843f18dde8cf30b9c4c14617810e232a2e6c747094617dc2c7805109e10e4e1c0858d0b0e204c6f4426187261734130883c8b9b21141fa8b5707ca31ec3398d8d21820e8a1c9c3931086185c5ab43938f7e00dc79488450f5a17345ba892b203e26cc63d83790725185e42287b310860fd41f28c7b1b1a43041d181e10bde31ba2e6c9b3108a17343d9884307ea0f9463d89e31b1917366d18b5700ee210c3c287ad204639c47fa909114810e4e3de884503c217bc1c9902f0b9a31bc43e87850f5a408c7388c088b9b07843df8673191a0acc5ab82e3071a0e1c2288c7b1faa29521c9c58f1e120c9e86b8c8c847302a411c828684c321143d68bb30cf2408c335867507461efc542853d152102763aa82170482027200dc64d003508de52080df1425010611b8f250081093600885870d3a2d6a11bc23700822044193824d17b236dc130839702e218fc2c98c5d20420a541c985cd12b228fc5018791227a1a3a2e6c0590e9e167c81385cd191627da2e6c97500aa16be29585a8872736dc0b88c5d20420a541268bd90dda1be44ba8a7503ba2842130c1710c7e164c5ec83ef19b2098451f424d80de010211bcfc9008105e6126824f0b9a0b4c4e040cd805a00a42d7409d8cb2096a020c0410139032e0658870813b00d406680070139033646980450b3e00d40d681710d0e0e2432486c5039624cc06688b51906371a066c0cd00690546343884d0462123c30b81ab0ea902762cf83ef035a05c489c8236806b)) (q (ReplayFast.packedGroup 6 0x1b7a0d8c0c1147605745388a250b1e06c4421892707960f945068b7514c23da453f41b182ba29c4512858f0c6619bc6468a7f07ee0b8c3fe8747151e1bb40608a3b043605c4549837902861ef46698c11193628344cd8a4e82bb030451d815d151e096454a86ed144a086c0d8866f163a29fa0d8c0c1147605745478a250436096454a81b110860f2c1f28b3514c106c60608a3b02e206c454942b59b4e21f212cca8f02861ef435b8259152e212442581b30dda07cc5dd861084b3050c3e7825882bb0574495428d93863ff408281da82bb057412cc25915210a261738ee884b31bd40a187bd018228ec35b800314c22e0c39d84b5127e212442581b3057a18420aec1430f7a030451d8fc50f9e1bfc41c8a95152e076442486830006298420c87e90dca18cc41a83cb08a2135c3f382e3122e1cc20a1c0c11476050c12c8a95051205741468a910f361bfc0018a6109ae2f243bc89a301020f0c1858abf0e690a9e2c787470fe50a3614681430512289412c8a95018228ec0018a61053e2a5c42f8ddf12de1b543be429f8f861bd45dd88f51cc6319c0d9875483f3212c15c81f8851b096454a8143051205745df81df08a2234c54b87ef0f0a20c431990b10dc9057612c8a950d6e2a3c1468a71053e2a44377815c853f030451d8259152a050c547828d000629841448177053e2f24153827b04ea161c2c684e5002201dc16c815f144a145410d82570482293a153c1710aed0a7e0608a3b04b22a541468a711cca1adc4b68785106620c4512821b20363b8c14b428d8512096454a81770286030451d86b712da163c512821b000631845308a9109ae0a3454b847f2036399414f82a708a20b6412b82b50f0a3a5438b8e8f106220043888296856b08d426b8bc90482293c181851501021de4403870501920d9a153c1711526096454a858f02ee050c0608a3b12da07840ef81d9141a32dc00882b50ff2195c2a38277089201dc12583910a0635246bf8a4f100e202c1af429f85c21df416587f8851b217c7578dde8513096454a80c114760a242c690af12810a261e582890f0a09644198a9485130f2c12c8a950ff2111c17088350c6600ec372425984b22ffc547425982860964146829f05121b543f78450853f0a340608a3b064e210c3c2879d15221bbc7fa8a24851b05c454980c114760f2c1f28a6118d2289212cc25916ae19cc2c687b30dca111c3fc425984b20a245d987ef1ae50a262c68dcd10fa1fc41de4259864e210c6518bb2810309ec13a82890022140c7f6808084ab09ec13a81711526067c6a48011149e140c7f680810e5107e63b087630df6147c2a9886d09f1050e0b88a93018228ec0a181b186f228920a1c0c1147606c454a81430b0e02444a0414389fa2a5c0d88a95028610040608a3b0d6e1fe43c283491096105452782e7203a362c3ab41b189fa2a5c0a1840103621fe4193879d17662a446518683232d06c620085871026293c0608a3b05ce2bb45124091882e02420a1c143058e030451d85870fe21fbc0088dcd0832250454a414382860b1c3518ecd152d050e1718441087a030451d86e70dca050c8378a9514fe06c40018a61082a05fc52741b188362502060c29f02ee030454b8fdd149e289412081b10d3e217c8f887bd17062a420d8c40108363894530415d951e310c4b68a910062016461e833b1a0d030614f80c1149e03dc1c081e302ba2a3c0458a7f141a28940b88a9302ee0bec35b896d04aa20644388a7120ba01ac22b804903f2083408182591ab21a14096823b01aa40f41d781d282bb0a7c0608a4f0d6e095440c8a7101ee29fc0f18a0d144a25b424381f9159a16b48f4803301aa2414483858504ee30241498718818303043de8ac914c20f7c4258401144a05740d881d9084a28320d8c0c10f7a212c20688490d0606c435b828d14e2163c0ae81d90e59057641c815c851b01247cf861084df0a3c32c40c183620a7c0bb817115260c3c35b896d06ba0dd40698a0d054e0e5c06085750b1e29c451280491d66134c258828d0f0a13943be81cb0dba1b54137812c851b20c4419852903121a3c148828c81830a7c0bb86b706ea034c15382fd072e28343fc8785106220cc0608a8f0f362c5a0aec8f5152103060c4830f12da2c6c10682910d1e0f6c7a188d50ffe200437986f111460e740ae810523a60302146c28d1c150dd61e590c510661634668435d88960d746eb8a71144a0b8417182d902e22a4c2c3858d002201dc0ec8e1906e9112e170803b06ba29c451282d902e22a4c5ad8375941a090447d435d944a0b84171858f007617ac37381df03b223d403b80111522140c25f8572869b398c548433b981211ca0d8c29f081e21340d88177069a090451242cb83be32da164d08d0a290a7e72b8a9484ab095440c85eb083a204c01d8e6c84ab0e4c40c838105f60d7c5b2829f1bd208d408d8a6100ea09541648a910d6e1c6c7318c670e86102c2ab8610859301cc41c879f05961fe428182c500210a9e530817115260dd41778ee8853f2d941f48dd9159507e60b88a93053e07e42108a9683f31004024817703f22e7c426429f87020bec1af8b65046a040c86d90dd041a03442d18c1d067d07e602481711526165c2ca880302ee25b4200841516a6212c5308f93119a0d6432c83a71c16079c47d41e383c6) (ReplayFast.packedGroup 6 0xf9404e8a7f03da100420d841501222a5c527854705ce0dbc731842d068e2a44121824519061a342a0835921e2227c23a90a1151e396c3198eef182204220f6c08d152a027409680c1167e0f9441f8c971b6a2e5c3be820682ef1cf43a086f7097105a63768b1d0436121c0b4804b06f63e7459c875c82d31bb458e8215043a302424384d509a2149c25985cf01b2192c3ae85ac825b054c06b8a610182001a04ec2cb011b035c51d8941018205dc06b8a3b151a25b40a98a971b22123c0468a8f1f4a39943a482770d1a362481e8907109a293c0d786c90af6206481c8a0d025a0124512408d82a62a5c0608a8d091e0e5c046868d013a293c1818819099e2a447318c4d024b0af43aa409d81822a340a98a97011a1a340b8816914fe04947158a71091e035c51d8d91072e05dc549896d04b207b44258a250722090410b809d0e8209dc26580490c9a092621786ca83db035c51d82e702e22a4c42391cd144905fe3bc8d290fed02360b48a7f0182054c0928e2b14e22a5c546848f01ae28ec6c8817712da319c42482311d2e2a443de808d0dfe1e6c835877b0ef2293c12a82e70722364c13b412582a62a5c0608a8d0c6605fc345868d02d229fc0bb80d7147625b46c88831106a1e141eb8749151e07b452782e704b20e4416f8357116609dc45887df0a4e14ac54886ff176a29c426a907b1a423acc09281230642314c0f3822083db03045468153152e18cc0bf868d01ae28ec6c8868b12da20d41eb8749151e0e5c1818819099e2a4414f8a2482ff054c54b83970182035c51d8a8d02fe21340f1c231123d05fe54b817f030f103c426417f81822a344b68c15106220d424782310d820f5c246839082d3030454680d7147605dc3248831106a0f5c0a9817f02d207b4527416982ee035c51d817f127503de082855081af054c0f1839704922a540bb80f7149e035c548830f01822a344b68a971b12123c12c835707220d64163808d232628340c387bd0fa220e46a98091159605a422b8a25075600e41208af6830f035c548808d03c6061c40382c508d20bfc65b879b01f20c2217fc3df100e1de43bd855f0a1a02040478acb22822e22163ca9501822a3453f8f21187e04e441a4259881a259209cc29511aa241449483db00be06140c081390f2d078e530815304b22a5a0c3c0d71522054c54b825914c20bf41ef81871072024c3b98d56830f054c54b8249152a03dc52780c1151a3624247825914c20b141ef80d715220b1c37f87050e0e061c17f82750612023c53f8f2103c620d2184c3df05fa169217fc8290efe058c65b41878e0e1c143bb85690ace061c41442c79aae2982162c3df01ae2a4404884d711062b2c13d80811ca605a40af87051afd09660b88a9301ee293c8fc8a2483c703045468c3f052a0bf44b68d57099e1bac5478ea103e61d241ab81850302241409cc5b1090e055207bc341027220641c08249152a096420e80f703c622d482e425984922a540608a8d068204e440c838102e603dc82e88b514fe02641629045036d092606b818f152107f63c78b5883ab1e3c7c740d782a62a5c58480d682a720540a98d330491054e40a86b281af293c09c8235070203040a98c4d17062a5c3de8ef701ae09220a9c11502e62ec42008e63152d04e6527881903fa2a5c0a18401069a293c0fe8a9701822a3440c814308020e0403d9083109a1a0c5308d8710260bec1b18153031e2a5409c8a8f0dfe0e0440c80c102e203dc2eb808b0c16046424b8892831f0fd46da41538a8e283452784b1098212fc08c8a7103ca023453f808b151e0094440414387020bec1af408d9c022a540c78707011a29840a98142811b063c20d808c831f0234200870701822a344b68a97031e09f45ba8a95109644345a987bd0d1a14743bd81750f0a1e6c4198a8f1b2a1d220c7c08d08022a5c53082c7151e0b2c09cc0c1151a25b4426868d0d163e6412c408d81822a344b68139151e2dd454a808d152e123c0c78a3b03aa298428b8d871f321d220eac27d1105023640a808d03aa1f3c43041d582722a3c5ba8a95152e063c6f08a3a831f0304546848f12da39940018d9114c21d24346910c827302348f88138828728ec17f8c6a82731c1c010817115260b1c530830904fa135c40f83cb031e00743d28143012a04e403a81d51bc628ec10688b50b7a414c52742c7952e0b1c165cb7515290b1e0b88a930e0e000c51d82290f361cd451284a523f2453c52742598a2e1d22046c08d0f7a1a0c3e782c6811b2704530808d0d06205454b881919d6293a046c707004230bc04641d5a08e129439a83330b85071e191892083630c8c435415d80ea1a4a0a1d05b0fb503060a180c114761adc4b6815d0f0a1f840e38a95036218cc0ea8ca3196e2efc5488a8f1ce220cc38b8df913f640ac14b83151f6907560a1868303aa2a5c3eb86a283ab32940a141c78fc21f8c3d98bb316ae19d40ef84510dca0b540e38571002106c6665815d84b218cc0d88a9502ba29c42c780c11476000c53082cb03aa41bc17183e110621ff43a3838f00610b2e0ae8a710b1e050c3de83990c0a36fc34182c790922a5a0eaca7f02e22a4c51283790b1e283402881d5182216c44018479193e17ac278821b0e8e2a3a12cc1b1152a030451d800314c20574538858f02861ef42f5893f1736))))) (q (q (q (ReplayFast.packedGroup 6 0x16ca1fbcf590a710fbe41689d2814f3e9405343ed8c1a236a1edc3d311150efe4058722877b33040ca4111870e0442103c19d040d01fe2fb807e8777148c6b143b986fa2f921d9c81910e1036601480d887630e0c5c643af80561c721d2c02d0df9087e015821e874300ec8b5410d8602043210cc38d04310e7e382889282930bf40a4436187020d821cac5ff17990e3e405890e80b7016c0d6438985262ea20bec7a702f9082e381820a870b33c416340ff81fe06fa1bcc62701190dd6316808c86d718c404643638bc2158426c84c286bb1c04381811886a303c408c8366869b0d7c1c08006800b00147944349800a247219dc0050fb10c96002880e85ff001473e40b1800a02c211ec005181507ee0028708838f00147c541c3800a473a013c005004d06fe0028a2c8377001454e41ad800a25f20d0c005155506660028394832f001452b4195800a2ac20c6c00514f1058e002860a826b00145434129800a290a08ec0051429042e0028aa481eb00143a640c5a39a2922052ca450c7228f2040c4fb0c3501be1218d53175a15643e6406d821e1782022ce710ec228ac5518ff5148101061858384806f1dec0408778805f1f3417c8938804716a42d580dd0df90016002810b0082008c002830f12d22a0401b802f035a2fc40a980450b8e10aa011cf25000b008c1f7806d038606b40378005000d01be03681c3035a008c1f780a500de196c00340a580da06b40e1802307de17e4003406f80da06b406284c5004616fc88885ba80db0104052802300de1adc036808d07de00dc01781a11a3901b62f380c5098a01b2037c041018a131440d806f1502179c07a806d058903d62f386231756008c1f78745080e179c6368a3d018a13145078feb06da338c59b406f80de0104052c02307de02940018a3880df17b406284c510222dbc72f8ebb0f2a01bc7f5866d10de12741f640c5818a2f64537804180820292062c8111726179c062806d975601b43a240c5808a042c01183ef146e278c01183ef014a3c940018a36816b070c046406f8bce16fc7fc813510e501b62f383410b2201b201ac1fb1965008e0628023006a00dc0178041023a02d4738806f0e8903165ec8035023a01b67688676806b01b4011811d006a01b4011811d0e8a08f405280411a7601be511901f193500d601b80b5005e011401a83b080db179c60b85e700da12742e08dcf0e0220446ab8e3280db2044033806d23ca179c2e0830b102208cc75d406d8bce204458985dd0ada1d2c2614023804601bc03640ad81223e8a036c023014a01040368a83144604743a280ad17b228e43018a6f1416012455b402380da06b4046874f023a1d141cb8811006e00bc02089691502288c8308023150603143768a3909be0b9c68d80450b8e0dac1ec83d71ede20147d2859b041222f41ce81f7046209a2011c8110dfe1e6c011804501ea1ef43bd81ed04ea310411688e481eb00dc017804100da06b42e38848818b01b40d682fd07be36f48d48d4110520f040a4908d031a007c0df80e880db0654094811d10223d4403680c501ea058c0dd40f58bce373c038807310221c1424a849d08da11ac25491d90bba175c59380f521b2301408985710d69031603688111ea20654094819700ee0c94062819903770c2c657887a83332044036819700ee0c942f38ddd0e0a126428382fd110e224c8ec8e33097a00440898b130376375c31440c5818a37743828507159d065e40881290bce01b41f0827507820f14405830b1c362b6423883a480db179c0ca81290ed2374c1e28cb700e231540364195825220444e0819504ea09ec0cc81c710160c2c1d985e7055205ac03b8dcf08d6175c01d819682d7150c0b542a98ef22afc2838dcf00ed065e700881105fe126455f82a900ee16fc0cb88230fda114217fc5bb1ba2150c29a87788553204424c8abf00ee254c3f68822838f204409489c1032a09d408e8ddd05520bfc2f381c710e50aa60ca812904ea32ec01782a919be0f0a154c195102204a44e08ddd04ea058c062832500ed066613d82750332244484f80110ad23e6c40b83bf1bb9065609489c1102206541548ddd018a0f22154c2a9032a04a440582fd06161e0c23685bb0c0238cc73f846685530654094881118aa0cec03b832305520f041e282fd1cbe39fa191d0af179106560ca83230677150c29a877e864704a40ca8c55215e32dc5e44195902216fc2e185fd0fba0d42094c811032a0eec191880d1bba05bc26781630192031470080910bce32f409483251e0219f2191c8111ea106564088f510646065421b8b6e864702444088ddd0e0a14341dc87d10f05065604888110616065443d83c704ea1db43bb8323172604a2192c5e722a90c8e40880ef23ca01dc58985630ada0c8c2da91de864720442a285b723bd04761c48b6f02390bfe300860685471c1c1cf411d823a20441c482ff1a4904761d082a3005e01140208a8510220e2408e807a8613366c03b42ff9ea21c1443842cb805200ac19242c787de29a2162c04515650af627b84f50f5101ae17d8363192a01aa12ac72504fd07b63838c3a80132d4c17782870012108a0b8c5e51ecd04363818807021a0e0c035412d8ffe3c0a007c00f1119035e38085f481830bb41d3409d83ea2122046c1711526035c51d80c1151a25b40468a95025a) (q (ReplayFast.packedGroup 6 0x652061c1bf031a375c7d9811d0092167c06180df06ee0a94163841508a2072c09742a580060652061c81902520e0417d8c47066e08a40ad86d90185064e236847300ed03f60fd80c9097602843c287470b1e1ff4170839900a20a9c7ee85eb032501ee06484bb01421e1403d80fd03f60a942c787470bd61ff422386e6854b03f40ca82a507c20fc415ac55f058d0a962cf82a5033a375c7d9811d01fa0654319881900ee11b415a832720ba0b4a15ac72105690c9e1c082d3a07604a215ac59310320ad420a8cef07fd0ad66eb8fb3023a167c6088350854b06747ee80fd10320ad41a8830f054a01dc1ff853f20660c0c39b844313420d7a152c2e3054a1ff42b287370dae440a03dc355097602843c28fdd00f60ad620e843912cd01ee1aa80a1103212ec3c2807b0fe61fd42c382e108862ff4008407b8f0a12ec050859f06a206fc7ee881907961eec15a82e105a6366403d811d1ed20b1a15ac2b50192028425d801120fe007c1934355856a0f2c2cf80c9097602843c28747037e375c7d9811d003e0b1c19388131ed20d4640c812907020e4c7518143059e22d2193c2c7023a06fc40c83cb0132161c372843b088a39041ae8f6919de04a215ac0c909761e140fd8b57056a163422386df0ffa17ac07a41bda2ee1362064c4bb01421e1406481fb037a210c64686cf0d9a0c9c171857104db204c22841bd96ae19cc41d40c989762ffc25d819504da028420e82e11b321e1406481bd059d0326050819504da206425d8475083a0b846cc811d0f0a050c09480c90c660d44680813486a31b3c40c841d20de404c06b8f4d06a109b601d84ba837b0e4c36680c9825215d400fc4bb01421e141818415003e03242b085150782059c0de807705c609b427280110ae215ac1bc41bd882a0c0c06483c10ac216340de8011091a10941bc40c9882a0c0c857858d103203241e4816d08ea01ec1bc82cf084a004200fc785174202840fd84bb003e2064857858d174215cc0948195023a01ec167803b0dbe178c81d8134859f0b8416987f880f742bc2c68415060601ec1b3844518de172c37240c9a15e163406481bd85c20b3c3fc40c987c20a0401d82010dca111403d401f897602843c28ba103f61054181811d0a2a0f0400f82e305c20a041018819093e0d9c22481bd002200ec5a2401f882a11440ef81d9003a206420a844d06d211440ec81df039615ec06487f90b1a01dc13683c505ae007c1aa86d506c5032604c830315ae0b3c1b383c5003e03222bdc1bf082a0c0c008856504961d1c1b3818d02063cd22b9c41507020f7c448844d045608a41708281110515b6024837104b5159e2c3848d0dc915860b6849509b114ee2068356814302840cb81a10a7606fa1b6c58f19e50286050892f097502860508135034202c41b68cf501690db61638197058a101c2b041c790fe04720aec3711d0502862b984bb038e0284039815c8143071c3c28573014215b425d819706da047407582190e6a04a419d82e7041a2bcc7dc436d823e17046e780d110aa0fe409490b305ce0db457a41c78bc612ea050c4bb0bc615cc25284bb0f0a02842b382c50af6396456a81c700221cac3eb87f48af70b8c170906f00ee1a8c20dc1df0dc5071e72c8ad5038e004420d845110be1b544b7457791ea06fa050c4bb0ae612940508195218a04a4857857580060b1a2b9c4bb0f0a15ca2b6c4bb0f0a15b42b9c97303f515b61ca84bb8976054c16243838706410c1d8450b82360d8225dc50b09760b1a2b3c1bf0ac7147c0d045619cc60682285c1bf0342147c285810b108a001c1c082fb10322bf4065455f800604a225dc50b0216068400284bb037d1576048889a8aaf21247318683080213641e184d1215d12ee37a8c4d193612ea24ec701093a1cba25dc235032e1054835830310320d741b34095897602522a9c8e3032d154606b808e8a7723d416245398d0e10aa299cae1019514a604580cb9032032a291c3811c2e215c25285c30c12308226dce7f0b8612740b7870320d50a66279837884e3105426884cf215e1ca403b83c1053209c406b816e893f10541e0807b103a113410184da812b127c03b40359052381401a4093812a00d4049450b8e1607ec28587851ac20b1a28fc8f5032d144e2ae884a8a23126421b80108a1f20f441d849f16ad142e38581fb03421bbc0a982c50a161e140028b23025239340d6878b0f12143c2738209037e086c786450f9f0e06fa286c64b2279142e385850b03f507061bc81c10119142e5ba813481ab03541d243bd877a285a284c6f50f822d221cac5cd072a2efc415439f957e0e7a168d08305a205ca154c705055104fe3a7813e8a0f164c869420780e2081a01bc1ed006d0436380810c8a0b183433e45018c1a19fa27ec60d0cf50076306801c803f183400f44f98c1a144a046c62f01191366315808c82df05bc046416582ca023226ac50b01191346331808c899f199c04644bb8cd602320b0c1610119059e0b3808c82db05b404644a98a0a023224fc66901191266355808c892b1a6c046448d8d2e023223ac695011911ce330808c88e3197c046446d8cba0232233c65b0119112e287808c886f1a9c04644258a020232211c51101190dbe284808c80f314ec03c42cb85961952006c00d1cd104fe385813e85130dbc144441b97fe) (ReplayFast.packedGroup 6 0xb9c4d78018824f049c5548aaf148e28c415e8a8a824f1a1c68181270b66353c8118cc504c20af411b41119502164c51e801d14a20b9c68a8a98803b007417d83810221049e6819007203d0446088819d177a2c8c1fe854309f904461fa91371c2e06e2015c1531a39007600e87ad1ac20c1468e802b003a2dd41828047818e1eb46b080470129031e59981271991011e0238aaf15a633d45454047a1823634681402b9032007404a804716ea1bfc063802b1992143c3e886330222181a023c01d15362dd402341018dea2cb42cd85991f0e1cec3e1850907561c3c1d488c0808f1eb46b08c6d0b82025200ec305008e04041f28415128e0c0c30088e3012a2dd46a1877d08a20b8c140820320a600741038ba10f0a12b4523861d147912b625687b10c3b17f42d944ad938e2a62080c3051a3a02540238305020224f430e8aa9130a2abc5188a6d15a61bbc15e821b151621a438b8e470bca17a43c48a7d143212b47058e6121b51876080893d012a011c1a0861d1532289c54d8c6d04361bbc31688ff150118b654c8047153604045138c6d14c624f4377821b12e221a438b8e47166a17942f48789079e29cc507862b854201244658fa88c3b24f441690c10d0e29944b08a1f14ce463c37788491fea1f1c3e287530f122d9c00c8755100606ac30e4047808e2dd41828101012a34743158aa9154228c45368ad3151618d42c98dfb1b86324c2d28eef1ca20e92315c74f15a243042ad8a5e820304a408581010c53007c43381be8c4f29546758a6682d305a427688768a1f1e743e991d91a5236e20f7c5931c9a07ba20fc1d9083e114a04ac50f0f6a2ecc04a8bea8c470244228461f950233d454d460d91c6298a305c37b1fc9181e5078a3d1a022a02302c2d1116a420a301d04d0765180620a8ffe8bff101c0048ac882db14440b645fd8b2618d446c45fb8c6613620b6c49909b205b400845f986f213646b591be8bef35ac1bc40ff9e9603fa2fac1a3095a3f1a012ca031436009451b44098366102430845f38b263a2453645ed8f0a1c4c63a88428bcf101c3ab45c199ea2a020d2c689034a1b121f5c89d0722042433c41598486419a096c5a516560a6a040c0d9025a0c8201cc5930b5212042d58b2b091220141778039114e23f40ac8080806b2ef41f582fd0b822ecc8db81910069143628680d48ab718d400bc6870b26347c00b85a90c2a08c4485845b10b500be2ad802e8bbb1bb42478d9d100a13b41c845cd8d061a3426c8f730c6616aa2e5c00d04262c7201cc803204a00e22e3d01d0ead005e32380168b672a0480f8d0286334734515429b853627ec3778d9d09ce201417683a50b5a0c6489143fb8b2e1654104833511e2139c58e800c853731242d9419d977a0fec04a402b8f4620ec599819d0dfe1dec3bc829b160601da014c02d005200ac82a89588b830fac41e45b785da0e944c687188b6b1e145d9871502ea0e9215ec21b0b261bbc7d882eb05da27ec38c85a5074907be3df8593100a36744fd85a50b6a0bb462682bd117a07bc58245b58b4a12242d9c9fb041116962c98641218d037606e88ce8b4700ec4734125836604922c8c4750bad16167a981188af7030c10441f183e2091a2bac6f101b115ce402898d163915c610d8ec6892b125400844898b26122431e456b83661842060c2eb0181118637f906a8017002c23085368ad30dbc0468439887205b441c455f965a2aba10fcf8520be1e020f5c1eb043d1526046854909b112ee7ee8aae8933112c1bc418b8b0e0084185851d161a09f40c583e30ad23bcc3724471a00e2a7a223ca831ae21c5a222c6ff0e0e41e2221c1df0882441a21fc46d0326431417187a1028e11520e0c33710160c0439a81c1092e469a21dc037159510e60b384210a3a05ba210c4230e0a1de21ffc195035a15543438fa5091e104c6c482310ed50d9681683648793354c1b286f7074d0d966a9873d0e76091438743639aa61c3c3a042b5856a06521afc2f912620d5c3248c3f052a04e43cb8f99085e41ea1aac3d502710d463bc846906de01da193c44b091a0de217ac3e107c61a4a135c6870c720b0a0ebc36f06f106d608981d71b5206d424c81c88417023c332820b04d61a4a160c3a7121107ee34e8819072a178c79585bb1e2e2f047a691de819305bc26c40c385ea1af2050c07500e2140203dc4c31782035c2e0822b1c65007e05084bb0192007c09a807b0cde41bc0fd82e30186366416082d3872a19c433688571032178c2ed80fd07f23d92160c4bb003e04d403d906f014203243c285870cae04be2b780fd90320b02061c01f026a12ec03d866f03f60284338866d10ae04a40ca84150ae901ee25d801f026a1e144b984bb003e04d40648fd3014207ec40c85e30bae1b7c78b85870985007e06484bb01421e1403d80c31086065407e86e50726161c0948813089e0da41c3811d003e276c16340fd80f61e1425d80c3108607ec05081df03c2007c16380fd084210744098441087e259c2c387f90ad60a9409482fb066e0d9442b40fd8b3e0d4442182a4818712ec31980c308e203f40f0811d1a02395c09440fd8976030c64682e308e2164c050807b034211446238415025218dc16340c383f601ec25d80a101fa375c7d9811d01860b8c0c9812f02520e0417d8337054f08a4065412fa076))) (q (q (ReplayFast.packedGroup 6 0x2bc08c804b0b32044206ec01d15122eec35b89690d8e2a140018a5f100a0b9c52685eb103203742c881111ea23dea06ec01d15121adc4b486c7150a39942aa87490d2221340ee81ab0d49013e49e8a388097018c10488ef073a122c6d0402582a6007435b8025009625d45538aa9009e000c53280dd14221d6c2f784751dda294c12c8d490eae07845ad84010dc616340ce8473032642bc65b827505c6404c15540dd803a2a9c53a800314ca409c4ba86b701be141c23a80d501ba304402b86331ce21364096c167196e10e206ec01d01be0dec5538975100644c464f83d70412139c0f281e7189a2a8c02a88310c66037206ac651090634aa02bc37b204e3f846088f9d100a11ec17582ed01820e7413f83d7059620ca027c04b004a00745538975009e047c3ad8260809f0074553902712ea284406f9017009e18cc0c9883100b216c4141874f1235013e23a88e680970094027804b0dda2d5402b893d1b39012e00e86b7130229ec84486ed163a086c10a821d0ae6200c3ae84e700be21d448285cf0a960624606804a809f009402780d5127a04b437689851b3a3a8473290270412139c40282ed074a3b2438c412d927a36745aa8e65204e07bc3768df9177608243a484e71a92201435688e31439035600e8ab5003a1bb44c0893d023e36745dd80d5100a164c2cb84ed08ea3e2452c8d4907d5035600e82e905ce29ac4718a588177367402b404f804a035419d84c5017600744c08a1714b2037c37682e7100a23fc6ce902d0b2a44c4273821b043a0e9c43a804f12f609fc2928f430b61035600e80d5025a03fc05dcb55017504b600e812d142d07762f5858f11ce1ba4689803a825b0dec3768819068217ac2628bbb025a1d3c10380db803a0dec6ce86ed01be26044028d6f0b5a0bb424080c1075624b445c88f31b5e2eb406d81f11fea320414a8798825b00740f48aad096204b42c840d5956a261450c837b0177367437680579cca409c750820909ce16dc4024025803a29144ac8a3f148e3cec02b8a37090e03548158785004a047c2f7875b08ea109c519833b023e286c15d8b19047212c43de8a350bb207b4210810e804b28dc79d8d19147e121c8158785163a00945018a371e76286c58c80f51cf63aca012c0ff003a20645228a3703e6121c8158791052600745018a45146e121c4ac86b7143600941098eb300660774482847506ae40f449a4057803a291c52280bb146608c4130863f0b2600744ac8a4500ae1b82130c475073108c606a85eb0b1e3cec51f805105762c6425887bd09d211e481587850ff22afc1708bf50b4502ee0c788190bd6291c06a80bb040f164c2c88111097a161205dc0bb148d07ae38c902b052607aa06ac01d147e29140f98df91e7625640188c7b00b22c6c419884b10921cec32982910a3502ee00e8a031e7629144028bbb147e37e42f584c512b203fc50d8d591e7208243a488f1033e40f42e58207107208c406a80bb074908c640c902b0b521e1431f84210b0a0442103c01d1e7629145dd8a3f006231ec38a8daf0e7507be10d8d9d1cca409c80d8d0d04120e94468411188ea176a06ec37908460322063c3e30c4500fe00e8ab5155228c46308aae803b00745ff803e812b2a2c47a8a4c807f00fc72b801c807f2dd400e8583018e025401f811101ba054c5184111807e054c55440dd807e037408882e703de0ca454241ef857a049e0a98a8a82230074093811109762952093ca8b1fba2932088c2bd01bb054c523403f807e03745148a2b1436288c3778ec081bb00fc38f801d1fbe00fc1a0833b18ae23d45428a4114ce086c2c98d9d1c9a12247288575064100fe00e80dd03c200fc0888a1c807f007406e81e1007e0444529403f803a3f7c00e80dd03c200fc0888a54807f007406e81e1024e0da401f833a824f049c00e418f870e0c32093c6ef03c2049c10d82bd0e321c5c5268a5f070e0ba415985ec824f07845198111870e00fe159803f056d037607f80dd145228ac4aa8a1b14461bbc0f740dd81fe00747ef80dd15462a145208a671426086c5b640dd81ba282c50182bd1421037600e8fdf01ba28fc5418a650b260ba468240dd81fe007435b80dd098a1bbc7238029022228e451a85931f62264c17b85b51c7a008a088ce470dde086c15e87190e2e297c3c482e9167239dc7b6827e81bb03fc7238029022228e451b85931892121c024854b01ba16b2088ce470dde086c15e81110e3229bc59c84850c55044672386ef105a0af410d871914de1c5c86d8e0b090a11f415882db00320304464401d96ea007201ac21304ad00ae2fe81ba803b054c015801d006a063c04a811114b62a2c2f98aae822300740158035031e025408882070d0e33ac3138961024d081e0c7906c8223063c04a8a511aa2295201ac18f0069031e08586290251011e47a81a080572dd408887ad1ac200ac0a980c7008e0442093c12714bd031e08880c70f5a358400e8c570c3e0252088cb7502220252101d0f1053506e634587c51091067673882cc824f1a1c42487c504622d9c31a8593200e247c29786151a3e339405984f70f6d044600e833b02a60444093874f105a2d540ce8aa914b6291c5188a8b05ce1694244886721421b0a0cec01d06762d540a98111024e1d3c41686870ab6001c51c8a83149a35c426f87170e32) (ReplayFast.packedGroup 6 0x17c096872909a215a202fc01d130214ac00c82ed10061a1c5b3853708b6017c444404582a601120f3c7f909ca163413d8322802706e41ea80128373145c3768bbb1bf21d2421a809a82d3178c65b867103be0f8c05186e281bb119c23a85f70107178c23384750b2236c47e988190bf101160dc804501ba005c0b48a310436219c3c28b472036000c5368e6516aa020c2aa8277118e178c0d98fa901ea29f40e684c9028a3792041c467010615840f2c0f5039905a606e80450372005c7328b550d6e167c3768bbb1bf2079441c816901ea07343c28cb710622c6c41981750866085418a83d083cb178c732819f03b21a843a486e30aaa119a0e6c8390fe61fd42c380288373011406e8a47143637e479c81cd146a005c2f18f3b036606e407a82bb163212c43de83b7215e028c2eb880708d241bc20d82be8107119c2b08fd3010612346898010839b03745238a1b1e7237e402291f9146606e600b85e3028a20e450d89590d6e167c0b480f51bae28dc1db8fb3140600940ba8cb717b601da022c0dd0d6e005c2cf81b9008906be1ee8a5b18720b9c1208aed193606bc18e82571a621f0432c41b9806239c47fa89550d8e28aa022c031148e290450d8c7b12b62124022823f047640ac4cb88331616212c1cd826483670774837866d0f420b8c0888147068a20e20b4c1dd216e04462c7884103b9031e00e8aad10ce1e245a3898103d21164063888881bb00743768a2f148a005c3b38111003a29145178dd5168e14ac3a780dd14d611e43c2898100320b9c52c85e311c6051441c81ed0742073414e40dd803a260406e8e510d85044600e86ed156a2eec0f98f491092212c64d81b3060e1d5202fc01d14d62604063805f003103761e78c68813b0074553883307ae20c4327864d12ea06e404e81f503f20172063c01d13020b9c0608a591192238c50b80491c160a3c7d440bb809225ea020c0410021028e757803a80bf017c295852d0a421c6482a87ff0de61bc46f5861b114e02cc1d3408183be031a012c049004900a61708010804b09dc13f88ad112e3694073401780520cec1828017004a0b14014833b025201340c78128809f00741524029802e04d40128028809b238c4f182c6805300740ca81bb0252042c0df86ed0c923ce410d88ff10060bac1769027074a16a200bc017147224f400b8a83004a2a040268a6f02a62a2c00e8a89147239946c889691f4a09dc463827f1446137c7d4847f1f76012421880c11a3e0c744178866802f007400b833b00522a9c51f837b1422000c4718a648053009400b833b009a013c014837b204e000c5aa804b0c92028c77a875d14ba238c504404b8c1a283a014c017004a013419d804f003a1bb453d837b142e2a7c4c08ef911c608541888a6b02d2201200bc01d004a01340148975154e449454c8a3f14ea3b54532902700b220d4418874f02a60f2c1eb878500aa2aa4241907b1a3e32fc00b85b10872037c28a842f0512294a014c153003a0094026804f0102121c014804b156a2a7c37681f30ae6200c3ae85dd0c96347a027c01d02a629144ac8a3d148e28dc3248c3f090e347c3c988350b6232fc0c28748809b013405d804e81b7000c52f40bb804a013449e80dc81471924189876e809b028c0128a81150613140a98a8b003a2a2451c8d911f4a25a47328277118e09fc43c8a2309be11fc7d4804d091e1d2434686128147007401280dd014625d4553912515323b545329027106a016441883cb07ae1d3c0a9878500aa149c554852b20f6252c68f8cbf0b6210e406f8515085e096452940a3804a0374262808182a6028c025ce6500962d8404080ba80972004401804a814700744c08ab5153e1bb46ce81f30146177440290a10d1a40f468f84e71e82192c10440a3803a2ad454f848f10060ba4173811114d629643a788e301b6285a040c7ff0de61bc405180808223007440188010052012c54f82031559037600e8a45147a30fc00e8a450c92054c5238cbf106a28fc3c987871a3e25640f9874906ae0d5206cc2e905ce154c1634025804a042c3768135025203740c6823d0222036419d88050b2611d4213818f823a0ddc0df40d9803a1bb40ca81ad031e165c2ca80d9163a08541d381e7043a0794328827e83cf194c2d840d9803a06540c7859515fe1e4c3c88d9d01b1063e376857282231bb409a88030ae5037601281350252042c06e83690676063c68a85930bd620640a28591022212f425f811900221074769418f803a0c4417682eb0dda04d40ca8719031e0e943c986ae831f0074813819481bb009409a810b01ba063a0f2c597074a16c20c7c01d02520654732801d032a04a4813801d0dda06540d68d150b2e1654750827f1b3a0e9a06ec01d0252042c0ca8e6501b9049e1eb883281bb042c094801d05ce065c17682eb100606540c7811d01be16b481383a4809736744028e65204e16da012c025150635c40258127003a1adc4b48a39151229bc0018a5f0d8e2a140f98bbb1cca37e40f28749054235244618a4d04d220648358f510e0a02bc06e813d144507960ba855507b232dc23a8835087217ea06ec063041224341ce857d08fa12cc266404b804a2a0c6b88a39009e049c00e8a89098a25a435b80030d8e37e47328a5f150a2eec06e88031b061d246a48a4d0bd620648358f510e0a)) (q (ReplayFast.packedGroup 6 0xfda124c96114c6287c6c8829f091e299c37f879b176a29741198a490482362412c8217072209dc32c85790c9a15b41244233853e299c3cd86ff1032099c152873501ae03c411942a58682083423f82a5101a0cac21180f0854b18e448f8b6684cf206417941e396ce1a1c31c81e283eb090c13341d583aa006c13b41a59ab618e40d287d48387059c2678548824f1efc2ab40eb8bd203ac6e79134824b172410440a19cc6319c0928c4c802f054c00b408588d20c22027c3c51cfe3caa01fc0990fa2139200cc4151971005e01f801700320284085859f025206b435b81950d8e068201fc019058a070c00b80a1003204a4025810b009e0b1c0ca8127010a065c418874f032a06b43218645007d070e00b80a100320654085804b0f221e4c09481f5038602140cb83970e9e042c0ca81ad0aaa00fe12c82e70dda00fa0e1c1c3032907d608586ed032a1e443c9874f035a191400182c7010a065c1738259007f00fc40240a182a60282052cd8903ea2124425868b0a75028600c810b014a005a00ec01d01410a7600e8470853700741de428f803a1412144c01d0a010a0600e83ec84d30074354413f803a04fa032c01d00c9099600e8bf884c300748444247803a451a122c01d21e508fe00e8ef8847b007460d4239803a456a118c01d1e91087600e91a0843700743684215803a424a101c01d130107c600e8aac83d3007452c4195803a06520edc01d1489071600e8a16835700745444159803a2a7a09dc01d1569048600e8a7a81cb007434040b9803a2a9a05bc01d145d02ce00e8a6a814b007416281bb032a029400f81a1000a356c3768c130c66319c3418d2306f1029600e81bb0252065402f80451ab600740ca8785037618e4162883507960ffc0cb84150606206426b83c104f6092c1b39053023220e41cf8010808b01140968091086e07a202fc01d056900660a980188087119c1bc4019803a017c00c8aa71552010c8118e71154600c404ec8491062183c3af4043803a017c0218019154e2aa451f8975002e000c2aa8a65121606cc53a809d0d220214529835304b23dbc1c88359116602942cd88050d6201743218919106202cc05c83210e7242641c440a583b60f244238346813b06cc53a8169109221343de8401010a294c0f382d905c20b8c01d8a2920de36c412088fb142102160d981690bc605140f2405f8086005c025c4670bc6020c23a86e30dbe36c47e981df0b0e2f042618e330b89011611c812d215e380c1e18275061601dc21184cf0119010e00c8a99003a00645538aa9147e25d46c880431ab6104c6a880550a4e252a021c01d00322aa4553848f147e000c532801712ea012c11c812d008a42bc3dc8a5306a6010c12c901d0dd61bdc37c8391075602bc10e8120809700745538aa920462a8c01888490d1a0272022c239025a1ca2021c01d00322a9c51f80170b3e294c1a9804307ae20cc14985bc808700745538805091e096480e82df1e1e0e4445988951b22017432688310a4e010c1108bc3016e03942ce84630d8241ec02f873a8087010c360403f85ce1bb413f82a10a62230c10a81588033054c0228017003202940258aa11f4a36440018a6d0dda2f5c5aa803f010a04ec518413d9b1609140e2413b8dda086c1ee4085803a1bb44028bd71b223e9403189030542230c13f88eb0412000c2cf80851be22abc6f687171ab6117424582150a121d92042c6ed100a225c2cf874f04d204ec518403f85ce296c20a82e516aa1bb413f82a104ee030449b8a31007e086c1ee8457103202141c884b7175a2ebc11a87bd06ce270408c40858e9e20640cf808510721f344e081c502323b12025c0030dda2f5c5aa8045002e167c6fc8bbb03e6012c6c8894d04fe0a8403182dd04121a3481e8d89112e22ec59788c3120621346338269035607c409d8a1f04063c3c09e824700622eb481584631dca12e2101c5990c7213ec30c413d909a10042cf8f0f025a08e412390af175a0f0c231880b0242223a09dc803104a04f409d41f1802e01145aa86ed17ae000c6fc8bbb03e6012c6c8894d0d1a3624402820305ca005c426840116aa07c4118812d1a5e08e6268879f0ad108c60188ff51a9d080e31c815083e309fc06082e518ae309479b8fbb0c26281a025c1f31bf2000c3768bd70b3e1b1c54d81f11b0620144a682a1041235244618a5104d2012c513813d843604f45a3832d08ba0e720f8c00314c61bb45eb82e714a207c41ec8555106a04b4319829d02d907c61738a511032000c531841505ca07cc6fc894d04fe0a840cf80c1119620e422b82db138204641b38571144d029600c86ed008a2d5400b859f148e28f45dd81f303e2200c0528f990c9e28d402c8835079607e409685151466407416f8202843b108c103c68306d5080e519880314360aec120834b08c602f42ce41f98d0e30520f8c045147a291c5aa86ed0032201417280a51f32193c51a8059106a0f2c46c81ef825a0f0c70280910a2207a6225836a814b28f452386ed17ae25343468d87109228d4662801d1bf228f44a6868f1b1220d45198633014a05b4096829c8243212488687bd015e108c3c1836b04f61442063c51106d5017e09088470859006600e8ab5008a07cc3768bbb153e29144c080170b3e28bc6ea8767000e456c7ad87850a5600641738a59018e) (ReplayFast.packedGroup 6 0x7c40e280b70242012410e8c5b0c16206469c4057a04e467410b8057063e0f5c06a89b3144228ac05086f51a920d9206ac29f14ee284c06a837f04ee22b46d240a194561bd45dd80a080af467440182e70b56059c319881906f235ac2f0810300ae0a7c53b90dd1425015e40188011442015c500415188ea07845ad85ef0dc616342c38193215e02443a8414b88ea1bfc3cd812d00ce1ca423684d8824f0e5c511829f150a1bfc3cd814b00cd009e013812382760104523402780be001c35b8017004e031c0918a35146e31ec52081258dea1cec25a81248247005c00380c7004e012c091820303560484059823103e21bd472685950b2e1cf468c8dd7016e08740ff8fb30816071442881a706fd049642484091095048e01381098006287c078c29f14cd031e23a88e7018e11cc5df4027800e012c00b879b018e009c0ed8a35143647e451980f10211046640c8475064e0de46b584230bc2046c312811881e320643cd80c70dfe048c4068633032603c441a82e308420f2c0a387d104d9009e00b80070f36031c02586b7024a06ac09080b30e36375c05b91f9004e07a43ab8fb3207a0dfc0e24125802e001c3cd80c70e9e1c2c0848dd701b6000c8138b3d14ba287c0918633032620d4418828305c60f2c02a814708a203547f08401140e200c8e68fb31491048e3cd86ff08ea0c9c1bc84d9234e1cd44d1877b0fa61f9442741098f361bfc69b40c788ea239c1b682e30325012e02580068083000c536400f8f360732003c017001e001c02082c5026a06ec0ca81af058e1e6c37f81bb032a192408480670b261a1c42487bd0ef213cc30a4067825a019c1f190af06a20dbc3e980c680cf019c0d241098682052c2c9815080cf042417085108083003c00b870b00822a2c09d8aa1130a091c5238a312332409c4188835052a0f2c18b816f155e006c59687c30fbe09dc2738465118e444a020c007001e005c0918041147a05644b88a6301921bfc3cd805b0296294412c8d4900cd016e31f859318221d6a020c00f000e048c00b805b0472076c05b848f024e123c101874f0dfe1e6c0b6855b03d204b41738241239a35247748c5308020d5c1c882f905be010446288f711421ef47c68f8710921d040bb84ed09923e742e6405b801e001c09180170e16192461f8b5f106a0f2c0e8805b143610ac14f86830d0e0424520405b8c9220d41e5829516be1c2c6c8816f0c9220d418b8d91052a32fc68f870b044e016c67a8124844f36443248835052a32fc5af8341044e16c44718216844f1c2c29580a100a9085e06f823704230a7c50041d18c9220d461f8295197e347c5af8007143e28d414f8d9100aa14ac83d85a90b621ffc06f831b07ba10ba091c017147206ac4b48a8114be288c6c8829f091e2a141038a4d20c209646a4821718a60d5c10486591156193412d883120f6048c0e842078682078c0a541af803e30fa0d2c12d02121ee421b851104a202443e98c0082df1d3c02a85270a561b042d486830b26042206dc0db0355052e37f879b082a052a0b6c4150e9e1bfc3cd855b0297010409687bd0e5221241b7820680cf04b43ab840100821f4c288816d00ce0422020c12d103e1dec3bc8351084209ec22583e30081019e1b58535215d016e61f8649106a0a5465f8d1f16be409c18b81250dea1efc7318b2d00b6019c3aa859511f20ae4616412596be192402a8a550a5641ec12c85b101be10ba084c12d06d6108c225830b1201029621a8e62801f003c00382c5058e06ec08481a1003e0b1c0dd81951ab604a40d680171cc6016c200814b032d019e6c8801b0249016e6c880a4801f001c0078a4703b628f451a8109148231ec12b86f51631003e2cf801700b604ec5508985146246640338a7d1b2205bc55786f50a121f0c1138c3914b606bc1738c4f0422069459684b3017a003a113c985154204ec00b841511c62864024814b038718e44328d5a82df04ec6c889850e161d3c37f80451ab6104c83580551872149c2958e9702063acc2668683143212c42f485d880b7001c02d823902b202dc2478109024f07c447a80a0821308b4022405b802e0924084805b01932a6c14f8a2680b7005c124810904ae032402d87851b2220cc418848f02ce0f5c3268d8904b21daa064c0170492095c084870b1b22016c24781671b1209641ab8929024e03246ad8413129635442938796824f0d5c185841101ae0f5c10686590412006c5bb8a2a8193123c0b382591b120d6417380170b3e032437587010e0620140b780af110a118c0938c4f1455059e52a829f143902962e4801b014a0822064c0171b22123c13382e71b1209641ab80c90042035c44d8401239a398c51540c985ce005c40681670e6a12940e186991bc6093c288828318060324104816f201a006c200831882cf08344d185bd07960f5c10483c70a3205bc0b3822684cf028452a4257802e0d0420a81e30297052c1df906a8297238c20a8303103241ac7a682710e020d7406484db029635542884109802e019c37f879b008a41ac0bc822d14e62944513915305ce085c8e6840d081e0cc41a5865905be095c2b688a1041a042415180d7015d08b600b86870f361bfc5b38849221a10043de8469006e08b406b8de306160f8c1e1406789461d1c2f2817101d6333484a8dcf00ce12ac40584bf0aba)))) (q (q (ReplayFast.packedGroup 6 0x9c001804b006e0b1409481ad032a178c04f82f50082068400f8005009e18cc338906f01d62efc17182830dea20dc2bf875f07b2097c27a84f7055609fc060820d0e563a64190404f8bc60bd404f8f2b17a216ec0088091094a0b840a0808101f6013a020c5e30f3620e402081ed02621a4c15480ee80831bfc41c8468806f00dc523813b0006009c00380410832027c06d8a8b20762862020c037002e001c0138003009629f4523813b00822a2c31f85931822286447181e1049a16947f08eef0b52296c518877d08f60b9c1e583af063901062f1810f05ea28c4338906f00ae2efc1718aaf02461bd409586cf0db6195c3de873b193612c407e8a5a806f000c013803703b625641cb8007002e012c51b805b0832027c06d804080b7076c00b8007009628dc4ac8397025e051c020ca391406164c8108c5d18fe35642a6403780f6000c01380070d6e005c3858041033e1064350809f01b600dc0e28203024202dc0d580df0b2630447ce864108f630a4080837e806f005c0ec83970e1615548ce805b01421d3c37f879b029600dc639414b94de288c505883510620f5c02a852b0a4e3aca01bc41903b216343f490af006e113c394819881b71a840ec85ef02262d6c37181c90b1a0644144409f8d4207642f1809f0dc639141a2404180f6000c01380070d6e005c38580410406048406d81ab0b2616940a581c501be3e7423d80b706fe0124614860b034604060e98101018222ba0a5c8e3049a087404c814a81b71adc13482f5021e036c83781f105c6048c09586cf043a316c25880fc808301ec0018027000e04bc0a3919d002e010437f883902961e6c3bc8037007e140c02d872905b229bc5118a4d20c215b4505414b9072004404882e101022efc0f34041872e010410b9016828f17bc0f0824d05c21df467b83cb164904be00380170bc60bd4087867120de2efc171812302561b3c36d87f90f7a212c200844d033204bc169412b88aa114420a819882470784214877d08a2004401d84e0821f178c17a8bd11e2e16fc008809109860b840a0844d01020fe48b9819881b7178c37f879b0146003c02b883918ca1b7c3f884e480970314025407b800e005c001802700960314003404b8e8e012c03d8051061a017c26e90ae80f7012c2f583950e8e163c27788dd097e0a2400882e10101017e1cc81e10efa00ea020c3970141000e02f81230082009c00380170e16000c4ac81db146a01ec51c863f018a28dc63f8831013a20d41e983d500a901ee2f18145146647e450d40038082001c0ec819f012e009c35b80170e1601ec17480db0006080c0d58593018a048458a86eb0df21bd435081f10b4a1e6c08081c50bde044c37185d9003a35ac15784c28203037c7ce8c9f063e120c1488277054222b445b81d306fe0882062c1d90b1e031206dc6b7000609a40a281e923f202da03dc0b300f6052a062c6a10e5901ee05981d9012e005c1ca86a10bc61b8c319867120de20d45df82e3079603145ef807b0bb10106020805e80af19c45df906f0dfe20e432b85871b8a0042020c027000e005c0208057020204ec06d81da821347e40f440eb8bc641bc1718671177e003c24e87fd0fea15944b380eb0db61b3426182d501fa066422940db81660ba4319810901b6164c58a8c110b561be40e280d1050e39e40f441098166178c338906f177e375c05b91f9060e07a4425884d1f661ef4341865701fa161c03d410180ae01043198027000e005c385810112b2291c51a8a37106220d404e878507a60f545208055107231fc29585271472286c83791f91d66195c5198a030d9a3ac2080c0410c6604045bf40eba0de03ac492849d0ffa159408786cd17821762080c041004e001c3198cd90c66005c0a5867120de20d45df82e3079603140848839028e1fe422a84510b0e204c0cc40c583c210a42288a1f070e100462b80c480af001c00b8395004e015c09d8a4714da2e545454057800e005c013805703b602cc1ca81ab0b260ba43a3800f165a07c202bc0070082015c00b8a3512b21d1c319800f14820276418883507aa1c6c3ac4057802e1d1c00781088083015c0138007002e1c2c0208959148e076c51a8a370e36027451c8c7f18ba40841e983d50eb2015204ec5e30b763c5c5e88bc1094a13e409591c1103207ec2eb40418082015c01380070d6e005c04e82030166048408081ab0b2616946eb80b723f207a47d981c501be3e7402483b9090617d4305410182420ba410185e30b763c5c5e884a509f204ac11881f1020202da04ec007004e0274001814b92c2016c52f409d802e178c79585bb1e2e2f4406884a5002213e4156812b17da155404e412b80221bfc3cd91d8813b25846c68a670dea1d6404e4041808204ea02bc007002e012e2f5858f1e121b7c0ef803b177e0b841b640278096015c1628129004e001c00b814b000a052c00f81a1026a11d40a8811d01be1bd42bf875f04be13cc1bc863308e6064c2d58bbf04f2200c65041278dea0356418875f0c660a6202bc0270096001c00b8057148e28c40a58aaf130a2a2c35b80c702a229f450c80df009230a43e1850906fe04ac0d185d307220d6425984ed01822cb202bc057004e0e5c00380170296290414f8a1a8143288c14f8a8480af009c1cb804b000e1adc00b8475018e049c0a5815100ae) (q (ReplayFast.packedGroup 6 0x292c2438b1d143a084c00a88df0065046e5028287048602a207fca4d16520bbc2e340dd81821bb45eb8b550082008c01a8a5f149240b407b80dd106220cc329868e81ef03048108915202d037601886ed0d6e018c52e8487163a01bc5038a1f00ff084c00a82c1006501be001847503c20e342f7843f0dc5018e0018475006217ac2c780c503ba1b9c03e8449087d01060608023006a01045548a9914ca25d452989131506449438d8d89091e0bbc05489c30f7e20d41af854101ed0106011803500822a2c550898514da296c376908f1f323e941778bd700c6082409e8805127201bc2734041804600d43768b4f03e62f5c5dd807f0026010452886d305de036680e861080bb000c087838101b9008e0118035035602cc06c813b00060e0405c86ed17761c6c101835b00ba17ac062810f1396164c04084890722014481a84790e3240ac8f4829304ed01760e280b90dda2eec10186b70242098411f8c09016e3acc00a82130a4e237c2be402381b200d40118aa914ca2a0c0018a290e3625d41c086b706b60e4c508805d1062317441986330ca2194c23a810f07a61b940318a75039624341dc85a70065017607190211216164c040863f07aa0f4c2d4852b00b9008e001838101b21adc01a86ed16aa2f5c07f8a8b14da0444071835b0b2618fc50c8993100a0bdc011411980060e4c1c0841f00f904463768ea1106218fc06140ff96aa036435b80351bf203fc00980e30185043e00188190bd605144e5859081c7000c018838101c610fc0ee40ff80061bb41c0881914be0d6c035905d00a2046c1068b1d168e297423c85eb139640d2061c6ed17ae20c4419902b07aa0a5c24082090b42030a071c00307021e1401880dd887e046206cc03501b202cc09d80b902b206ac38d848f1b0e0d6459783910a7a1bb4101881901fe1ef411880b7017a172c3c28cb709da265c0ba8e3904ed0366060800316aa206401a80d915522a645328a83224a30fc21580590f0a1a1c05e88390fa2142a06cc0c116aa00d406c8a8b154229b451882651e721bb47508f9905ba0fec44c8993100a16ac2d482f70a1a038a06ccb55006a01fc28b88191bf21bb407f804100261ef41d18a81017a1e1465b902b0b4205d4240857a817b000c1c0881905f610841d987070ef21dec225820110260d3203fc0c114be298c10d8a6503e630fc2478835182604e468f8356806b036401a80b3027602dc02181e9042a1752021c0030bc619940a280431026107434e8bd123160afc3368225229d010e0018393070220642f18665028637a403a816b057e0b3c01d403596aa01fc0218a5b14da2aa45188de505de1bb41208f3915da04f41a58c9b100a10142ac8463017a19641ac8035074d010e03f8b5501b2010c00480030086287c5328129149208640f9890b04823ce40cf80c5140e19642b68a5c8087000c2f1846708ea16fc2dd847901ba043c02181d71f0a108c26c813303620d0c8bb822504e61c1c79740dd8252031406e407f81b201fc0018aa90bc6051417d8665070241d40888aae80ff036407585e3028a04a4001808116aa036c40c85e30cca004c38d890b145228441ab8393118a01fc200881310961a743de8e6f08861b9a03fc0030702050c6f4823500ea3e3403f804914e904a600185e30cca287c14f8a67022332dc41c81cd022203d2075c5e308ce03ac2df40098102004c4858a5312260bbc20380a900123dbc146410f806239c45ee8715186d03ae23a81450379020e2f184670b7611d45e880831fa62f0206cc0eb02022d5408780d9149229b450f8a6314ca242c79c8d8903f21d22087cb55021e04a452d8aa1124628c46f286ed05de3e947cc8f3919362bb413b812b8ab21622094cb55024628a48fc8a528247145c0208a2723f22942087c00316aa29245368a1f14c62994827825904823ce47d28d89091e256c3a483570f7a05d43278905196e20d421083cb030206141809137140e0ee40aa4101840602cc09d80b902b207a410a86ed05de09645b3884b16a6398c6c380a91386021c16f8009051a230c454845f02f60a1438c40d981b22aa454c86b914a503665aa80d907a60f540098a5b15421bb41778fa520e604f4402827f054214c449b806e80a7134402940eb903203ac059813b017203fc06f823081ff000c17d895b109603f611a8401069903ae40c80ea81f703045548a9901df18e429c40eb814a03aa06dc0030c0a2b9a052c00316aa0bec1c080df006239c402c80db10662aa454c8aa307aa0f4c5dd864d0149037e00182fb01bd03ae00182fb14da287c14f8a6701bf3d4c6ee808f2361036e0019075155e2a6c5eb804081b320d431c864512e22a840dc8a9881830c3c001409b87c2367a040c40b013501ee81e83cc80b7356c418863f1501015e23a8426809b158419380108007013400183050675013602680570252000c19d836906b6063a02bc04d00060cec1b4835b01fd013600180570252063c02b812900060cec02682c480af000c07f80030676238c68e893d0005013e68187bf0ab501067cc894e806f18e454040278e8e17940b884a31c56066c278858b051d005e02481c2800f12f46d6400382a6001c01b8129032a000c0138017008204d4027903b0239013e09a859301b20d2440281a10dd61e6c632824d0832036a020c017000e) (ReplayFast.packedGroup 6 0x2240048a3114da1c2c02d808e81130004004805514da025c5188a5b04820bbc01a811100a2009c8e68403080a0224805409780c2002202ac00114da00243858a31012e296c04e802f146209041778985018e29f46eb8aed2016100c2028103015e286402a90da815f000c0f0838d0bde0532044ca7d1462296c120898514320bfc02ac8fb020a0124145865906c615642a784d2805f2a2c12082ef130a2a8413291cd106a20c4201840507aa0f4c05780550a4e14ac36085a9005e0222057c1d51eba04ac5c1409d822228c452d82ef239a100c2028a311542296c12080350026286453e82ff11f6012414590850cb1025e0008009146229b4385806300ae023e0018a8b07020bec4c28265106a20c41e583d507a6056c19b8af901a208342d885ab0a56117c3ff820900aa2f4c35e4081812e123443183748053000c17d83810726385c5df8857094a19b457085c30a8a182404784ff0e6a204c199844f089a0764014407394a22574073405380060e0403981df08e637a42b3881280670f4c104805507b6144a011c0030bbe0ada000c03300a6008c004870b0002016c0408ecb0c7e408462e859307a603342d4852b013a0152040cb291a8901ae001800f0f36431403b822b05c6250c8fe87eb234e129c235803b209a468c40482530bc22f7c41c400f8e8e0314007405b80060bec40c838106b626fc035400180b6020400080ea8103020413585ff14a1016e001805b0b6640841e580d880b7000c1c0805b0f0a02bc04583b3019e46741f980e702b6312c54040cf80064674073904d150244e40ad40af80060e0417d81730ee218143e88581066d00ce0018023015e1adc019847500a600240638057143a292c38d80ed140a03bc52a86ff0f3604bc06790c500e211cc072905909b2108c0b240ef8f7e0492067c003177e033c03b894308f2129c55f8f470f7a20e425a8849033e1842076c6b70066257423a81e10bde01bc3718a550c66027202bc00308ea20641c08057072601ac82e808b076608ac0c98ca310ae3064254837481cb000c010822910b20c048db908d09b1033e3d2812e815f000c05780530012008c077871b01fe04c48ce811b02021bfc072879b025e01c40998ae10e6a41641068423060203b40b280cf0206270c8458d2d14a2382c68f8cbf04de20c2099d1a7055e129a072c00302c62efc09790c500ee0394115813282031c6c8368f99020104ce8fe85110bf104c600180af00a6002401180ef023e0e3409886ff0f3604bc08b807101e633e481f830108464162098c71b20da3e646c3848f072217fc4ae81d514a904be00180750dfe0dbc8ec90590a2200845708bf706f1045e00190c500ee0394115800303820cfa057c00300a6002401180ef007a467402887470e3604a40348175015e41b4080cd87091e0e4445288bf03aa470c08040af800601c43a386ff0f363d64398832b08f2125c1c7820d0452251422580af01da05940678103022e270c8458011107234b45288a4d21ee0b8416b8d1f197e16a412f83910ffe200c2ca84ed03fe07da094c7470942263c2c58f590dd613ac2588c5b08de1cfa034c003177e431403b80e5045605f45888737101601a42a440ef8006001c1c080ef0f5e14a4086c00300e6206417d810d05a21dc430283b11866144421287350042218c5fb837481df000c1c082a7229d001e001838110321d1c1c1904300a2417403583b306ba125c25e8007131e1cbc27584d5218a1fbc0db40538012014c07781118006178c332869300ea215c1f8822b177e0b8c06b82ab06021dd48d1820b10aa00ec2dc8bd104ba1b8a077c009006a008c8ce806101d7039c52891530151039e06080ee80c3000c17d83811c2e215c5df84a50a65014e0048035002601842f1847501d6014a030c009004600d4009919d0b3e1c2c031811b01fe01840198a5080c3030438d8f991b0e123c1c88357114a225445988bf11d20754462810100923e34073823b022201841e984910d7e20d2088c0c104463ea2080d08b143a06a4177840701520eb446681f481ff28848fc8a4a80c7000c17d83811c2e215c2688522804725840118a5f00c6037631f902118ba164c14a85af01ed0366625815a80c70024011806281873084001406380c6031c50f8a5d053e299c3cd806f00ba281c524804904b201ee120807b00ff3e34198861680c7297c531821b187e20d468f80c10006123c50f829f14ce04e437f835704b230845244023800600240118a630bc61994349800300ea215c1f8822b177e0b8c82780d70fd60c0404791a280a7119c2fc4023818225840778003091e00d4503801314ba008c731884b109a299c3e5868d0dfe0d5c50f8c21118a0124524804184823e32011c0350046281a01ac003071a17a41074023891e287c1198049149201ec79982410f55004e00184a31c5605c4029826310a900260048023006a02cc09d80b9020206ac0f486ed0d6e0bbc40285930065002601180410d6e004c5548a6512ea294c0048033880e0bbc0198cea8027010435b8023006a004c545898514da296c376811105de00c43c8902d100a164c031806f14fa238450c8b1d00fe28c2019cee916a60362009c0410d6e008c01a8df916aa07cc06e801301fe1adc5aa8df90026030c018878503e6018c037811b01ea07340cf85e70dda))) (q (q (ReplayFast.packedGroup 6 0xa082c14900050406304800281ff1dc400140fd86c2000a07cd0fb000503ce775800281e344a400140ef81821a3a076cb89000503a683a800281c7443c001408b8116000a06dc0c10a99034e1f48002819f385c00140cd8702000a05ec0f9000502ae5658002814f0bec00140a5867a000a04ec33f0005024e17e8002811b0f9c001405587be000a026c38d000500f60c9800305fa04b4046804d06de1882011c00300020cbc00180230002464c0d5838d05fa0f7c19c80d1007a027414e403d8002008c09d88e3011e0872011c003071a000417e83df067203448c9811f007a0274011901712d100f6001803d00020f7c17e838d20920ce43e480e9093601d419b838b2326047c254880d08ee12c4471808f0ba213040498379002218cc15681510006000404782fd07be0ce4068870b00aa20d42d587ff014a296c6278a30814b030400083970192347c65f8c5b06bd026e000839714fa288414f8a7680ab00041cb8a2315160a7c0478a84807b000c0009193071a0f7c02a80b7017206ac01e8261013a000c09081ab00020f7c0ac8281012a07c409f8c49041a0cfc0688c510b6216542cb864b066900f6001800111c600f202ac00300020cbc8c9838d07be047c02a809b013b07843be844f0832093204dc001072e026c04a8ba700471d6c0118a8a81370304018805907de138c8928d750312345c3778bd718861a3a02ac00300020e348c983df05fa00f420a83e911da015404d84d7196e08bc2228339098e053c900405581822d540008397006201647388833224a3d0c0c48054812b0004047c00307be0bf40f740818aa2000a000c153000101e6511837d14150196257800280471d6c003c0e7150100060008007004600ce0e2837d016d008e0038001004607a41b980b68047008c00180070276056406d908302e61dc411a8401189a2d9c42581f10f7a0262010c0030726078449980210dca11b40c990c505c6034a010c48d0929001e001800700020da40108e1316c600f42f781e11bae0534089824d05c2115422990c5080201e463740218006001c00083690726010c011806d0066016c01d80f500421e1403281190fe60b843e880d88077000c0118051008617ac06289cb206a00ec00e853f218a0a241da80aa8077000c2f580c51396008c02890351032239c5e8803b10263b4c6f48493076501b6518837d143100ce001804300ae038c08780f508ea014c40c839300020da441888330c660f2c372803305c20b8c22080d900ee050c2128081049500ce3fd8fbd089900865aa883118ba191452f81b91505001e00080071c26047c5b1803304d60082019ca2706e62942010c003000e0004709803d06d2039446b808f1f320084385811f1b0e0294341868b00da025441880330f1a450c52a40959a2e192404a8a22806720c4019883480e3000c67c8071022d01b600180011c260da43cd86ff025e045c862872701e608a41958b8900d90086003808f16aa008454c81231541008600180070002384c01e8b5501ea0da4072811f011e3e6406780a50d061a2c066809d0f7a008440380bd21220dbc03b8cb705c605fa04ec913013a212a010c0030132029c0108707098602f42eb85e106de044c09b90c523b60cfc3c2820d187e111a053c06d014e02f2072c0031bae00d42f4905702ae42440da863309a23e1482f807700b220e44d340cf81822d54554826514b6238454586ed17ae40b42d88ea104a901b62118d6b00d902f61b58379032235fa053c7051abe01b2052c2c319d6091204cc099086e112c1b58499047a064465b90ce813b1a2c05340078006023c0008007013a018401b80a501d620d41e5815b01a2401c4b480e71515029600182fb00020da43028cc6813b000c5aa809d023e036c0b9875b08022a2c5b38a80813b2d5407d80eb019e039c1be8a30800f000c40c808f00020da404e80eb014a018c044808b20ba001c1d98163017a204c06c814305c208d40db83cb106a09946268d16817b10dc69f40a58006206417d80a501ca151c21b80cd0fa2112c05e849906d6064465b40eb944e0df450740e586c2204c42e80d8813b000c40c80db05a2420c08a87710c0a0ec404e8511046a081410085e1096235ac2b7878301ca453c3d7810c81cb39c439f40d98006206489f8360819b00c47cc80591066091c3248d170c9a0f4c6c389690199033e4a88a19141e3e640dc408f800229b41c2808f143e0224078408f8006206417d800106d2023c4068de10e0a0eca066c209086a144a061c0c1106a24542d8408f8062138c02c88330312299c53286ef1e86023a01bc63f006d02ce210816123b6059204ec4371f11025e3ad8a0a802f14243e180168003054c000408f8182299402acbd70d1d00be001879b0dfe108458340099a060562000c001027602cc05b802f00020154004808f00b6013e0d5813b009e0562047c001016e04ec059809702110156000813b016602dc0178009000202cc02a8057016e04ec8fc81e900060bec09d8819011208c40f8884b01fa3132044c6ff0185015605b813b00c600be31d81e8800301540008a6d00121c2c5188089151618fc0478a5b005e28c452d824105de2a2c2c9809d14fa375c5968805155e16a4375900b0f3611e439a8103041a02bc86d8a18813b296c1778a8b0b26003c2af408f8002) (ReplayFast.packedGroup 6 0x147c066803a802317ac062858f00aa03dc05181dd00221b9c00e84bf03be01dc29f9034803700040098017058a00040df809f0086158a00bc0010016005c09a85930026042c37683250002001c08581350b2618fc066803b0033000409a8c770319005e0008013022e047416382c50086065c058840710fe06fa009c0010016002400382c5001b039c0dd400b80020b140068013002e002c0d080190aee065a00cc00b00aa024c06685150042127c84680ec802f000400682c5058e005c0cb80b1037e00040238001080e01bc0e340178002004c00680170342007c000810b026a043c2f8818c802f014c65b805c8027020c006c001000e06ec0068013026a19240478059000d004e000800d058a04140cb81bf008a011a006c00103760b14163800d032e004c09a80070002042c3768ea104b2361c24783570002001c004810b1d96145c1044013800200340588197058e0b140df815d023a001c026806501c9003600080070376003409a864900b2206406680a7002603fc06c881301fa3b4c07c40138fa20262006c8190002001c08580cd014e037c07481a0801300040d64007832a00060a98023001a0714004801303d204ec003800100aa02dc10e82410f3603dc047804f0096048447d82d909ca00fc05688388027004c004c00d000e04ec00b8019003608c408880088037000405b81e90482015401180930dfe1e6c0bc8bb501e20a6c10680810149006600b800d000e000402a813b082a034c0148113177e002408087bd000608c200bc00d000e000409d8063008a0872006c017001a008c0098e12802f0034003802300020e5c0368e13068200a407581e300c50056089808b0c05004e000805500460b24089400d8002004c0038017001a00542cf80550046024c00c801b0d6e031c04d802514622abc52d82ff04821f0c284820d03fa15b4052865901a2041c86e4025802a00041cb816704b20094024807a804b28ac6a78e630a1215aa00dc01700020e5c00d80c91541006e01180070002004c2cf8017001a005400c919d0e160e5c324802d106220d42628295004a28c45578a5b0482006c5c18f5d01b6030c3e08459039e0eec36540258c9232fc68f80070e8e008c000859f003201441cb816702520964034835702ea1f7c08f4019819a022c065401780260004047801580464674000839701b9004e0038015001a0094011919d00a2044400c8013022a009c04d906d0092008c8ce80e70306005c5574013800e004c836802d81360034011919d005a28c455782ff14b6012412087c3003607f40c187331f1900b6000839702ce123c12c8d8906ae021c17c88c51186240c0168049008100b65158d4f13661bd46268c5b0d060354259878f18e100660888001001a008c02880550126018c08480cd0226206408a8027041a0344342809a802b008c003919d0032005454580070002288c04780e712162a040258a6f00920224526906104b204ac3d54015800e0444003879b0dfe2ed4011919d000201540478461022a05e4078802d002a01cc539909704b204ac024807e805b0bfc10680d70102038a00cc0231432282c00a8111141d005637f879b00020e5c10380e700cd00360118001072e28641088a12800f054c003400b807a0234016400780160064003800d043a04ea006c00702760034003800b000200640f481ab00aa00b42c980b90dda20141788023038a1224816874f0406242c12c812b072200e41d586330c8212040ee80c1002a048200cc00100aa0062016c093025a02fc01e400d8e9e001c09d800b035605642ad80948017054c0068007001604ec118802d00860872016c00700110036003800b016a04ec1188001017202dc082895b048207a2005c007016e000408281e90482008c019802d02a604ec05c81c504060e5c12c8bad066204ac1ac8357165e231404f8f8d02b201243438b67001a12e4298800a805b011400040198046000428a8019019a42346a0809c800f054c003402580020e5c0508a8a800f00040038105033a2d54738803100020e5c418883317ae3d0c0c480ee800f2d54000805500ea023c00380a3004a03dc0118093106220d43c28295005a03142c785eb1072004403e86e703162f8c22480f8805b01d4003802301ea00b404b81cd00f22a2c5418a2314de067c485804912f61d22003c02d12d2001c54540258002023c01186330c7e00dc31c86430c8a25a4505807915162a0c51181dd004a29ba04fc169013d01d6000810516aa0e5c047810d106220d43c2809f01f61e4406d81750176179403a80bc8177008c709811500020e5c41880fb0f22036c0c080bb01ce1b2c6f28a1914fa132c4bd40bb941e02ec53941159462039c513410d8002023c01181051c26167c31986390c86191405e85e50bc629cc54c8a271542283c012cf390049027e04f81b303c901d614780750a6a14fc4bf810c820b015400c8d41021102f600085bb0b7e02f465b81150a3a09f40828838822b0494091807704ea087a016c63f005a20c207bc41704f60452016c5930c7e00041cb88350b520a54016852b01ed04ae3488186818303040f5402581820092001c43b0005032e0658002824b1c3400141238362000a08fc0c10271046e6858002823323b400141178432000a08ac8830005044e0ad8002821b209c001410993fe)) (q (ReplayFast.packedGroup 4 0x34c08c80148007002c0028009001a003c3cd86ff00aa046c0518003107210640ec87e901561144372815f0fce0384144400381ee000c2728091088210f42c3808501e61b92007c00100aa04d4049802b05890036003800100160014006801f1ab604440dd400d8002002400586ff0f362ed400282c5022206ec3438ca501261de40018d29012245040678084801300040038005002204d42c9800b0012068400f86f51ab606ec02d83248013000400581bf00220b1c162800900b6003c0cb80b11bae00041208407038e02bc081834e801300240038001058a0034002401180020b1c0058061006a065c009811c800b001c0008011058a005c04781a1003e001400c81bb08ea049a00bc0010022002c0df82c5002e068400f80190376015c28f40198002001c61f8134802f0004163800b058a02240cb8ac90002002c3cd86ff002206fc16287bd005e1de4404844b06de005c23a806f00d611cc05984d8802f00041638089032e101c05881c7009a01c2008c001001600d4008811c802700040df8371048202a416240118002002c03182c50022023c0d0801f000a001c6338683024d004600081bf032e0dc412082c501520b1a005c0010016006c0098017058a00440008007026a164c31f80190215004600081bf00aa017c02880110342) (ReplayFast.packedGroup 1 0x2a6000400382c5000a000c00f8d5b0376068400581bf001a002428f8055019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446982 : (runProg 6 (evenMask 217) (s2446982,get4 s2446982 0) p2446982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h64 h84 h96 h105 h107 h115 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446982 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2927 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),(R Z4015 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1534,Z2265⟩,⟨⟨(R u7 Z294 7),Z3376,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1701,Z2381⟩,⟨⟨Z473,Z3668,Z473,Z473⟩,(R u121 Z1252 121),Z1880,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z647 6),Z3935,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1402 96),(R u120 Z2040 120),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3098,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,(R Z4036 u84 84),Z868,Z868⟩,(R u96 Z1567 96),Z2306⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3427,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4146,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1731,(R u107 Z2415 107)⟩,⟨⟨Z528,Z3754,Z528,Z528⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1915 6),Z2571⟩,⟨⟨(R u7 Z688 7),Z3951,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1439,Z2122,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z907 51),Z4058,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u96 Z1621 96),Z2336⟩,⟨⟨(R Z391 u137 137),Z3521,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1130 7),(R u107 Z1783 107),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z565,Z3895,Z565,Z565⟩,Z1322,(R u70 Z1950 70),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3975,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),(R (R Z2167 u105 105) u122 122),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3263 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z4081,Z1019,Z1019⟩,(R u1 Z1653 1),Z2359⟩,⟨⟨Z440,Z3610,Z440,Z440⟩,(R u120 (R u96 Z1198 96) 120),Z1839,Z2483⟩,⟨⟨Z610,Z3911,Z610,Z610⟩,Z1371,(R u71 Z1991 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u96 Z784 96),Z3993,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1509 96),(R u107 (R Z2222 u105 105) 107),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2938 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z4020,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1549,Z2269⟩,⟨⟨(R u71 Z301 71),Z3384,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1067 6),Z4121,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2386⟩,⟨⟨(R Z496 u43 43),Z3691,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1260 121),Z1886,(R Z2537 u115 115)⟩,⟨⟨(R u6 Z653 6),Z3939,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1408 96),Z2048,Z2759⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3102 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,(R Z4041 u84 84),Z880,Z880⟩,Z1572,(R Z2324 u105 105)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1742,(R u107 Z2420 107)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3810,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1297,(R u6 Z1923 6),Z2580⟩,⟨⟨(R u7 Z697 7),Z3957,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2787⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z161,Z161⟩,⟨Z935,Z4063,Z935,Z935⟩,(R u96 Z1630 96),Z2341⟩,⟨⟨(R u65 Z405 65),Z3547,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1803,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1962 7),Z2687⟩,⟨⟨Z735,Z3979,Z735,Z735⟩,(R Z1480 u125 125),(R u107 Z2202 107),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3320,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨Z450,Z3633,Z450,Z450⟩,(R u57 Z1223 57),Z1847,(R Z2487 u128 128)⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1375,(R u71 Z1999 71),Z2730⟩,⟨⟨(R u1 Z798 1),Z3999,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,(R u107 Z2253 107),(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u107 Z3028 107) 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z4025,Z847,Z847⟩,(R Z1555 u32 32),Z2280⟩,⟨⟨(R u71 Z309 71),Z3390,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1074 6),Z4135,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1718,Z2398⟩,⟨⟨Z506,Z3699,Z506,Z506⟩,Z1271,Z1895,Z2551⟩,⟨⟨(R u70 Z668 70),Z3943,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,Z2059,Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z895 u84 84),(R Z4047 u84 84),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1578,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4165,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R u107 Z2425 107)⟩,⟨⟨Z554,Z3817,Z554,Z554⟩,Z1309,(R u70 Z1935 70),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3963,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z3237 u59 59) u61 61) u191 191),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z950 u115 115),Z4069,(R Z950 u115 115),(R Z950 u115 115)⟩,(R (R u96 Z1637 96) u128 128),Z2346⟩,⟨⟨Z421,Z3583,Z421,Z421⟩,(R u71 Z1153 71),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2466⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1351,(R u7 Z1971 7),Z2701⟩,⟨⟨(R Z760 u32 32),Z3983,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1488,(R u107 Z2213 107),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3327,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4104,Z1035,Z1035⟩,(R u65 Z1679 65),Z2368⟩,⟨⟨Z457,Z3642,Z457,Z457⟩,(R u57 Z1231 57),Z1851,(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3923,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u71 Z2004 71),Z2738⟩,⟨⟨(R u1 Z806 1),Z4005,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1518 96),(R u107 Z2257 107),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 (R u107 Z3041 107) 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z4031,Z858,Z858⟩,(R u96 Z1563 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z313 71),Z3417,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4140,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1724,Z2411⟩,⟨⟨(R u107 Z516 107),Z3742,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1277,Z1905,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3947,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1429,(R u57 Z2081 57),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3204,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z900,Z4052,Z900,Z900⟩,(R u96 Z1615 96),Z2332⟩,⟨⟨(R u1 Z379 1),Z3500,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R Z1768 u43 43),Z2437⟩,⟨⟨Z558,Z3825,Z558,Z558⟩,(R Z1318 u122 122),(R u70 Z1944 70),(R u51 Z2610 51)⟩,⟨⟨(R u71 Z720 71),Z3969,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,Z2161,Z2797⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3258 u125 125) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4075,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1644 1),Z2354⟩,⟨⟨Z431,Z3602,Z431,Z431⟩,Z1163,Z1830,Z2474⟩,⟨⟨(R Z601 u5 5),Z3907,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1360,(R u7 Z1977 7),Z2707⟩,⟨⟨(R u96 Z775 96),Z3987,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1500,(R u107 (R Z2218 u105 105) 107),Z2846⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4110,Z1043,Z1043⟩,Z1693,Z2374⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,Z1237,(R Z1874 u5 5),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3929,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1390,Z2022,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z821 65),Z4011,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1523 96),Z2261,(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2928 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z832 65),Z4016,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1545,Z2266⟩,⟨⟨(R u7 Z295 7),Z3378,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z4116,Z1057,Z1057⟩,Z1704,Z2382⟩,⟨⟨Z474,Z3670,Z474,Z474⟩,(R u121 Z1255 121),Z1881,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z648 6),Z3936,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1404,Z2042,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3099 u122 122) u128 128),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,(R Z4037 u84 84),Z870,Z870⟩,(R u96 Z1569 96),Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3441,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1733,Z2416⟩,⟨⟨Z532,Z3755,Z532,Z532⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1918 6),Z2573⟩,⟨⟨(R u7 Z691 7),Z3952,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,Z2124,Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z913 51),Z4060,(R u51 Z913 51),(R u51 Z913 51)⟩,(R u96 Z1624 96),Z2337⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R Z1795 u115 115),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z569,Z3896,Z569,Z569⟩,Z1333,(R u70 Z1951 70),(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3976,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),(R (R Z2168 u105 105) u122 122),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3317,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z4082,Z1022,Z1022⟩,(R u1 Z1655 1),Z2360⟩,⟨⟨Z442,Z3611,Z442,Z442⟩,(R u120 (R u96 Z1204 96) 120),Z1842,(R Z2484 u128 128)⟩,⟨⟨Z612,Z3912,Z612,Z612⟩,Z1372,(R u71 Z1993 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z787,Z3994,Z787,Z787⟩,(R u96 Z1510 96),(R u107 Z2250 107),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2943 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z4021,Z840,Z840⟩,Z1550,Z2275⟩,⟨⟨(R u71 Z302 71),Z3385,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1069 6),Z4122,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,Z2390⟩,⟨⟨(R Z500 u43 43),Z3694,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1261 121),Z1889,Z2541⟩,⟨⟨(R u70 Z661 70),Z3940,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,(R u120 Z2049 120),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3104 u122 122) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,(R Z4043 u84 84),Z889,Z889⟩,Z1573,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3469,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4159,Z1105,Z1105⟩,Z1743,(R u107 Z2421 107)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3811,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1301,(R u6 Z1924 6),Z2583⟩,⟨⟨(R u7 Z700 7),Z3958,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2788⟩⟩,⟨⟨⟨Z162,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z162,Z162⟩,⟨(R (R Z947 u84 84) u115 115),Z4065,(R (R Z947 u84 84) u115 115),(R (R Z947 u84 84) u115 115)⟩,(R u96 Z1634 96),Z2342⟩,⟨⟨(R u65 Z408 65),Z3550,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1148 71),Z1806,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1965 7),(R u120 Z2690 120)⟩,⟨⟨Z739,Z3980,Z739,Z739⟩,Z1481,(R u107 Z2203 107),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3321,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z4088,Z1031,Z1031⟩,(R u65 Z1670 65),Z2365⟩,⟨⟨Z451,Z3635,Z451,Z451⟩,(R u57 Z1225 57),Z1848,Z2488⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,Z1377,(R u71 Z2000 71),Z2732⟩,⟨⟨(R u1 Z800 1),Z4000,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,(R u107 Z2254 107),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3029 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z4027,Z849,Z849⟩,(R Z1558 u32 32),Z2283⟩,⟨⟨(R u71 Z310 71),Z3412,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1076 6),Z4137,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1720,(R Z2404 u43 43)⟩,⟨⟨(R u107 Z507 107),Z3701,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1272,(R Z1900 u69 69),Z2560⟩,⟨⟨(R u70 Z670 70),Z3944,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1420 96),(R u57 Z2070 57),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u84 84),Z4048,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1579,Z2329⟩,⟨⟨(R u1 Z373 1),Z3489,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u51 Z1749 51),(R u107 Z2427 107)⟩,⟨⟨Z555,Z3821,Z555,Z555⟩,Z1312,(R u70 Z1938 70),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3964,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,Z2154,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3255,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z954,Z4070,Z954,Z954⟩,(R (R u96 Z1638 96) u128 128),Z2348⟩,⟨⟨Z424,Z3585,Z424,Z424⟩,(R u71 Z1155 71),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2468⟩,⟨⟨Z590,Z3904,Z590,Z590⟩,Z1355,(R u7 Z1973 7),Z2703⟩,⟨⟨(R Z763 u32 32),Z3984,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1490,(R u107 Z2214 107),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3328,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4105,Z1037,Z1037⟩,(R u65 Z1682 65),Z2369⟩,⟨⟨Z459,Z3644,Z459,Z459⟩,(R u57 Z1232 57),Z1852,(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3924,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,Z2005,Z2739⟩,⟨⟨(R u1 Z808 1),Z4006,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1519 96),(R u107 Z2258 107),(R (R u120 Z2906 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,(R Z4032 u84 84),Z860,Z860⟩,(R u96 Z1564 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3422,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1725,Z2412⟩,⟨⟨(R u107 Z519 107),Z3743,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1286,(R u6 Z1909 6),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3948,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,(R u57 Z2083 57),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z902 51),Z4054,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1616 96),Z2333⟩,⟨⟨(R u1 Z382 1),Z3501,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1126 7),Z1773,Z2439⟩,⟨⟨Z560,Z3854,Z560,Z560⟩,(R Z1319 u122 122),(R u70 Z1946 70),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3970,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,(R (R Z2164 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3259 u125 125) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4076,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨Z433,Z3606,Z433,Z433⟩,(R (R Z1187 u32 32) u56 56),Z1833,Z2476⟩,⟨⟨(R Z602 u5 5),Z3908,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1366,(R u7 Z1978 7),Z2712⟩,⟨⟨(R u96 Z777 96),Z3988,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1502 u32 32),(R u107 (R Z2219 u105 105) 107),Z2847⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3372,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4111,Z1045,Z1045⟩,Z1695,Z2377⟩,⟨⟨Z468,Z3663,Z468,Z468⟩,(R u121 Z1246 121),(R Z1875 u5 5),(R u57 Z2505 57)⟩,⟨⟨(R u6 Z641 6),Z3930,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1391,(R Z2034 u56 56),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z824 65),Z4012,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2262,(R (R u120 Z2910 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z834 65),Z4017,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1546,Z2267⟩,⟨⟨(R u7 Z296 7),Z3380,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4118,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,Z2384⟩,⟨⟨Z477,Z3689,Z477,Z477⟩,(R u121 Z1257 121),Z1883,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z650 6),Z3937,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1405,(R u120 Z2043 120),Z2753⟩⟩,⟨⟨⟨Z35,(R (R Z3100 u122 122) u128 128),Z35,Z35⟩,⟨Z876,(R Z4039 u84 84),Z876,Z876⟩,(R u96 Z1570 96),Z2317⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3443,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2418⟩,⟨⟨Z538,Z3756,Z538,Z538⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1920 6),Z2577⟩,⟨⟨(R u7 Z694 7),Z3955,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1450 u61 61) u157 157),Z2126,Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z916 51),Z4061,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1625 96),Z2339⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),Z1799,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z574,Z3897,Z574,Z574⟩,Z1336,Z1952,(R u120 Z2684 120)⟩,⟨⟨(R u71 Z730 71),Z3977,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R Z2169 u122 122),Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3318,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z4083,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2361⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,Z1216,Z1844,(R Z2485 u128 128)⟩,⟨⟨Z613,Z3915,Z613,Z613⟩,Z1373,(R u71 Z1994 71),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z792,Z3997,Z792,Z792⟩,(R u96 Z1511 96),(R u107 Z2251 107),(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z4023,Z845,Z845⟩,Z1552,Z2276⟩,⟨⟨(R u71 Z303 71),Z3386,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1071 6),Z4132,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,Z2392⟩,⟨⟨Z503,Z3696,Z503,Z503⟩,Z1263,Z1890,Z2547⟩,⟨⟨(R u70 Z664 70),Z3941,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1413 96),(R u120 Z2051 120),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3158,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z892 u84 84),(R Z4045 u84 84),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3470,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4160,Z1110,Z1110⟩,Z1744,Z2422⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3813,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1303,(R u6 Z1925 6),Z2586⟩,⟨⟨(R u7 Z701 7),Z3961,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2790 120)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z163,Z163⟩,⟨(R (R Z948 u84 84) u115 115),Z4066,(R (R Z948 u84 84) u115 115),(R (R Z948 u84 84) u115 115)⟩,(R (R u96 Z1635 96) u128 128),Z2343⟩,⟨⟨(R u65 Z411 65),Z3555,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2463⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1967 7),(R (R Z2697 u84 84) u115 115)⟩,⟨⟨Z746,(R Z3981 u84 84),Z746,Z746⟩,Z1486,(R u107 Z2205 107),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3323,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z4089,Z1032,Z1032⟩,(R u65 Z1673 65),Z2366⟩,⟨⟨Z453,Z3639,Z453,Z453⟩,(R u57 Z1226 57),Z1849,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z622,Z3921,Z622,Z622⟩,Z1378,(R u71 Z2002 71),Z2733⟩,⟨⟨(R u1 Z802 1),Z4001,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1516,(R u107 Z2255 107),(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u107 Z3037 107) 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z4029,Z854,Z854⟩,(R u96 Z1561 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z311 71),Z3413,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1077 6),Z4138,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1721,(R u107 Z2409 107)⟩,⟨⟨(R u107 Z510 107),Z3703,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1274,(R Z1901 u69 69),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),(R Z3945 u84 84),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1425 u84 84),(R u57 Z2072 57),(R Z2775 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z4049,Z898,Z898⟩,Z1586,Z2330⟩,⟨⟨(R u1 Z376 1),Z3491,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4167,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u51 Z1752 51),Z2432⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,Z1316,(R u70 Z1940 70),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3965,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,Z2156,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3256,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z972 u148 148),Z4072,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R u96 Z1639 96) u128 128),Z2351⟩,⟨⟨Z425,Z3598,Z425,Z425⟩,(R u71 Z1156 71),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2470⟩,⟨⟨Z596,(R Z3905 u84 84),Z596,Z596⟩,Z1356,(R u7 Z1974 7),Z2704⟩,⟨⟨(R u96 Z768 96),Z3985,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1491,(R u107 Z2215 107),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3351,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4106,Z1039,Z1039⟩,(R u65 Z1685 65),Z2371⟩,⟨⟨Z460,Z3645,Z460,Z460⟩,(R u57 Z1234 57),Z1860,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z633,Z3925,Z633,Z633⟩,Z1385,Z2011,Z2742⟩,⟨⟨(R u1 Z811 1),Z4009,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1520 96),(R u107 Z2259 107),(R (R u120 Z2907 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3086,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,(R Z4033 u84 84),Z863,Z863⟩,(R u96 Z1565 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z315,Z3424,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4144,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1727,(R u107 Z2413 107)⟩,⟨⟨Z521,Z3746,Z521,Z521⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1912 6),Z2568⟩,⟨⟨(R u70 Z679 70),Z3949,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,(R Z2086 u43 43),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z903,Z4055,Z903,Z903⟩,(R u96 Z1618 96),Z2334⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u107 Z1774 107),Z2444⟩,⟨⟨Z563,Z3866,Z563,Z563⟩,(R Z1320 u122 122),(R u70 Z1947 70),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3973,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1468,(R Z2165 u105 105),Z2806⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u125 125) u128 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z977 u52 52) u148 148),Z4078,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u1 Z1649 1),Z2357⟩,⟨⟨Z434,Z3608,Z434,Z434⟩,(R u96 Z1191 96),Z1836,Z2479⟩,⟨⟨(R Z604 u5 5),Z3909,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1369,(R Z1979 u167 167),Z2713⟩,⟨⟨Z778,Z3991,Z778,Z778⟩,(R Z1505 u32 32),(R u107 (R Z2220 u105 105) 107),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3373,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4112,Z1048,Z1048⟩,Z1696,Z2379⟩,⟨⟨Z469,Z3665,Z469,Z469⟩,(R u121 Z1249 121),(R Z1878 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z642 6),Z3933,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1395,(R Z2035 u56 56),Z2749⟩,⟨⟨(R u65 Z826 65),Z4013,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,Z2263,(R (R u120 Z2911 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u121 Z2936 121),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z835 65),Z4018,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1547,Z2268⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3382,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1065 6),Z4120,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1707,Z2385⟩,⟨⟨Z480,Z3690,Z480,Z480⟩,(R u121 Z1258 121),Z1884,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z651 6),Z3938,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1407 96),(R u120 Z2045 120),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3101 u122 122) u128 128),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,(R Z4040 u84 84),Z878,Z878⟩,Z1571,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1741,(R u107 Z2419 107)⟩,⟨⟨(R Z548 u140 140),Z3757,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1296,(R u6 Z1921 6),Z2579⟩,⟨⟨(R u7 Z695 7),Z3956,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1451 u61 61) u157 157),Z2135,Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3231,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z4062,Z919,Z919⟩,(R u96 Z1627 96),Z2340⟩,⟨⟨(R u65 Z402 65),Z3546,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),Z1800,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z575,Z3898,Z575,Z575⟩,(R (R Z1344 u59 59) u155 155),Z1958,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z732 71),Z3978,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),(R u107 Z2201 107),Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3319,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1658 1),Z2362⟩,⟨⟨Z446,Z3632,Z446,Z446⟩,(R u57 Z1220 57),Z1846,(R Z2486 u128 128)⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,Z1374,(R u71 Z1997 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z3998,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,(R u107 Z2252 107),(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3026 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z846,Z4024,Z846,Z846⟩,Z1553,Z2278⟩,⟨⟨(R u71 Z308 71),Z3388,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1717,Z2396⟩,⟨⟨(R u107 Z504 107),Z3697,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1269,Z1892,Z2548⟩,⟨⟨(R u70 Z667 70),Z3942,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1414 96),(R u120 Z2054 120),Z2762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3178,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z894 u84 84),(R Z4046 u84 84),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1576,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z368,Z3471,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4161,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1745,Z2424⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3816,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1307,(R Z1926 u166 166),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1455,(R (R Z2142 u58 58) u170 170),(R u120 Z2791 120)⟩⟩,⟨⟨⟨Z164,(R (R (R Z3236 u59 59) u64 64) u191 191),Z164,Z164⟩,⟨(R (R Z949 u84 84) u115 115),Z4068,(R (R Z949 u84 84) u115 115),(R (R Z949 u84 84) u115 115)⟩,(R (R u96 Z1636 96) u128 128),Z2345⟩,⟨⟨(R Z417 u105 105),Z3582,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1152 71),(R (R Z1821 u44 44) u164 164),Z2465⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1968 7),Z2700⟩,⟨⟨Z752,(R Z3982 u84 84),Z752,Z752⟩,Z1487,(R u107 Z2206 107),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3325,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z4102,Z1034,Z1034⟩,(R u65 Z1676 65),Z2367⟩,⟨⟨Z454,Z3641,Z454,Z454⟩,(R u57 Z1229 57),Z1850,(R u57 Z2493 57)⟩,⟨⟨Z625,Z3922,Z625,Z625⟩,Z1379,(R u71 Z2003 71),Z2736⟩,⟨⟨(R u1 Z804 1),Z4002,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,(R u107 Z2256 107),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3038 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z4030,Z856,Z856⟩,(R u96 Z1562 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z312 71),Z3415,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1722,Z2410⟩,⟨⟨(R u107 Z513 107),Z3706,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1275,(R Z1902 u69 69),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),(R Z3946 u84 84),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R u57 Z2074 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨Z88,(R (R (R Z3183 u58 58) u61 61) u190 190),Z88,Z88⟩,⟨Z899,Z4051,Z899,Z899⟩,(R u96 Z1614 96),Z2331⟩,⟨⟨(R u1 Z377 1),Z3495,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),(R u51 Z1758 51),Z2435⟩,⟨⟨Z557,Z3824,Z557,Z557⟩,(R Z1317 u122 122),(R u70 Z1941 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,Z2158,Z2796⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3257,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4074,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1640,Z2352⟩,⟨⟨Z428,Z3599,Z428,Z428⟩,Z1158,Z1828,Z2472⟩,⟨⟨Z599,(R Z3906 u84 84),Z599,Z599⟩,Z1358,(R u7 Z1976 7),Z2706⟩,⟨⟨(R u96 Z771 96),Z3986,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1499,(R u107 (R Z2217 u105 105) 107),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3352,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4108,Z1041,Z1041⟩,(R Z1687 u105 105),Z2372⟩,⟨⟨Z463,Z3651,Z463,Z463⟩,(R u57 Z1235 57),Z1869,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z635 6),Z3926,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1389,Z2016,Z2745⟩,⟨⟨(R Z814 u145 145),Z4010,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1522 96),Z2260,(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3087,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,(R Z4034 u84 84),Z866,Z866⟩,(R u96 Z1566 96),Z2304⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3425,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4145,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1730,(R u107 Z2414 107)⟩,⟨⟨Z527,Z3749,Z527,Z527⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1914 6),Z2570⟩,⟨⟨Z686,Z3950,Z686,Z686⟩,Z1433,Z2117,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u51 Z905 51),Z4056,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 Z1619 96),Z2335⟩,⟨⟨(R u1 Z386 1),Z3519,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R u107 Z1777 107),Z2450⟩,⟨⟨Z564,Z3868,Z564,Z564⟩,(R Z1321 u122 122),(R u70 Z1949 70),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3974,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1471,(R (R Z2166 u105 105) u122 122),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3261 u125 125) u128 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1004,Z4079,Z1004,Z1004⟩,(R u1 Z1650 1),Z2358⟩,⟨⟨Z437,Z3609,Z437,Z437⟩,(R u120 Z1193 120),Z1837,(R Z2482 u128 128)⟩,⟨⟨Z609,Z3910,Z609,Z609⟩,Z1370,(R u71 Z1988 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u96 Z781 96),Z3992,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1508 96),(R u107 Z2221 107),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3375,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,Z2380⟩,⟨⟨Z472,Z3666,Z472,Z472⟩,(R u121 Z1251 121),Z1879,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z644 6),Z3934,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1400 u32 32),(R Z2036 u56 56),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z828 65),Z4014,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,Z2264,(R u57 Z2926 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446982 ok2446982)
