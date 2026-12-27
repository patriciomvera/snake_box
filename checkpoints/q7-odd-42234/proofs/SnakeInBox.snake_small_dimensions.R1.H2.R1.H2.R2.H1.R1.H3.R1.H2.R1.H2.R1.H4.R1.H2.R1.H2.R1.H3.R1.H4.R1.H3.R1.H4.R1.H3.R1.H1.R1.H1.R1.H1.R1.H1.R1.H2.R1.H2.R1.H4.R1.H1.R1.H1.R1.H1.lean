import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2441057 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 98967321215016) (lf 286739) (lf 286739)) (lf 15906349229) (lf 14027432133) (lf 140203907735727)) (node (lf 152834129715218) (lf 103915996995733) (lf 121510599237781) (lf 69826438225983)) (node (lf 6375858207) (lf 8389107771) (lf 827491) (lf 3178789)) (node (lf 3154452519) (lf 14161633475) (lf 1071986469458690250) (lf 3375461))) (node (node (node (lf 1679517) (lf 131953475846196) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 14027448523) (lf 132507192074449)) (node (lf 7969714099905612644488) (lf 104465551376534) (lf 12765570287405265141786) (lf 141304359002353)) (node (lf 10805821596) (lf 139100906021037) (lf 1603340847750594628) (lf 3522863)) (node (lf 101716705222823) (lf 116561924366530) (lf 62129722662989) (lf 3285391))) (node (node (node (lf 10134659219) (lf 131955623329876) (lf 10134659219) (lf 10134659219)) (lf 97318524526761) (lf 925777) (lf 1859795)) (node (lf 120409073885339) (lf 101716973658265) (lf 121510733455565) (lf 3416479)) (node (lf 15235080355) (lf 69823216705567) (lf 1062977070777794724) (lf 3277119)) (node (lf 10994520702001000833058) (lf 1663051) (lf 139104127639725) (lf 3449251))) (node (node (node (lf 10182836931263069331474) (lf 136354743648356) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12550840499) (lf 14698569875) (lf 140754200232120)) (node (lf 10805813403) (lf 105016045559963) (lf 8523604047) (lf 3244303)) (node (lf 99517145063587) (lf 1441185969646010400) (lf 61030211084363) (lf 3375445)) (node (lf 3020251173) (lf 129207314768067) (lf 69826572574827) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 119858042454056) (lf 1335443) (lf 1335443)) (lf 3288719399) (lf 15906480325) (lf 1144046262788374702)) (node (lf 10671546515) (lf 103915996881045) (lf 990910679573217428) (lf 1720444884026638398)) (node (lf 14966595743) (lf 68723570860077) (lf 811075) (lf 3211559)) (node (lf 11745435815) (lf 5704818755) (lf 1071985919098699946) (lf 3359079))) (node (node (node (lf 647215) (lf 116560715481146) (lf 647215) (lf 647215)) (lf 12819226791) (lf 16040714443) (lf 141303419314385)) (node (lf 7969822190145161560200) (lf 8120639541) (lf 121510733439179) (lf 141304291885296)) (node (lf 2617548835) (lf 851282596235411612) (lf 128108474425541) (lf 3309873)) (node (lf 128105521160357) (lf 125358554316997) (lf 68726792429645) (lf 3457393))) (node (node (node (lf 10403111059) (lf 1785946) (lf 10403111059) (lf 10403111059)) (lf 97318457409704) (lf 16107839692) (lf 2039929)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 139103053766813) (lf 3547567)) (node (lf 1351717) (lf 17114325179) (lf 196819158614054) (lf 3440961)) (node (lf 102815948431523) (lf 58829979607107) (lf 139104396091597) (lf 3187075))) (node (node (node (lf 117108257235091) (lf 136355146301546) (lf 117108257235091) (lf 117108257235091)) (lf 1466531) (lf 186922681647172) (lf 208915598770236)) (node (lf 10805813397) (lf 105015911276715) (lf 140202699612319) (lf 3178773)) (node (lf 125906229436579) (lf 1597507) (lf 13355938164705535475754) (lf 3490133)) (node (lf 4094009381) (lf 1679437) (lf 7584210991) (lf 92369177608216)))) (node (node (node (node (lf 2751668233) (lf 136350717116456) (lf 2751668233) (lf 2751668233)) (lf 7449468971) (lf 5436465227) (lf 62129856946257)) (node (lf 10330428900450345598996) (lf 846776247694688404) (lf 136903762026649) (lf 141304358756543)) (node (lf 12819095703) (lf 8389107765) (lf 15772459235) (lf 3424553)) (node (lf 26940786663461) (lf 5704884293) (lf 62129722712141) (lf 3359083))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 8781650092566125297862) (lf 8892402629997261095088)) (node (lf 50031738740763) (lf 8120639529) (lf 122610245066907) (lf 3187075)) (node (lf 3422871587) (lf 1135011022027194524) (lf 130307766132933) (lf 3424565)) (node (lf 8560118009301034123428) (lf 5302181955) (lf 132507057873125) (lf 3359091))) (node (node (node (lf 7748434236364146507923) (lf 2031736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 5704933395) (lf 25233924152)) (node (lf 981886983818403986) (lf 33539064487979) (lf 995415378645057692) (lf 3178765)) (node (lf 55528894275619) (lf 17114325151) (lf 136904835899561) (lf 3457353)) (node (lf 129204361715875) (lf 120410416455883) (lf 9298240007368016167116) (lf 3416479))) (node (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 186922681532436) (lf 141304224653501)) (node (lf 14832345237) (lf 855787295844221098) (lf 139652943691934) (lf 3326229)) (node (lf 125906229502117) (lf 5033746499) (lf 131407546245291) (lf 3318163)) (node (lf 11879686315) (lf 5436448837) (lf 7449960527) (lf 1245208)))) (node (node (node (node (lf 368669) (lf 116560312827956) (lf 368669) (lf 368669)) (lf 91277957943850287122169894) (lf 6375989323) (lf 13577312605488510795824)) (node (lf 119309428007063) (lf 104465954128038) (lf 1794139) (lf 140754602934462)) (node (lf 1318945) (lf 68723570810909) (lf 15772442787) (lf 3244331)) (node (lf 97318121824421) (lf 117111747289283) (lf 59930565189677) (lf 3195245))) (node (node (node (lf 1812111379) (lf 1736788) (lf 1812111379) (lf 1812111379)) (lf 3288703017) (lf 7583965263) (lf 811091)) (node (lf 102815008792731) (lf 16711622837) (lf 999920078253867162) (lf 3252619)) (node (lf 12013838499) (lf 8523341883) (lf 1062977070778040516) (lf 3359035)) (node (lf 1400875) (lf 5436399625) (lf 139104127639781) (lf 3252619))) (node (node (node (lf 29139004497941) (lf 136354072559706) (lf 29139004497941) (lf 29139004497941)) (lf 3959840803) (lf 14698586323) (lf 141303956054201)) (node (lf 4093878299) (lf 11584825526706189451290) (lf 1826911) (lf 3293453)) (node (lf 55528894341157) (lf 4228325409) (lf 131957033566376) (lf 3260747)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 9298226494919463764140) (lf 3539325))) (node (node (node (lf 810733705035423890) (lf 139654889193596) (lf 810733705035423890) (lf 810733705035423890)) (lf 11363464596172608782356) (lf 121510330785989) (lf 140754468831420)) (node (lf 2214846491) (lf 855786745484361882) (lf 193520355377184) (lf 3490073)) (node (lf 1026919682631049378) (lf 14161584323) (lf 131407411962059) (lf 3473761)) (node (lf 11879686309) (lf 14027432139) (lf 140203907735787) (lf 131951596797976))))) (node (node (node (node (node (lf 548883) (lf 102265856147496) (lf 548883) (lf 548883)) (lf 8707709976289488486564) (lf 14832771277) (lf 140203773485263)) (node (lf 87421443301523) (lf 99517816152213) (lf 119311307415701) (lf 210015244632158)) (node (lf 10805829787) (lf 33539064504365) (lf 7181475939) (lf 3227941)) (node (lf 1324083581899038754) (lf 15235375299) (lf 1071986469458690218) (lf 3391845))) (node (node (node (lf 1679533) (lf 136351522422836) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 14966989007) (lf 141303419363505)) (node (lf 7969822190145161576596) (lf 1515577) (lf 122610379350227) (lf 141304358969585)) (node (lf 10805821592) (lf 139100906021021) (lf 1603340847750594596) (lf 3178801)) (node (lf 128104984289447) (lf 125358017388738) (lf 62129722662957) (lf 3375473))) (node (node (node (lf 10403094675) (lf 136353669906516) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 132505178595533) (lf 1859763)) (node (lf 102815008776339) (lf 136901614280873) (lf 139103053766869) (lf 3449251)) (node (lf 12013887651) (lf 11732696719070832476190) (lf 7449665575) (lf 3350935)) (node (lf 10994736874783114616866) (lf 43435877294147) (lf 139104396091621) (lf 3473785))) (node (node (node (lf 10182981046451145187346) (lf 138553766936676) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12148170915) (lf 981901281160872082) (lf 136904768684216)) (node (lf 10537361557) (lf 103916399648939) (lf 8523603999) (lf 3260687)) (node (lf 125905424130211) (lf 1441185969645944864) (lf 59930565173323) (lf 3391829)) (node (lf 3288703013) (lf 981897982156300482) (lf 62129856929839) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 125355600674856) (lf 1597587) (lf 1597587)) (lf 4228259887) (lf 15906611405) (lf 1080995317913600174)) (node (lf 86871620378770) (lf 846777897163571364) (lf 972894631594852500) (lf 1720444884026638398)) (node (lf 10671579287) (lf 68723570860061) (lf 811043) (lf 3227943)) (node (lf 11745419427) (lf 6778560579) (lf 1941613) (lf 3408231))) (node (node (node (lf 148439304618014) (lf 1523770) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 14966972615) (lf 141303419314353)) (node (lf 1269787) (lf 31339638497305) (lf 121510733439131) (lf 141304291852528)) (node (lf 2885984291) (lf 1135011022429913260) (lf 128108474425509) (lf 3195187)) (node (lf 128104447385737) (lf 1630279) (lf 68726792429613) (lf 3482023))) (node (node (node (lf 14161207443) (lf 1867876) (lf 14161207443) (lf 14161207443)) (lf 131953275027628) (lf 1728595) (lf 3080313)) (node (lf 837756402579759250) (lf 1531963) (lf 139103053717709) (lf 3383707)) (node (lf 29139809902627) (lf 140200551866543) (lf 1612349146315407398) (lf 3522881)) (node (lf 129204227498147) (lf 12175256455500821782594) (lf 139104396091565) (lf 3219847))) (node (node (node (lf 99516339626131) (lf 138554169589866) (lf 99516339626131) (lf 99516339626131)) (lf 1466515) (lf 186922681647124) (lf 25502392380)) (node (lf 12684894365) (lf 105015911276699) (lf 139652943790286) (lf 3195157)) (node (lf 99517413531813) (lf 4765294659) (lf 13355938164705535279146) (lf 3359067)) (node (lf 7315234853) (lf 5436448843) (lf 69826572574799) (lf 98966247473176)))) (node (node (node (node (lf 145138219417609) (lf 138549740404776) (lf 145138219417609) (lf 145138219417609)) (lf 4228243495) (lf 6376005711) (lf 62129856946225)) (node (lf 10330428900450345598984) (lf 846777897163456660) (lf 16644776148) (lf 140203773386943)) (node (lf 14966579351) (lf 8389107757) (lf 15369789635) (lf 3457321)) (node (lf 10920724715757726105608) (lf 6778626117) (lf 62129722712109) (lf 3391851))) (node (node (node (lf 13825851550) (lf 136351925076026) (lf 13825851550) (lf 13825851550)) (lf 26941189365801) (lf 1712209) (lf 9445818464107209818288)) (node (lf 50031738707987) (lf 8120639513) (lf 122610245001371) (lf 3195139)) (node (lf 6644129827) (lf 1564735) (lf 130307766132901) (lf 3473717)) (node (lf 8560118005452542083208) (lf 1630402) (lf 139104396091627) (lf 3391859))) (node (node (node (lf 1220629) (lf 2064508) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 6107586627) (lf 25233924152)) (node (lf 1286173) (lf 33539064487963) (lf 1135028616763703452) (lf 3195149)) (node (lf 29140078370853) (lf 1144019321196232862) (lf 136905372803241) (lf 3162443)) (node (lf 129205167055019) (lf 129206509478091) (lf 9298240007368016167084) (lf 3441021))) (node (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834773) (lf 121510599237843) (lf 141304224522429)) (node (lf 14832607389) (lf 855787295844221082) (lf 6376005665) (lf 3227927)) (node (lf 810742502202319010) (lf 5570617411) (lf 130307900334283) (lf 3375457)) (node (lf 11611234469) (lf 7315529805) (lf 7449960495) (lf 119856968712216)))) (node (node (node (node (lf 630813) (lf 1474612) (lf 630813) (lf 630813)) (lf 11879702699) (lf 7449731147) (lf 1657386792661942320)) (node (lf 119307280490633) (lf 104465954128022) (lf 1558297154224275530) (lf 1153061708313116862)) (node (lf 270367) (lf 103916399665325) (lf 1053967672365564066) (lf 3260715)) (node (lf 101716168335525) (lf 125907840311491) (lf 68726792478797) (lf 3244397))) (node (node (node (lf 3422724115) (lf 119860995244116) (lf 3422724115) (lf 3422724115)) (lf 7583703085) (lf 663629) (lf 811059)) (node (lf 120407194837147) (lf 12416524441) (lf 999920078253801626) (lf 3260675)) (node (lf 15235063971) (lf 8523341871) (lf 1062977070778040484) (lf 3391803)) (node (lf 58827831877675) (lf 180325276237892) (lf 130307900350669) (lf 3375481))) (node (node (node (lf 46731190542357) (lf 138553095848026) (lf 46731190542357) (lf 46731190542357)) (lf 3959840787) (lf 14295916739) (lf 136904835801273)) (node (lf 2214830101) (lf 11584834533905444192282) (lf 6376087631) (lf 3326221)) (node (lf 10773132750418941878306) (lf 4228259873) (lf 136355080077480) (lf 3342667)) (node (lf 1053944579064430763) (lf 120410416439491) (lf 9298240007367613317292) (lf 3359103))) (node (node (lf 954848893111279762) (lf 11363446580124630417428) (lf 121510330785941) (lf 140754468700348)) (node (lf 4228128799) (lf 1548349) (lf 193520355377184) (lf 3195163)) (node (lf 1026919682631073957) (lf 15235326147) (lf 131407411962027) (lf 3490145)) (node (lf 12685025453) (lf 13758980293) (lf 132507192090831) (lf 136349643374616))))) (node (node (node (node (node (lf 548899) (lf 116559507521576) (lf 548899) (lf 548899)) (lf 1433647) (lf 15906513101) (lf 140203773485231)) (node (lf 10268893331) (lf 103916265447589) (lf 121510330671253) (lf 210015244632126)) (node (lf 10805829783) (lf 33539064504349) (lf 6778806307) (lf 3326245)) (node (lf 96218610196643) (lf 8338874188302428700867) (lf 1071986469458493610) (lf 3424613))) (node (node (node (lf 13691617436) (lf 138550545711156) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 16040730831) (lf 141303419347177)) (node (lf 7969822186296669536392) (lf 3825639465) (lf 122610379350219) (lf 141304224751857)) (node (lf 10805805208) (lf 139100905971885) (lf 1603336999258325028) (lf 3244337)) (node (lf 128105521160359) (lf 125358554259650) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 14027440332) (lf 1728691)) (node (lf 120407194820755) (lf 136901614280857) (lf 121510733455517) (lf 3482023)) (node (lf 15235113123) (lf 12819325103) (lf 196819964149830) (lf 3375425)) (node (lf 102816082665643) (lf 58829979623499) (lf 132507057823949) (lf 3506553))) (node (node (node (lf 10182981059645553156114) (lf 139653278580836) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 12148170899) (lf 1744981) (lf 2072701)) (node (lf 12684861595) (lf 103916399648923) (lf 69825364451359) (lf 3293455)) (node (lf 99517413499043) (lf 1441185969377509408) (lf 61030076801067) (lf 3424597)) (node (lf 4094042157) (lf 1053955576194228418) (lf 8523751535) (lf 3506559)))) (node (node (node (node (lf 1597603) (lf 128654135607336) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 8707854109071898132676) (lf 1144046262788145326)) (node (lf 1253401) (lf 846777897163571348) (lf 990909030104334484) (lf 141304358887647)) (node (lf 12819095707) (lf 4094074925) (lf 7181459523) (lf 3309863)) (node (lf 95668787273890) (lf 46734412128323) (lf 62129722712165) (lf 3424615))) (node (node (node (lf 1433759) (lf 125356808634426) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 16040714439) (lf 9445818464107210014928)) (node (lf 32437673631771) (lf 66524279119913) (lf 121510733373595) (lf 141304157634800)) (node (lf 3422855203) (lf 1135011022429913244) (lf 130307497681093) (lf 3375413)) (node (lf 128105521225897) (lf 581699) (lf 110016382146554406048989228) (lf 3506545))) (node (node (node (lf 12013756563) (lf 1917034) (lf 12013756563) (lf 12013756563)) (lf 131953275027624) (lf 6107603027) (lf 25233924152)) (node (lf 981871590655615122) (lf 34638710399027) (lf 139103053717661) (lf 3178761)) (node (lf 55528088969251) (lf 140200551866527) (lf 136905372803301) (lf 3547567)) (node (lf 129205167038635) (lf 12175328513094859710530) (lf 139104127590605) (lf 3375485))) (node (node (node (lf 117108525670547) (lf 139653681234026) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 1531270608053633044) (lf 208915598770236)) (node (lf 14832378013) (lf 105015911211163) (lf 122610177917086) (lf 3227925)) (node (lf 125905692598437) (lf 5033730115) (lf 13355938164155175485482) (lf 3391835)) (node (lf 7315365933) (lf 5167996997) (lf 69826572574767) (lf 102264782405656)))) (node (node (node (node (lf 1245321) (lf 139649252048936) (lf 1245321) (lf 1245321)) (lf 7449468967) (lf 7449747535) (lf 1657386792662171728)) (node (lf 10330428900450345582600) (lf 12819308711) (lf 14564360344) (lf 140754603065566)) (node (lf 14966841503) (lf 8389107741) (lf 15369789603) (lf 3162411)) (node (lf 10920724719606218145800) (lf 6778691653) (lf 68726792478821) (lf 3457387))) (node (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 3288719401) (lf 663631) (lf 9445818464106941382832)) (node (lf 10404224882845128286226) (lf 12416622761) (lf 120410684874907) (lf 3219847)) (node (lf 11208532131) (lf 4228341807) (lf 128108474179749) (lf 3506485)) (node (lf 8560118009301034123400) (lf 1687751) (lf 132507057873101) (lf 3424627))) (node (node (node (lf 29138736029715) (lf 2080894) (lf 29138736029715) (lf 29138736029715)) (lf 3557187619) (lf 6107586579) (lf 141303956185305)) (node (lf 2214830107) (lf 11584834534455804051498) (lf 1135028616763637916) (lf 3244301)) (node (lf 55528357437477) (lf 4228358193) (lf 136355549880548) (lf 3195211)) (node (lf 129205167022243) (lf 120410282221763) (lf 8855504637150434525356) (lf 3473789))) (node (node (node (lf 117110136316053) (lf 138555109113976) (lf 117110136316053) (lf 117110136316053)) (lf 29140480991253) (lf 119311307530437) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 23623090256) (lf 3408153)) (node (lf 1026915284316102818) (lf 6644392003) (lf 130307900334251) (lf 3408225)) (node (lf 12684992683) (lf 7315497029) (lf 8523735119) (lf 125354526933016)))) (node (node (node (node (lf 147339658756124) (lf 125356405981236) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 6375989319) (lf 1657386792527724592)) (node (lf 119309428007061) (lf 101167016493206) (lf 1558297154224275482) (lf 140203706269886)) (node (lf 270365) (lf 103916399665309) (lf 1876069) (lf 3309867)) (node (lf 92919941079177) (lf 125908377182403) (lf 68726792478765) (lf 3309933))) (node (node (node (lf 5570207763) (lf 125358553464916) (lf 5570207763) (lf 5570207763)) (lf 7583703081) (lf 7583965261) (lf 679987)) (node (lf 102814874558611) (lf 16711622825) (lf 990912328639266970) (lf 3326211)) (node (lf 11476983971) (lf 8523341855) (lf 1044961022799544484) (lf 3440955)) (node (lf 58827831894059) (lf 180325276237832) (lf 130307900350637) (lf 3408249))) (node (node (node (lf 46732801155093) (lf 128658162139236) (lf 46732801155093) (lf 46732801155093)) (lf 11289668610479358230546) (lf 14295916691) (lf 140754200363224)) (node (lf 4093911069) (lf 105016045559987) (lf 8523604059) (lf 3162383)) (node (lf 10773348923201055662114) (lf 3825606689) (lf 136355549880488) (lf 3391821)) (node (lf 1053944579064422562) (lf 129206509461699) (lf 1957999) (lf 3383707))) (node (node (lf 954862087519248530) (lf 11363464594523139899412) (lf 117112149942421) (lf 139104060407996)) (node (lf 6375612447) (lf 4094124085) (lf 23622975520) (lf 3244315)) (node (lf 1368103) (lf 14161600707) (lf 131407411765419) (lf 3514795)) (node (lf 12684992677) (lf 14832738507) (lf 132507192090799) (lf 138548666662936))))) (node (node (node (node (node (lf 141841429446674) (lf 1376296) (lf 141841429446674) (lf 141841429446674)) (lf 3288719403) (lf 14832738501) (lf 1144046262788374734)) (node (lf 10671562903) (lf 103916265447573) (lf 990910679573217476) (lf 210015244501054)) (node (lf 12819112095) (lf 68723570860085) (lf 876643) (lf 3162407)) (node (lf 11342766243) (lf 1613893) (lf 1062978719843958954) (lf 3457381))) (node (node (node (lf 647199) (lf 139650057355316) (lf 647199) (lf 647199)) (lf 16040452267) (lf 14966972619) (lf 141303419347153)) (node (lf 7969822190145161576584) (lf 3825639449) (lf 122610379350171) (lf 141304291885304)) (node (lf 1335331) (lf 139100905971869) (lf 130307766132963) (lf 3260721)) (node (lf 101716705222821) (lf 1026937276964839618) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 16107839694) (lf 15168323762)) (node (lf 120409073901723) (lf 136901614182553) (lf 139103053766861) (lf 3514795)) (node (lf 8338730055520019054755) (lf 12819325087) (lf 196819964149798) (lf 3408193)) (node (lf 129204361732267) (lf 58829979639883) (lf 132507057823917) (lf 3539321))) (node (node (node (lf 99516071190675) (lf 131957099724906) (lf 99516071190675) (lf 99516071190675)) (lf 1532083) (lf 46734814781461) (lf 25502392428)) (node (lf 14832345243) (lf 103916399583387) (lf 140202699612367) (lf 3326223)) (node (lf 125905692565667) (lf 1441184869865881632) (lf 13355938164705535475786) (lf 3473749)) (node (lf 7315267629) (lf 1053962173263995074) (lf 7584211023) (lf 3539327)))) (node (node (node (node (lf 13020446866) (lf 131952670539816) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 1695823) (lf 1974385)) (node (lf 18143619751945) (lf 828761849185206420) (lf 990910679573102740) (lf 141304358887615)) (node (lf 14966579355) (lf 4094074909) (lf 7181459491) (lf 3326247)) (node (lf 1384489) (lf 55531042021443) (lf 68727060930667) (lf 3457383))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 16040845519) (lf 9445818464107210014896)) (node (lf 50031738724379) (lf 3825541145) (lf 122610245066955) (lf 3162371)) (node (lf 2886000675) (lf 1135011022429847708) (lf 125909316706469) (lf 3391797)) (node (lf 6789194545579406164104) (lf 647239) (lf 110016824881924623630434348) (lf 3539313))) (node (node (node (lf 14161240211) (lf 1966192) (lf 14161240211) (lf 14161240211)) (lf 131953275011240) (lf 5704933443) (lf 25233924152)) (node (lf 981886983952629915) (lf 34638710399019) (lf 1135028616763703500) (lf 3227913)) (node (lf 29140078338083) (lf 17114325167) (lf 132506789388457) (lf 3424585)) (node (lf 102816082649251) (lf 113813212455107) (lf 139104127590573) (lf 3391869))) (node (node (node (lf 117110136283283) (lf 136355548954736) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 1531270608053633044) (lf 141304224653533)) (node (lf 12684861589) (lf 102816351084699) (lf 139652943790238) (lf 3277077)) (node (lf 125906229469349) (lf 6644342851) (lf 131407546245323) (lf 3440987)) (node (lf 90673421238059478307651620) (lf 7315497035) (lf 8523735147) (lf 116558433779736)))) (node (node (node (node (lf 1376393) (lf 102266661453876) (lf 1376393) (lf 1376393)) (lf 7449600047) (lf 5302214727) (lf 1657386792662171696)) (node (lf 119307280507029) (lf 12819161239) (lf 16644776088) (lf 140754603065534)) (node (lf 8191210140627843104918) (lf 68723570810925) (lf 15772442819) (lf 3195179)) (node (lf 10920724719606218129416) (lf 55531042086981) (lf 59930565189709) (lf 3178861))) (node (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 7583703087) (lf 7583965263) (lf 9445818463007429755056)) (node (lf 10404368998033204142098) (lf 12416622745) (lf 999920078253867210) (lf 3227907)) (node (lf 11476967587) (lf 4228341791) (lf 130307497435301) (lf 3522869)) (node (lf 8560118009301034107016) (lf 5436399685) (lf 132507057873069) (lf 3539315))) (node (node (node (lf 46732801122323) (lf 131956025983066) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 12470404363979179180050) (lf 141303956185273)) (node (lf 1946378261) (lf 11584834534455804051482) (lf 1135028616360984732) (lf 3260685)) (node (lf 55528894308389) (lf 4228358177) (lf 1117024664621449384) (lf 3244363)) (node (lf 837765199746654370) (lf 129206375243971) (lf 9298240007368015970476) (lf 3506557))) (node (node (node (lf 117110136348821) (lf 139654620758136) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608782372) (lf 119311307530389) (lf 140754468831452)) (node (lf 1302559) (lf 846779546229620890) (lf 23623090208) (lf 3424537)) (node (lf 1026919682362613922) (lf 13624713411) (lf 130307900137643) (lf 3440993)) (node (lf 15906218155) (lf 12249124497688531386436) (lf 8523735087) (lf 128653061865496)))) (node (node (node (node (lf 1417373) (lf 128654940913716) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 7449862223) (lf 141303419363561)) (node (lf 6789122479188201341064) (lf 104465954029718) (lf 1558295504352788506) (lf 141304359002361)) (node (lf 270361) (lf 139100906021045) (lf 59930162274341) (lf 3522861)) (node (lf 128104447402149) (lf 125908377247941) (lf 68727060930661) (lf 3342701))) (node (node (node (lf 5570256915) (lf 128657088397396) (lf 5570256915) (lf 5570256915)) (lf 11216124826914795126824) (lf 7583965261) (lf 203416228479026)) (node (lf 120407060603027) (lf 16711622809) (lf 999919527894007962) (lf 3350935)) (node (lf 12013854883) (lf 69823216705583) (lf 1062975421309026468) (lf 3522875)) (node (lf 58827831861283) (lf 180325276221448) (lf 139104127639757) (lf 3424633))) (node (node (node (lf 46732801187861) (lf 131956697071716) (lf 46732801187861) (lf 46732801187861)) (lf 1482931) (lf 14698569923) (lf 140754200363192)) (node (lf 4093878293) (lf 105016045559979) (lf 6376087583) (lf 3211535)) (node (lf 95119098552483) (lf 1441185969646010416) (lf 1925227) (lf 3277139)) (node (lf 1417261) (lf 129207314800843) (lf 7584211051) (lf 3408255))) (node (node (lf 1237015) (lf 11363464596172608667668) (lf 121510599237829) (lf 2089087)) (node (lf 6375596059) (lf 4094124061) (lf 1859683) (lf 3277083)) (node (lf 2751782947) (lf 15235342531) (lf 129207851638955) (lf 3539297)) (node (lf 15906218149) (lf 15906480331) (lf 140203907735759) (lf 139648178307096))))))
set_option maxRecDepth 524288 in
private def p2441057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240e481864a8f1f1eac3c7854494db170c4ff4a6b888229a608f84fc94cf0d643294a6584be191a531c95b09ed1df627e877b8efa1dea530c58f0ccd297e2fc869c91ab23542b4491f923e19b252ec9c713050bbe32283e1113e0bbc25f4a5b854a09e23e7c3070cd51b0636087cf130529662c5888694af1b043e7866694ab0c4452948e791ce1f323edc7db0fba1e8a529c9850cd529464c28682949f1a9c3194887910e1932526c4f7149719ac524c91d0ee91e0e3c188e0948f177c28385448f7f1efc51948d98a322362522c0ab0939290e13382f094830ccc34b4a1b8756286a51fc06f052128f64ce86469477055c4704a3992ba1a0a361c78d0d861f843414a37946624f649e8772946b162c29047bf8f7e192a519c44109e928c62a38a2f8fc228b63e0878c9457055c13b890b11c51b1e36386508f630bf416b46cb8d961ec431f499d8012002c28d4763933a1d8a4abc2b3023e193c27b87bf92ae1efa514c2fb0cd5289e0ab827e91fb055c47e4195847a0652512c11f09ed288e02780cc944308f430b4a1f872a11a250ec13b0c8d286e2ee8544943317843414a178bba1a5250ac2bd0539284e4d088e294230b0c32f4a0f8882177c30a4a0d9342148a505c653117e148a504c11f12f9281e2f78682940b140c2914a0387ca12fa500c339123127fe350867893fb047c1b049fb8d4219da4fcc8ef04fd27de159865093eb146c323474b8fce0d84364c6c90e9527ce2f7854493e32784442c8850f09278e15c89e293df110430a49ed888218724f5c5ef0a8d27a61c9852093cf047c04849e584be0a424f1c25f051527862ca866893bf1a9433b49dd8a06276e2c685208d671f2c35948a3823a1c2e451802a8d7300ac37086b90e16060a4ecc56d0ad20fbc1e549d780b209e24eac547112b22543c449d38552274612982fd04ed273e2c588e08da31b4400e49cd86220aa449049cb85f627264cb866a938f247c3274887910e1efa4e2c05d08d51ac61ca85208d5f1ac435749c38b2a199a4e0c64b00ba1b1e3e286c708d526fe02e8278937b140c2ca89bb872a26e629088870f0926de2c789b58cce265e4cb87ce936706ec0df849d093602bc05983c9078a226a4d8c90b0a451d4e3e48752865b0ddc1fd83a686570cb400f832a935f116425c49ad8cf619e4266894c9357232c1f149a9880e0e824d3c407074d22b626488ac934b1ef44d1c2a90c9d268645f864a933f0ccc14d499d8d821dd427b499b88da26663b189978d821ef432549959296192a3a8c7ab0ea1264e0b5899184be0a3a4c7c58b0a71263648787bc931707f40124989858a197a4c3c667130b24143e649178bca245a469c5f911a5260e188866a8e831b8c3d087409303144432346e782de153c28885b10a75105620984148d7f00ac35f86e692ff0c1c16b497d888213ea4bdc6430b0525e63b187d10ee925de15c866292eb1364343497381920be24b8c5c500491c463e0871092df24143c0496d8bea1a0a4b5c9690cd525362e4894c92d32214398496784ce0bca4b2c8850ec9258e280854492c3099c1a482f292bf1a144aec8950fb5256e482877292b308a401949578d861dda4aac2b90cc1254e3978746882b1054341472f8fa21cba4a8c7690d05253e3e88782929b172c01246f98efa1be24a5c6c30f7d25262f28684928f1b0c3df864c928b09841794943805602dc36f86fb8f961bea4a0c59f11c124fe49a872c927b1b2c3ed893b8bca1a0a49cc64f126f241c34349358d961f6c3434933863e0bca498c267053524be144853e925b1f0c45d854692570e7c012492984be0ae414d4713860219aa362c6c50e25249e1ef84be924b0e6424349238b9e0092490c6510cd6247e3de891d8fa21f3a48dc6c10f9e19aa48cc4dd0d0d245e36587db0d0924561f084be8e6f1b2439b49138f7a193a3b4c9070c9d1b1e36387688f0f11b43c387ab0ecd24463b4877d0e69243e3e88762921b0b0c331490b91621cca484c5f50d09241e3dd89058fba1f6a481c54511ce1eea480c7bf0f821e9a47fc3af0a8923f6280852491f71ee438547398d961ce247cc6cb11ef1eec32848f58b7219e2479c7c10fc123c6283863e91df194445ec8bd0e5d23b612f82b9053923ae37f871b8f421c6a474c253060e09da473c7dd0f112396203802491c70e5429248e18a02148a46fc0f309aa0ff4205858691970ff446548dd8a7a14ec20485c70049236e29e853b08120e8246cc1d50b11235e281858d0ad123563e687918fba1e42469c6a30d292346281856c919f0ffc0fb8024919b073c17c48cb87fe19da464c64505ca12e2463c1c505e9231628a8646918717fc460c6a10d2922fe3c188bd8fa21ef245dc7ab0f1d22e6029846a916f09dc0a4853e916b03cc17948b3819212e2458c6c50f0d22be29f85390aa205ca44cc00702b22262456c4c7004922ae19188929153160c2c48201114f0ffc01248a58d3e1a62451c6df0d6b007435a86d29143177c2a346af8d5e001a44fc51707c2161a44ec05f1137001c44cc01d0d5e1f2436848978d3e1a5a44ac6cb0f76192a449c5c10b7e0092448c3df09ce12da447c59f111b0c44334488b800e00ac35987cb0dbd222636f802a910f199c442c6c30fa5220e1bd83770b012206037848a90ff0584147487d80ea122a43dc0e30049) (ReplayFast.packedGroup 6 0x19dc33c8539080e2e3607984d0970f1ed45c38855171a206a5c8c54d0a752e3e11e82a506bd2e365ab880716721f9c3648339054a0bf458c835f0fe208f4248884f0a9a197207cc27905ae2c641b080d5007203e45c5c0b700c61bb437e48f38a0e17bc4794b87970e206a5c4c5ef14e12e1e42a8b5710a22d6c4034b818bde21325bcc95d16712dc622d839d07091ed65ab82cb16e22de440e88651702218459c87e70d920ce417e8b190fea12443da8660970b141c42e4b838bde21725c0c80b16b72d6c5be4b7f86820cfc3854b7d855a19325bdc76b117a268a5bccb5710aa201c49f881a96ef12445b64b758166226a5b8cb7110552dce36587bb13452dc642588391092206c2268253143f287c3b08b6f8a021b2a5b6c2bf0cc118fe12985010c7d2dae129872a96d30afc32f41558b3205525b3c269031918fe31f87370ed52d961cb846896c3094c5b047578d6e1d5a5b0c64f16c21ef25b1cb5d0c992d86280872a927f0ce449f876a96bf1bec4444b5d85620aa44004b5b8f762d664828b388ed70bf43b54b5790aa2d5626e884896a7071c2c24b5183aa2b5a5a7c43f08721c2a5a6c10f01992d2e2e9802516930e7c29f4b47844e08ac0a34b4583aa2c242c14b43961216025a0c031084e2cfe2c4875d03ad10ae215842707092cf656087f89677108c22349eb8a0e27aa59cc3390d0d2cc65988b3790da16544324b358bbe159a599c10f01952cc64368b2d10c92cbe28085950a412cb62818520956f2adc433859510bd1f7628887a10fb92cae016860c965310bc306802d09e12c9e28c84ef84c6191a275c4ef005e13aa592c61f0c4a1602591c45b1643145c3234b1f8226022a58dc28d0526098c0ba4ab78b1e167c42e47dd88b214441ce83e1091a16043ae84bd0b7621ea3e8c7cb09aa121a3e5c48b01e2121a3e4c26508ba191a3d0c4c10f411ede1bb83990f6d1e6600482650f311f064b486688f73008406547b78b021d742ed4755826e1d523dac2bf0fe91e8625284c50eba00923ccc06f0ee30a3c14681fd02e91db622c83e107b212941d184868ed7094c152815704ed1d7e1f083848ebb16040fb85888eb3047c15783668eab07cc0b9415582aa23823a1c21b163500763a1801c800f1d0c00347058e861c12387c7430e1d1bc63a186f080571dc401546d78f421b5a35ec7a10d791aee3d086ba8e9b1e843ac47278f421c9a35bc7b90d6d1c0e3dc87028de71ee437946ed8f721bb2367c7b90d9d09763e5825c8e7f1f2c3cc473b8f961d5238bc7cb0e2d1bae3e586ea8e2b1f2438a47078f921c1a36dc7c10db51cae3e88ab687ef1f441fb47218fa21db238fc7d10e751b963ee876a84331d3410c41ef8e9a07ba371c74d0e7d18fe3db863e8db71ed431f44578ebe115a1fbc75d07ed0976395825c84331c8410c41ef8e3e07ba015c6e500551b5e371802a803b1b6c00e46d58daa007235ec6d70039001e35e80068d771aec00346b78d6e001a51ec04d1479280e2308a02961b1444586493384c224ca54ec3fb15392c762a88662963707c41254b19823e0a9c1b04b1781e6135c58ac02306612c4e1ef84b692bf0ccc4af48f18fb61a123d9c7d10f6623c2588c3df0b01109631784250c6d1eae1ef84308f2b1eac3ca491f923e193a587c57709791cc63e087308f271f443c94b0d8b7616041fd85389617043c1794b098b6a16dc0124b07912619e2582c1cd05e11b7636e802a960707dc0ec4319863219aa580c4e30d0d1b6600e87710db12bfe31c852095fb163c33447a98f521eac3bc4adb95b6185257dca1915f326145304af78bca210257ac50110791d063a0802a8d671acc003497b92f60bc2579c2fb05e104fe09f813d05e12bc60f982f095df177434e4aed84460be2575c4dd140d2ba60ea82f095cf09841784ae5870e1492571c58f107d2b862a8865e95bf167c56ec61715b719a456cc91d0f492b5e17c82f101ca22a24b8c5b90b05174e2e389708ba3174401185d2947b013c51e48e791ce151a3c6c7c10f1a151a56ac021003e1752569c459098619ec4d78ad1896e0804567c0e5159b232c0124a858fa61ddc542866a959708f419c835e9447099c32382f105ee0d1c5114ac9844e0762563c4cd09960092562c02100460ca2561c11506a52b0622085df0b1e185255fc28f05162af6077807a95770c044174405880a111255cc55314212ade3d9863e956b058c29d4ab38c020d2c34b4ab18aa62abe15e865e955b1804555c34f0d2d2aa62268a1e954f15342a04aa583f60ca2551c3490d2d242e0ab890b14752a8625c84bb07020f9254fc0e509791b763e486dc9217242c13b4a9d86ee0f9254dc0ef12992a6635686948f071f443c14a9784a609da54ac14911c12a4e34f869495231a8c32e4a8f8b16199a546c23d0c392a2e3338a8992ca11a23b2c7c10ec91e163e087848def1f0437b478f8f1e1f8a543c57f097d1d3e3e0874e950b037427b4a03801601245014a838afe0be2540c26b019523e613386468f1323e43c44a7f920e1a0a53ec7a9023e1eac3bc84fc91e718fc34188f30f69271e4e3871294f714ac3234a79827214fa53bc23d0c3529d630d8a738f561ea24c6c64b131a11a2538c4dd14711b7e19c86848da700ac36f87cb04761b4c00e4a6f8b1a2812231c009001a118a370c6e10055)) (q (ReplayFast.packedGroup 6 0x138445e8843055a2f1245ec339117a0a945ed48bd982e22f44284c178e921cf427084e30932094c17e82a506be0b5c11a88890df602dc5fc891117ed22f6156864f117a2f4a60ac341067e2222609c339182104ce099881a96b32d643ef43f987f21112608c30113f9303e3de8b59923a1c4a099c13310a9081e5ac87cc826704cc10383391092303626e8c0c8e6f1cdc3ec87ce826704cc42a494391de09e2099c133040e0ce44a18806981b302c3434943854a250c5e8c253060e2f424a1c49904a60c1c3e787d30f9a1cc439c890504f20b5c343803909c602dc37e86ed1286018a5e8c3190fa61f34398873917a1250e27084e304a60c1c3e787d30f9a1cc439c890504f20b5c16a868500aa250a605cc050fbd30263268c078f7a301648e87ce98071f5c3bd84f69803144429f4bff886a13ea5fec4910fe1159637f80b682672154103833917f9006612987d30f9a1cc436d873905ae0b540998565038600640a980b700ae09f25fec7cf0f9a241434384e109c61a1418382530e720b5410882d70fa61cc43b2849917ee1b5c44486ff016e017c13e846b02562fba5fdc05f04f92fe61298bd304f2015c05b4bf788a2015c235441589c21052103c20710352fd62f2882097e719ec33c85cf11592fc608f87ea840f081c4294bef889e11443594bed870e14f2569c5110a750e3636e86e10d6e0e3436847b5827a075a1b7c36f13a5081e56987b5040e21525f5c2fd12a52f96134830384d6003a103c20706062f945ae881097d325743434be5854a0c0a5f1c0ab09712f7e1ca84690c72238a4e8c64f0f7a243c4e8436f8c9e1eec482868709c2138c34287bd0e5e2f4c38f890f0296094c3968bdf089e11a41b7872a97bf1aec35b86ff0dc202dc10882da97b31b74368839708e1274636e86e10da20e3435b872d88a2015c363438d889e0e34234471b92961cf2181c2fd040e0c0c5ec8a9686071264103830313a2138c19c872d0d0a054c38d8bd98e6e1f1c5ec471b82960bf419c825309322f4c13c805717b61cf416b82d5016e084437f871b0bde070a5edc94b17b3193c42849d189321cb459c4415882a13d2396c7e10e62119c5e982530fce1b243ef871f06720bf41fb835f05ae0b5454b8279046a04ac5ec430384a61264408833905fa0c0c32786850d0e1ef427184e10e5e1c7c5e9827905ae0b5402b8942840f201c1528807040e2f7c4e884d90d021cb45f1858b1217094c17e890a8e5b0b2c2ee82530cf219dc17d8ac509922a5c194872d0e5e07ec39c874705ae02ac5f38bdb17ca212a5f3c35f047a213a5f2c633088a108425f844b16dd27464038bdf13a21f8459c4bdf8e4e055c59c84e317be2f8e42585b90b862f8642785e110992f7e16586790cee1324194867903f60bec34081570bba2f7c397874706be212c11e8bdb109d2f7e33c81fb05f6054c0a581570bba094c24c8bd304f2015c4258bdb109e08f42f085ed06be1d1c38f82d705aa23ae05b88eb03852f6e2a6862e8e4f2f6c1a0872697b712645ed49d18e622742103c2070dbd2f760be89ea840f2f7427084e30fc21cc45e98499040d2f7634187e70d922f741a083f697bb1264403868317b71f843ef871f0fce1b243988bd304a60ce417e835f152e09e416b82d5046a08e40a58bd980ae02dc286c6fd0dfe1c6c0e1850d0d6d2f5e2a6865e8a1b113c28686da92a7017458c895304f12f5644983c38a32072c2c143038fce1b243ef871f0fc21cc417e833909322a5c1fb830307851c9e3f386c907ef0bf408d836086070c0c12981e106720b521e1c7e10e622f4c3f386c90fbe1c7c129833905fa081c1af82d705aa2a5c13c8029007204ac05b86fd0dfe1c0c35b87270d7a05741c7823f0786168421f83f697a7094c1828b5f80be09e2103c7e70d921f7c38f87e10e62094c19c82fd05ae0b5413c835f007202dc1038b5e97a309e406b82d6979f15a41f7856c979b1bec38b81c305b200e405b4bcb8a2216f429f4bc980220efa5e3c5a1087e18525e2c64d17871ef43e3872f0e3e1b2406ac25306720bf406a4bc182ae23bc54b4ad38f6a2b4c42940f98fce1b243ef871f0fc21cc4129833905fa03e2569cad31071250e108894281ab09e416b835f16320d8401c80d5046a018c5dfc6ed0dc12b4633d867715a212e25c5c03917152b4e1658a9f898619ec33b820108b22b4c54f85b90b9a009407280ef097a12345dec42715392a7e261867b0cee080422c8ad3153e03bc01288cb097a010c5994a9f84021164261848d08120e8c0128377153d2e7637187e688cf094c5ce437584f618e423385248467179436f41ef86ea1f7c39087e71366143c1e283c70ac61acc35786d111120c0c0a9823303dd2eee2208a769773113c22886ae976f28cc3fc4bb58bde1a125d9c4550d6d24e619c82b112712ec62d7801d0f3d2ebe0e1871b0ddd2eb62ef8a20975714345d4c4530e552e9e08e84f6974b05244e94ba3887613d25d0c53d0a7207fc0b94b9f847a0d7a5cec3031737054c13b4b99847a1d62479c5b911e62e1e563867696b7110443348f38b9e144433c81fd03ea14fc2c18587073a10a44d547b58f6a2e1c429885511e62d5c428880716b6206a5cbc77b09e923ce42a8b571072212440d844d04a62e5c5c988f310992e5e2a68b95946e213a5c9c5110b72) (ReplayFast.packedGroup 6 0xc3413b4c7f83a6160a505c157141531f608a810f05e927de08f83610e92252c4fb4c7b97721c040ad4c2b82ae0e54471827b0c7230aa534c2c70cc11f063e08278820b02a40528105024129263eb877b14d119b608f831109fa29243364c7997f228ca63bc427097931d62d583130cd928160ac8a0498e716f42dd802498e301d414645d98042007c2ec4c6f864a0c9c01248e58cf219dc192832711c9262e33c86770a7603cc4c54c6d86420c8c5638025081219da635ca9f098619ec33b8321064610240124c69889a2712630c2f905e207f46304c67818212f2632c7d30cd1318e11f836698c303941984c5f85e607d417c4c5d8c2a24043264c5b841a04bc0e04c59928a0bdc1128b0298af05bc29d4c5586220a940ab8c4e98a72884628c94f0f49313e3c28731189b148c31d827698970ae4476829900820d1c0454c4986920bc2623c16f188b16f42dd828b051e310e07780249133054444c4c4186a2022a18bc317187b16ac33443b78a0a095439543558b3e14042f28c3d0d0a0edc2a2878b145a24743d3866906aa185a61fc2b9053130f62cf8986876f0edc2cf8a570f4930ee35a8c38876f1794280859f0c2a0edc4dc491184f224442354c39883a0404444405580aa095c13c4c3786220a9c398878504fe09dc02c80550c76095429185250b5216ac1c5889a9257122424580f31255228628388a0967f190c59f4bc1855a2f02489c7b3122530d6226849c9867010403c4c3180a6250a0f0c2d5038704ac0f081c2985f309c3ea46e38dc61f624dfc23706bd245e15389be8e8b0a9419c8c0d122e1d12616c201065129be0ab8a6e985724442364c2993ba25bc50c4c2794e61852491c5cd124530961ca89dc984717843424c218c9a1eec4828232981b0bf45cf4c0386722d643434bfb861619aa5edc26917b52fe6524866697d70abc08f836497ab142c0bf854697a30ddc5e6c3fb074502de05b881a975f12e45d5cbc309192e2e2a686a896fb047c4d9cc030f9d24fe36786d491d70cd419b888a90b3047c031485786ce1b243bf471d89ea03f427e4211887e0fd430a40f991060e8205bc01910a900a622c84c3091100664038029060e094c07c8339181a20e43e787cd0e72241416b868712121a1407f82530f9a1ce416a821105ae1f4c398802b0dae222438e86ff003211445f780b702962fea396c3a10a7d03e6014830704a6119407c84dd09c60ce439682a517a21f3c3e987cd0e621ce413c8b8b05ad1cb639687ce8f1f11645ab472d85561f643648c1088cf17d41d7878f12d903e62328339181a03e434343058f9e292427a4133854e1cb2014c807005204cc182846710a51436044829a88cf094c352850d10ae0ce417e82a5047a0d7c3a487470e8a1cc438f890504f22a5c23382d70d0e1a1448480d7029603fc26e85ed0bc22f34444485784a6210442b885909ba113419c82fd0fbe24fc395871f0e42217c27f82d51366126c0dc8867078216e42c3450d893223ac3f087df0fce1c7c3648bd50e62094c420833905fa0a941fb835f04f22a5c16b82d508ce08d401c814b0a1a2fe2475c49904a6213c49d84e306720bf4152823d0d0a0d7c2f685e10e921d1c398871f08ce09e454b82d705aa00e406b814b11d5216e220861a8e4f19bc25b430584a61194393830510b6137419c82fd054a1a1c3f087df0fce1cc438f86c9152e09e423382d505ae30941af814b015e02cc11a8baa860b119401481330d4a0c145be87e10fbe1f9c39886c9175e2f5619c8b8f85fa2e3a5d7c71f04a6215c19c82fd054a0d841af8279152e0b5c16a8467023a08d401c814b1757018c37487150d5e2eac0e14b7d86722d5c34348599402215a182c1330052309c15586a50672094c343868512121374271885705fa30945be85ed0e921b5c39886ff060a09e402a80b68e4f214c19c849908ca1c9c07c86848e4f00a424c84650596177439380f908b2130c34384d917fa12dc4d78489090e0fec1bb8bc300e601a443d80cb005e003c5ea8a9c8e4f130c24c846501f22df434380ab09b226ba1c6cbeb096d00a609980290cca1a9a1b7c5b10a7100a61c6895d10220a9401441ef8a7e06463aa8586805300a4099838d12ba210c43a88110fbe1c843f0873104a62f4c0c8836f10b21134395849b093a13fc1e080b3016207bc49f886910c216e42c385810eaa14ec30f86aa83230e34014895d10221c9c42140d588c209ac3234029871a3084611881110b2309c15284650fce1b243ef871f0fc228b4398825308ce0ce417e83f701aa0b5c16a835f152e09e401480af0166052c0c8806313d62eba613c7e70d92309619c8b1985fa2c62611c95d071930861c6895d08ca126440880f9854a03e221ec43d0b22185260fc269183b14643234c1b84d2231260cc0af09390e361c68b38982f17bc4354beb821e12f25edc18b05312f0e071804300f10e361c6885096fb094c17e8b1905ae1c7c3a3483b912619f21c6c38d100e0ab45be84e109c611945e1438d871a2ce41b7c4dd101220ec42c833906dd275e2dc867c86df0ab45be87bd0e5e0dba45ec5b90a7d0c16129830513ad1cb61298bea871b22f440888051672094c27184e106721a145ae82fd0e5a193c3de890f0e5e1c7c4e98bd305aa04ac0f08211071922f645e8b38978b06e42c148bd89c6))) (q (q (ReplayFast.packedGroup 6 0x14042ef858d1ae2334c30b85690a0a083411d8a7311762884669815b03061c1c3804ddb86a237661a780329baf141c2b34c9b84760d7a07fc49f093603fc64d4dd580da01426e9c5ff0d29374612186329b9f05f46694bf982220142219c6350c5e10cc2c58bf909e90fe621083f88107020c0074dcd82362d3a6e5c6df130a32126e4ca511385371e0fe82f09b8b209c6e1c5ef103d081e1038c849b830ff41f24dbf905a055c4014dbd897e12dc07380ca9b77007c26b4db99062167c4164db78092032a67accf5104127162808d72913b113c0a8889c8ec7047c3b189c49b6b062414c49e780ba0a9c4f34db381de0cc26d8c2bd05f204f40c64daf869e181434b4dad845a182a6d5c1330ff9346e11580329a2f328c3f84a058b2a167c42685f9109d18260c78d16803309c400c43cf8a2e0f3a303c5991409134e30380310c11133e267802109a5345e33f80b6803319fc00c43cf879e346a625c2671895282e1568a0a8f6f0dec3db490b854a242a651c2a719452e6e1528b9a968310bc5a049f38a0e27ca677c5191a2d31261338c4896e3144c5b847b584461ed2296c52d19dd339609b8ce4986f012461b4da98ca60bec3de872f152d369e12f828d05320bec199835e9b4b00240b48abe9b471cfc4444da184da191a451c11b1145367e07d80dc9b3b137427a419780220abc0cb4d9b87020f8a6ccc26706920a626cbc00900f134de12f8abf1a6e002447447c1860e1f026cac5511b19364e03a82c1051d364615a828a9b1f01d424b4d8d89220b1c3314d8b84ce26023bec441023e2a343be87ac9b13247444649bb8a0226ea6c3c13702e9361618f867c939f273c33e43b1876215126c1c075091936060ea858298cb0c4462a8c6495ff243c4a78afe9aff061c14c4d7d8572197a6bdc59f0ccd082e1b08367041608fa6bcc91d138535de0048135157d2bfe57f84689aeb1c8424d4d73872a26e2282c5050252148a6b8c5030b1a28326b7c4e112d935b62fb86850426334a61ec30918791e0e32587830f7935ae247848908b60e8a6b4c00b00f12f2600882af023e08f422084fb0eee1de4388874f14e6065c5e4851f13d9359e1cb898c9acb1eec4828d5e9ac7079c0f683669ac30fcc27e41e583ca08fa5ffc4e117fd357e2718d5d867a1a1a6adc4dd0d05356612f8c3e9aaf0bec0a4828a9aab168c3684d538fc61a12478c5e111e228820bcc1b7036a04d40bc4d518b6619da3dbc39d0f6d0e461c8846888df0e1c23746d3846e1b4a6a7c5a70476185a5b3c29b16ce0a7a498c349126135361e0858b0b01194615886509a9704f417c4d4988be191a459c4611165351e19d85f70d09263e3f087df0eca24742348667070e263a4b2c98312ca32da209c413083e18526a2c5e10dbd350e1f084b69a8314043584d3f847a0d9a69ec3790c8d34ee30685829a73141c2b44d37851e010455f4d3583ce0d7a699c2b5035d069615081a5053534c632588bf0a49303e607864a9a5f032417b4999933232da696c5950a4534ae129830704f134a603484969373167c4dc4a8b8b1e2a2a5cbcb970fc93306660836094c7047c5314d2786f60e9a692c0c90979348e56087a5123a2982690c441072a185462885209a3f0dec1d14cef86f633ba68ec0750911346e2dd839b0b0210b41c24ae7863e2b9a5e6c883179923a6474829c9a33002c03d4d1783aa161a687c28f051603bc6874d1584c20a2c689c31b063a0092688c2630a2a0a3c145853b0a7a03bc2048d0f84020092686c5150a7d342e20580f300492ece2298bb29a1309846384d07864219e2682c67b0cee0c8c4a64d0391260c9c33d44358b5227a206ecba309ea13dc21a80dd0e15340600e879f0b5933fe0378077019931de22c8c77135d1d361e6874d0dfd33f60258b1e99f7191414c829d19f304440454cf781de01e267ac5df103d33ce34c8b1f054133c607980e705e933be20483a299db192c3d987bc99d70fec1f14ce983f6092a673c0e5019533960f981d692930ccc4a44ce3872a2632670c5cb0cf1337e07380cc99bb0a3414882c302e922661cb838f113123a6663829a8f0f01743c347378e6e23a266dc6a10d2d30de085808a9857042c0664787872a1e1c6154741986e327a1a1c7410685336618a866a95db2bb40c64ca9831a08ac6544c2b82ae30ac31d88e299af18041a2869c99ab1254330499f80fe267a669c5010a8d334619e870a999f1a8434c4ccd896e332e217858081fb180c273869c81f703ec07e868699931a7430f8698998f08a40c64cc58bbe330e11e831115b9330648e8746997b084c65e4cbf826204a413b4cbd84120d7a45ec511117932ee280852099730c7c1484cb7889a11aa5cdc30d173532d61a582f083c7078c1af4cb38bf21ab2658c1d305f124fe49f8012995f1c0c0ae4cad883a1512655c6c10e8d32a61118582994f074c1a582f88d1717dc3454ca583b20bda5afc30f16bd328e188805d194309e43988c9f8fa6260a64ecbef1111326e01c80b49933088c0ec4c978986325622c848c99271374343849d0666324605582f2991f16a43334c8d86da0f2a580c4e9096d24b6496864c87ef0cdc1fb434186822c02645c36501ba0d7a644c7c50ef61f0c539861b06b613f22f5c5eb09c21a0a643c5dd0d11321618086689907265c3344c8182b2) (ReplayFast.packedGroup 6 0x1d414387f1023e0d844cf8090841b11f4489884f127220ac059884b16c2206c32687bd0f26253c3e1864518560a4423d867d112608344264ced88ba116c00784590c8a19040a38ced05f630ac148847b0cfa07dc44981db006200b45a3822509da1a72676c45d0c8a33b41af823d100e0ad4147807519f533b61998299056a273e15b880717321fc249cc47d1056052449c881b11df0aa447789d29273117422d800f02c2201c0b28ac7026a02cc4258913109e0ac432681490f7a1f1c4a786c9139e08f414282891b4d244e22c847d1056117422d800f122617244a684cd19da206c6378c2b0cf605843508b57100e24e442a4ced8166212c23e882b16c30aa42258b60922702cc425847d1056117422d800f0896244c563847b1692206c1548b60969319140b283250521244e22c884908fa20ac22e845b001e19144fd8855067224643f087311296194440389131692206c3278b7385460acc14780750fe12d264a589a2922705240b089d3103502ce23e882b08ba116c00780b302d2206c0b18807055a05240b38ac70896244c6d4867c922705a440d825302c6201c15685b912262132059c47d1056112c577881b04a602cc5a485b919da21325a4c6410cfa11e429f40b388fa20ac577881b089602cc2dc884d0a0e2dca059c64108fa20ac577881b169203cc725884f0552034c17d825308b2212422e845b001e049c32284650a7e14ec1c38e49028e06e422086530f7a1f0c3e2872f0e3e1d443bd827905aa0b641df83bb066a02cc1d686af0d661ba461c8063011e13ea38dc3390c9a1c6c16a4e4b8b8627ec29d88550a9e00625a4caef08fa20ac22e845b001e19143208923169214fc29d81f508f2051c724854f13f602da724c6491c57061c2ae4af3830e0062577caef064a0c9c5a44aef8c8a0a44615847b124619f223ece2b0f76241423e8af2941f0bdc08680cc940b0d140194949976a213223ec47d140a212c71587bd0e42117422d800f08b22124322844b141e2bbc4a4802506920bc417981cf015602e401985ff0d3a136424e4c2b8c8a01dc1484aef86920bec502884b08fa283c71587c311761ef448e845d08b61164322864115de0c8c5a6c66b10a52bbe00785d3004a392c0b381f5109a051c17c817d169a141c5778546941f117422d800f08b21914320802100462d2c09a813706920a8461582f888fb38ac3de891d141e214c547847c9c4b182c34e4949803e072417882f7069a033223ec64508b2117422d800f1c561ef448e8a051096213c4a48a0f10a63924320853f073e11f4725884d0b1e2bf444682fb1c49392e0ea858319de180c1f14e4982d238fe4c1881a941f213c502884b1c561f1c36487c314e6384422e845b001e11643228a0f1c7e04d40b18167100e2b1c11e8e490cfa0bec191835f0eb20ccc3f882f90542021c0664e498b1616e471e86169c7f38fc723c6410a7e0e7c23c8e458cfa390e1918e418642009271fc58b0b7227bc71ec5df109938ee33d86770646248a4b8c64112e1283e22e845b001e075409b81c9109a2b1c5a483230cfa162c5074949909e38ac3dd890510aa2524426878f143138e61e2870a9693190401289231691252642a8459109e38ac3dd890508ba116c32286411292003c0ea82f105f22b5c07280cd165700bc5954a05940a38ac3dd890515e7215422c884908ba116c00786450c822d5c48c8683066617745a88b80940b28144298af31c6f1a8471a89ad1c5f0c845634af3940a214c7178e2b0f8622ec22e845b001e11643228641109e2bcc2c5858d109a160c67785dd0c0a180c4d5803319a61a3c0be82f902160a82579c84f1c5e191450288531c561f0c539845908ba0d2417882f906462d3434e85dd13dd28167178e2b0f7a2474502884f0b3e19a417d8c48940b191471b85ff0c0228140198669069a2bca71bc6411386213454785829c5f38ac3de891d08ba116c00781d5109a38bc719c9c310a538be717885508ba116c00781d5109a07240dc8e2b0f7a1e4c5638e35109e38cc46b4e358d423412719ce2f10aa117422d800f03aa21341a485dd0d2e1a84718c5df109d38be22e845b001e07544268e2b0f7624142f7867f0f1e1a0a716c50313c2165446a4e2b8c9a38467088e298552206a708c2a308ba116c0078e2919f601d47088e269c53061c713c2b1100d3896148881a9a6b07b469a41e383d2078a711c0cd004a04341908e2183920bc2483c9070dbd387e1768de89c3b17ec2fe80329c3714640074e1985ee0bc466fc10d19bd385e0ac88e103da09da70ac5b30b09384e26284c100493846322845b08ba0a3c707c161001d383603a80eb01da31c4322848896e7094c5b94dff856e01d46ff40ad8daa02b43704d2d8a0634b202ac2a700a9382e2898515001d3826637867903fe0a42703c4e71c0b13a40194e038d2e346c1504e0182de315c29e84091a1d37fe638828f1bfb07f46fdc0f3065d37e610081ff052537de44985829beb039c6db4b0b822a2c2a6f9c689145e334a6f8c4c1097937be2c38581044e075a6f5c5811bd616126f6c5f91686161434b8deb8a3237a611281d69bcf131c2648de598de2c1a681cd030ced378e078828c9bc300341ee81d89bbf002c0454ddd889a338a6dbc10b1b6d1c0608a87008e0f030417b4701821a12e2106c8bb14e6)) (q (ReplayFast.packedGroup 6 0x3ba425b4d7390ca211c436887910e6140c6b94eeb99ce19f23dcc0a50f71293e0218a4e8f733ba4016832d0f7212f2774c45f1dcf11840074ab7970a3b4c34387e10fbe1e1448e89db156e199a4edc86310d6276c4384ee5956e19a2771c02d166f00c4278488590f22cdc4ac888519093b4e432884710f22cdc4dd4b3192ba3b5a4accb3110f11ee61d283a900161ee2114c02100460cba052c959014a08a476d8a049d9b0c4440e4959814a08a476d8033044a256476685150a6a3b4a76dc115021a26ba76ccab71db6218a766cecd0a323b52766c02d045200340048e8f019600841d14229814a00347668ed90a2a14d41148033018e045425d8a9d07b20e82114c26d04523b860e781469dbf0d2c76ec34d00653b6676680a5065a3b6408a8a049db721ac2c688709db312ec0638a049d9b02947664ed78d0a17944274ed5845a08942c14ed384d2051a768c30115f93b3600683a50742145429a802107f63b34767c115021a12ea766c009006625640658225097a19140a34ecb816e3b2641b882d06aa20c2527c0e30195029601780a50062293c1a94ec78aa23af605b882a9d6f02dc41a4eb3920a2ed2527ca4f08b2139c25b83d11d65277643189dd10e13ad6129897e93bb27744354eb388b2003460d83a2949f003452783d107413aa62838546949f0294018802f149e0d4a753c6c3107d293e052802f001a00244b78a1d819600841d0496f89ce12ea052c26d014a116446280a508b23adc136800d070e25bc1d1802307f610047528a1d08b212dc21784d919de31dc170867d04da293a6a9c78513ee212a527c55300620ccc12486330cae0a2c42a86870fc21e14425885313ef2e142928b2f103e055c406496f814a31dc170867d06660e1c1a489f709b2109c677893717d225ba4fbceb5014925be434886110ea2ed44b78b2e926f21dc43c864b117e2cc2156cb830d09029675b800d014a15341d240a59d6e09b4006800906663acc28a85350a9e0e84010802307f610046778ec9055a13642178a4f1b0a19f403e82fb05be051c0be8297052a02944fb893716c63b1a4fbc8770ffe2d744fb4a4f8062293a156ceb71d663b2400683a107f633bc01085350a2a09b400483331d5212ec75382ed05c217740a38ec102fa0ab46a988bb1d790ab643b82ad10f13b2627385ff1d4d3b1e36188689d4b139c7524a4f8492293a760c28b05220adc03d4eb784da3adc22c88c51d6e31dc170867d06920e1c76084d9084e33bc762cec510a5244e16189129d8b2e1455b884f18a224ec3f087850a42212a761c2c3051531464368b3118a22b02760ceb71d6b11640068eb5096d3afe1aa884a9d6f0d24136800d06660e1c75985150a6a0e8475b83fb09b233bc6d0844b151619f416f814702fa213c42a85e50d121f845168ebd93d6213275dcb3d0fed2e162808b849d7338ac0a34a8b9516214a75bc349001a0e8475383fb19de134a75ac3d107453ace00683a49d631aac33b4eaf830e051a756c28b05220b0403d4eab9096213c4ee884c951720e44278a8b10993aa675483d11c893aa625d82e10cf93a9e00683a107f610041d984309d4b12dc751c45907493a8619180249d3f10041d04e9d804a0f645a14e9b84c2160c2da8b090e0f344c3834e998222042c17c4e9781522c7400b419382ae0a940c947898f12334a156c827030e20541568a5c9d2b09bc17c4d4388be350a749c1810be717cc2a34e9191c622765fb8471113a11a2670c32519c132e61308cb89d1f116463b8a9d097930c6618848c9d1b130c22c8bf30cee16e449180e501de31dc25e8a9d09193a2e319862d043607c42a782489d1311a4743c44d10913a16016802f0c153a0e2a78e009d03096c3654e7f8c860a3a49fc11d023e24fa6e6cdcd06c92dd60578b74973f0ac45cf4e7d8d422d8273dc085059139e62c78cc294df29bc2c68c5292031104329890114ed39de087826705f22c2c0fa81d89ceb0d3c7014e7384d2003a66dc60119b539c61a880329cdf122c3e580789cdb062414f4e6b891a025c2434e6986a2021c14f40a18576005c0504e67843e18ca732c42f022a08b40194e6387c237ba730c3010b1e2b7611e8adc9cbf00dc0404e5d8d5a1a62608c3011822396e48d8746849706d40d981f90495396612f82b51b69395e0b4828e9cab05c4687853e814b005c24980a49ca70d2434e4e5184ca098c0074e4f8b0a16040a281d69c9b2acc34b85ff0065392e33a828d00e22532724c62b0c4a080a708c44d0d8d369e6d384b89b5311644d78da7896e03041ec802499db15644c44b0586422c12615c2b504be343a610c2b30fed2dce67d8187001d2d864d6847d15e719e433b84cb18dd273e0a3828b138f07d40ed46c38bde1b0c4f5499f8b1a213249cc23d17d5244e0b0828a8b9319ec33b847d8b9231ba048ce110122214c23e871b938e20aa106c99715f907460e88032816707dc33c4091927211f4415845d08b6003c322864101222154059881b04a60aa417e8af30e3606e40a340b388fa20ac04888551272244c427820d1841024649c80b3109611f44158b6110360244106c64516e5024622d845d08fa20ac059884b1226213c49c8b611036003c322864d0f8a1f1c37c86c919da083417d8091051e061c4e7409188fa20ac059884b16c2206c17d864500a6) (ReplayFast.packedGroup 6 0x18347c64f998c0a071c2c140c5818a003a781c03303120a6415082bb1e053e5e34e8f01096d0e9e1d385549f2b05ac1454ef79dee3a3c7bc84889e0310a454e4b0183ea0a424a3cef71d1e12242748a4e874f02941d38f0116023e542ad8f6700420fec79984bd1f1219f45998049128e2b127cac64108b235441968b249e033a8c7804f93804208a47604f91860e0b62798c51903a2160a780cf311e013e3e007808900a13e0e28c81cb0b0d3c067c183a70ab63d9c010802307f60e9479984bd1f120e3459980091c3a16140eb8489006209147804f8d817603147c3cf8700493e2e08580c5054204f40074e7b85420a6473d800e9f1312dc7bc84bc9f073cc47c14f878786003a7c2ca4f05213e0e05283a70bf22f441d185810b0a12f401080230c861ed46db82a0874f3a8c1d34f818c8a0a8414c82b719f93dfe14c800f031600ca7bece8f00523de60878a4e874f0e9c5808ef5014a2f441d184bd004219f45998db7158a010c4a3c55b056a3d2c0cf829e926f1a0c14c87e10546251a1d3cf33074e13641c38f79126d3dee34386831ccf17bc7334f7990a2192c3de87bb129e24143418b83182e3dde597884c9eeb20b44178dbf0a0614927b9c33910593cce5e883a3080e12da797c3391069399e19c882e874f3a8c1d34b3782ae2092580c4c3134d0e9e5e883a3074a00842038df116023cba16ecf370cd6270c55d42ad97c21a143f18a730c36213a052cb371e86399c59b80a5080e3dc41568f330a5214d42a8872d08b2384c16e8f5e855b02942038b37055a14a429a872d08b223e216ec34b049a0b7432342ad814a101c7338f71166e0e1c1d384c306922e1476c833316261f7c76b82ad10f13dc62a683a29edf089410f8202994b0d141338ca49edb12fc07384d69ed70d2c7b4c4e700653d560e685869ccf2cdc7338f4386f63c6a733cb37014a101c1998f430986384c7aa8e671ece3ccc2948f5f1e222cc47894f678a9e0e8a733ce670ab93b6e08a8eda9ccf02947a184c3166e3ccc2948f551c261a9c7338333068e21547b381cd0b0e0f7c0194f6790a2192c7b2c7bb129324144a44e6780623bec7334f63806638741ef85848f57139c30187aa9ec317e42c14ef984c23be27afced5039a3d762c1858707be18327a9cf5310e93d6e45683211eb31aac5f94f57915a0c845f94f5586922cda7a9c869102221bc4118cc58b1e331216ec2e905ba080a7a8c11500653cd62528581085e1832796c8330f9e208a785c4591e79399622f800b07c23cb2691c84d1a46213a59bcf0b166e3992785cf0b1cc93c367a88f0d0ccd39960528e650016117c79a4f518f9e2084530881e9e9f252c4ac4f4d81e203cc1484f4b856a2642732cf431cca3d2622c8f478a523cf27a2c22d0d293d0e4d480a49e83051c0074f3f856e264279ecbe50c8d3cee18387cf0dc60b5279bc7131059399679b8e65166f045459b4e67845a399a79cc0b7105e20b441a859505593cde7858e659cca11640528f3300163cd61bb8f2c9e670294798c40707453cbe51e80ca96273b645894f2d85d612fa76dc02f021a2a7425f4e65814a2d0620383a892b3192c42842ad970a199c3e987cd0f0a24144ac852105592c4e4a7891d0cce276a175c0e7021a032a052c0a505d62c4c73285291daa2d041ce8edb1e573ca4790800e9e5322cc0074b419682045458982eb1cca14a476a8f071e512d061758b131e0e2d0277ccd13052139965898ef905d62f447328bcc9e532f342178032979b16042c2864105da12f25a0c4b709761904176858696273ca476d82eb179a14a476a80a5073a2d0476a8b13001d3ca61758bcd0a523b540528f29022a2d065a080329e530bac5e68529014a350c6934b1388c22c4c0194f27821a3c7e00784610971349e7838ef107412f365e680a505d6349c76d8f1f06a53c9668f8dee9e3f02941758d271db62f3422c889100652f36175822d179a1ee2693c32d1d9e1ee40198ee9096e2d042178d27004637aa778c0231bdd1ee61168b531bd50bae17587b90a523c7c22c8ef11d1d28be5178bb49e3f02941758f1f0f713c8e4598f05096d3c8601984271a493c7e2948f1b1e0e3c76692800e9e37099c6a44d2588c2349278cc8b31e0a12dc22f800e947f099451f4f178f7624144a488549e2b21b443c8d2310e53c464348f1110e93c4e43c886d10ee26dc4394609906621dc30488109e0f0fec1bb83a09ddb179441847b99dda3c1c3dc8b369e23348c4374f0f9dd22992776cf070f720d4c0188a9d014a3bb2786c82f0b1e20c23dcc2eb0a5202943dc839d08b23a3c323804d001d1ee63dc8f0b89ce376a783c02f153a3b3a3d8c2530f613bfe4108d23103d287605b88368f730bac29480a506a21ee422f84611e0a287425d47b98c8e12e425b804d1e090bae3dc8eff014a3a3c06482eb1e0d3c2635386330aa93c1e22c864706f6003a782c377001d2cde59b835298a321e462888729b7f36fc40b497f84a61ce44bf4eff8f723b6c77f8353166e1ee422c8031153a12da781c04901153c0677d86330caa1a9a77fc7b91d1e043477c84e71bb13bf6160828c9df710042224ef98f723bde22c8ef597a212da779c0c9001d1ee63dc832d074a117c1bd84bd1de30bac32348bf917e2cba3dcc0a50f720cb47678353065a00cc777c4e71ddb)))) (q (q (q (ReplayFast.packedGroup 6 0x6a46cc4b37966e204a752c87510c2208c434831113e1383e22c844b070e21444c688389a7f1f0c45d8ea910992bc64338d3f101909760ea82f883470424052826104ba068c20384851c26344c5788ef88347097422c810904c2068c7078ea50906196c5e8828f0c8e349409d800e9d4b068c084825d08b2383c68e80a509122f44037846d1251383e1308fb88347042412e81a309063a945e88d250ab6383c7a5855a9d4b14d41cf8ef88347097422c848900de003c084825d08b202946c28d1d091201dc0378fe31fca0fec25b80150ab60e342008fe704c205847cc8ea5085e11b40d1828b035a3c220d1c55b050e3c240d1829e9fcb09847f24fe39fce09842948535073e2d2c6898fe29fcf1554130839f1fcb344c0128fe385e207240074f9984c2058401981cf030a09141788287035d09764d4825d07492cbe48e8ee493e327c4597432d9ada1c2a12ec109014a0cb4294825d0a9a361413083870c8e112c7f08a8a9dc3177c56e4ead9dc200ca12ec5350a520424052832d04c23ab41d083e91f323f8413082710596126442a8d3b09b2214425b864b08963ba43de87c30f76049c3c988bb120a21344f589f3176a17bc283817d083a040419d86cb028e22240dc873b04ba15b400183ca9fc334947d04f999f3214a408480a50c8e3ba466484e7096223340194fdf8bf23a727eec5811f461832756c109014a0cb46928d850aba14d413083a100423ab417d8fa11e222d3632587bd123a2d327d0ccef001d0cb613083fb065a344c29a82f1128a3be4064887b03923c12236cb4701150426084846d08b201144d38fa11ee22f440108023080e12dc25e838d166613c40048a3d006217ec7ee4fa188da01144d38bd10746008401184071f4131466288ebf90a63afc4274fa188b212dc25e838d16522ccc27880091f4228f27eec1d70b093e9622c8f8909113d265ed800e9d4f3ea4474446d874a011608485291e9211b422c84c31d1a191c32a804488db3d24084854d0a6a14a44d380a5070e1cb44d48f070042008c7d286770cfa2a0432b83290c8e0a3c2258053125230fc6db817d0976136442a8be11d4e1a0c3f0876508d93f5622c8f891d1e2a746f8c02f149d269e6f881090d3e2a7c33b8679080e269c45681fd0a521cb26f8c0a502123f547a4845917a20e8c7998021080e37c427484e71f122ccc0198489147a181432a86969fb3097c15c89910c8e04ec3b84f499e923f52022c045091139ce3028032808b01147394fd5874a0e1c084852913523c1c29a872d00422a0432384611faa112c7ec8fdb88d220e27ecc7650fa63f5e7e688529fab00841148fd385220a2c162807a9503191425e838d15013f4648e8fcc9f9f1c4c4c286de981f2d7432687bd123a3f3475b43a7981e20aa084c109074e3d244d44fcd8cd63f2e1808311102d3f2642983038cd6199c55d858f0e2620c2084c851060604247db4fbd8a9e3af27dbcf9b10a904261d38303021219dc7db854f0d553ede33b867d0a52157459283fb1f6331bc75e4109860604244288f0b1f37192c3dd89051f2721347c3c5ef02853c2e41b8c0f10f1349e25d8d27019534ee4ac8d2b8f7624145c086829a4f118425b4ccd8092003a5a3c113021612ea084c3a70a523c2c08441438dbe20aa084c3a70212153c18185350a523c1c1d08d270b0e00240a18f931d792cc61ef8ccc83a307447a041099a760c0c1d385350a5202942ae8fa51b2211641cf8b3109062d1c08484f119970f7c6654109805e00b45f281090226043c306805101ea3e1a5a3cfa508b226bc25b83df1f36125c15d803303120a7c024800f04d22d1c7984b3188b212240298f8907be3edc4d784d910a2192c3dd8905166220d459c8878966334ac7d78b3106720aa440b4faf8552209a695c64b0f7a1cbc7d88d2b1f5e2cc2695c8371a56209a7dbcf9b149d364612f8d909f63254442a4fa59e0e0e8469385810b0e3e8c01080091f4a00bc3064f9f81ca2a027a0c5831a363d0269dc32b04be08a418183a70a6a14a41d0855d08b23d2c7c480ef00de0f7c19781f51f3e34ea7c5cd1b053d3d1e25c84bd09ce2a72181c3031e8e0e9a181c30313f619f4052864508b211847c58fb719ce3ef427383a10aba3ec45624fbd8d3a3c0425d4fb788b20e9c29480a501fa3ef27c5c3a70606116432289fb0a5202942748f8b1f6d079e30d81e70c292e663f78b9910090c0e052830309d23e6472e4fc7900e34fc4274f8b9e0e3e2c2c3457d8afa072c25d80bb00493f063e7882a9f6f13a4712c02d005e38927ccc4e9014a3322604c033017e3e64012430386063edc05286ad0d321a5c3028e0686073edc1d385290bf2302422c88911e620c0c3234fb7874e302422c8e8f0a52191c0268e7298130e9c0528fb708c219146048fc09f8b1ab434b4fc38c8a062c1504c098a6a0e8401084e704523b047bf82a310a621444158c0910353f0634c8cc90d593efe3228b471dd13ef67838fbb9f4600ca7dcc5290c8d3ede1d385291e0e0e8425e80211502191a7c5cf8b09753ed630b8fb3847a202a7d8c2b51efd3ebe19c8eec9f5b191c0d285191f513eae0d28fa98082003a7d3c17d14613e9606581d1085e12ea7d1c581044e161a7cfc1c71f3e003a7d0c5850062075a5a9c60516a53e7e0c281469f3b057c0a34f9b805a) (ReplayFast.packedGroup 6 0x2946a986a31f09354e03e89470a9a101c1d484c3090a154c68f84a309b20e1c75a88f91fb2354a75ac07d128e153420383a91c2612142a98f710946227c0e68fd91d79251e4a389db89b2276a6e8c2231e45276e42889598f7e213a463c321118d251e6e8807d128e22b44ed84a7014a25626e8c07d128e22b427384e90d423bec01986011ba1372612f8ec092b313645cc8958994717bc6e4494780fa101c65184d701e6276c4a384a7094613647f3837b10a6258453288511ae7265c7e64ca393b601f42618947073a3dda5ccc26718bd277e62a87d293b7251c1bd807d094a220c6658fa30bba00cc27484d910aa1a0c7a787e0928f01f40528109080e0e842538e13117f03847fb8c5e81c309b40e482f880fb01f4005845f06ee0dec45f80e1096d22fe33e84bd071a191c1728ce681c3277c03e837706f6074445f845f0016029477589db01c23d1c599802109d2139c1d489470922195432d8b1f1f161a5a070c4e709d200cc102845f1e8e002c59980e101a602ac1bb8f8906f60e747dc825114ca2ade41588530aa23bfc1838a81057e3a5c32a86970bba19ac3ea87cd14e61ce44268eb51f220cdc0dd884f0b1e2d3c30a4a8190a620ac77f8307109a0c0c3ea87d914e61b244278b9919462cf24edceeb13be01f41bb837b03a222fc0528ee309b20e1c5408ed31ae62f847f9884f13b620ac4268ab70fbe0b3c3c98ef791ae212a765ced310a600340c68d591d953b4e0068551031a35647634a81870e0e7462849df917e277c03e837706f6074477588bf0aa6153426c845f001a002c1c38ef707520084011822915022ccc0ba8f471da63f4c7bd80b70fc21e147ba4ef7814a01f40058377117e0dec0e88eeb0aa6153426c83871dee124432a8b1f1e223e1627384e90d2e3d0e30080329e2324a46a94ef7917e01f422f837706f60744775854d1ded354e44288531aa61f847bd4eeb9e8601f2768c37b11f122fe03e837708be22fc25b4afd99ce3e1245fc07d06ee117c00588bf15fa12f41c68eea9c8329fc78849599c821eec4ac4e41920a3dec42a4e2190a2386e3258e0f909e1ef448e884d10563b444294afd80fa117c45f837b14ca2144464c64b0f7a24747eb4885910a20da45fc07d06ee117c25e80c1117e232457e8e350aa92bf603e837708be12f406088bf11922bf42aa4a7f94fe192a6d1c67d0732390257ec60f00fa0ddc22f84bd018222fc464866506f607441c6838715fa0fa427884d91b452bf603e837708be12f40608e0f117d23261cd8e0e917f01f41bb837b03a2117c25e80c1071a386c27380331192155403e845f06ee12f4060837b03a2386c1c684e700660294464838715fa214c42588bf10d226f442148bf8c9622fc4264afd919218041bd83990ab600941208e2105ca191a464c535073600940e288c915f93c8e10e820295fb214432587bd109a24742ae8853109e090457e82fb040523260e2853511913b9668982f09d472e0c51c4e21838a3e641014e1b80fa0ddc1bd81d11fd134ee26c8d3a9663108c21786329193090c10182e51f71074622f838d16623eea03ec07d021207447f28f3283a323240e88e1b00fa04240528bbd1a4a12f41728e210cee195c323800f02820a62715c58d109d388608488c900fa07445de84bd05ca03040d18fb9162a0e8a4f8c6a31565276e5c289f117c21a0c3f087df0f0a247477289da9193074403e8109014a23247918e2b04da3882464cea304da0bc40a288f883a301f40848ff11ff222cc25b84b91b4e232406381fd07be003c28c81d09ff302940848fff1e3a02940848fff00fa2a0c7fb86469fe301f408480a51fe2369c0e68a429fe302940848ae91ff23c727f2c52911f1386e7f2807d0212029470d8fff2002400c7f883fb1fdd400e5418f1ca00302940848fe51c363ffc78e8fe5014a042470d8ff91fff33bc259825c9507190c2598a8295d309b45744fef9fe212cc12e8ff705f207340e9802501de003c7f78f209ffb3f747fcc4b305e63fde137800e9fe312f4173858684bb09b412e4fef822601427f5c4e904de03246538f209c373f9403e8109014a22cc25b84b91b4e0f7c0e68e1b05e23d06136800e9c37073406388b3119207f470d8f409fcb3fbc3078ff11fca3fac03e8109014a0e1c7fb84d9177a12f41c68ffd0cca3fe47b383a507d219f463682e70c3e18ac7ff80331b47103c42a8851170a192c3de87bb129e241449a884b1a6214840f58683042e17bc2d7833d1b453ffe0c2822e9ffb3fac7bbc38710a6214432587bd129e3ddc4254ffb9096165442649f190ca21b44f888789ff33fac2ad4ff79fd601f47994b37966e149253fcbe114fd3fd60c382990352051a7f9cbe10d053fc67f7810900fa3f940d180a51fe227ec7a380c104da381c30081cf05e20cc4121822f0282191a7f8c07d014a3e5a7f7cfeb0aa93fb6434887513e221827f5c07d021214a46d08fe49fd313647f3cd3b10a938ae25b84b907f603040124a8b84da38ac5454fe5821201f47918ea3977a3c72707c025168f0c8433e4a8b8392051a03ecea308b211840848f071f42190470784590a6a1cb40108f0708c219140d180a5151619dc32a865700fa3f945a3829a9fcb048474b8fe381160a6a545ce0f0a9a0e1c22c844b151523562c788d515f93e660cf822e9e13)) (q (ReplayFast.packedGroup 6 0x21bc43a88691c163b141998af90d09257e321864117c2382c4af8ec49c8313647204a7f89b229fa371c2670dc53b4e22f8c61897212dc06083d500491b8e3718eb502c624de77486468dc7068c5f086e318c213fc32086430a2a382c0648ec505f2317c17984d90372076417d8223126e21bc43a88d510d13b1606488b318be0bcc25f8e1301e60ff426b4eb781820da2630c1a318c21b8e3718f5298c33ad40d18eb702e609b43aa8c609d6f1d540fe8f530dc6290a75ac03f0a7d1b8e19986e282131d5408481728347068c288854f007e3ad475b4dd18222374275bc5111a7631fc019853f018e1d5444f8eb702e60d1c12e4eb783fa059c7fb82f69d6b14fc0b48e6784c23ba44c04dd181e2014263fc5fd18fd371e6e381729a770f7c2fd8580834734ec2a7886d0346205428388770c961f0c45d8e930f8a1dec3de891d10f21364335866709ee167406ec11b01b934ee69d81a29b3f1a1c34182171c2619ac27b81df1b3d068e01f81a308b2399c43b88790c961ef448e89831ba2209a733c1a308b200fc7338dd19ba23ad46c7c4871b1e123275ace1302e2382c29f4e6790a2214c22c8eb5096e0f04426864b0f7a1e4c28385ef0ace16747334eb58c961ef448e8e130cce077c4268e678c961eec48287c311761ef448e85ef13e627ac5da859b0d06084c40d831918753746130845900120324459806f18a213040b88ef89b77317c7094d5387b6003a64fc3db006522960648e0a8753008c6dd41a390a2153c1d4803f034622cc70588a514c9068e2a7864b0f7a24741d4826110a600fc33582fb0346327c295817102d229942558b98993f3d3476041a384c2002423080c9097e2e641fe81a28753214c4288b5d07511b8e5b187bb129624143714c51897e0ff46898b99928a0bdc11281d8914b14fc22f888582d2003a371c6851b862ed464f886a86d307f419841a39a2609840b88d15052214fc15185130a2a3ea44d381a30666214478b864c83470984150410983fa0bd2052c9f310d101f622f8033018e12fa01fc109007e2d0403e40458622208a01fc03f014a22140d188a500fa068c08486e3008a00fc22f888509920ddc25f840706d2154400580cb005a0934006802f115a14d42948fdd03ba3ec410141a38dc601141bb81a2934f37440c648858dc601141bb845f001614a401f807d014a221426484bf0156032c017802d134e332434e8fb90c16094444f81b914ca2144415864b0f7a1c7c40d82fd05b1269e3718045001601f444284c906ee117c01f84bf019600bc29489a71fba3edc42849a78dc6011422f89a694bb07d433c49a78a9e14a45328ebc928f31bc76048858dc6214c1d388508dc714d4294810900fa101c78d872c8753214452e881a8347042403e8407007e117c7b64109807e01f4052845908fe13142428e130986068c084869919921a7432b85dd128e0ea44d3800b06ee0dec25f86470ab202ac6db80cb04a200bc01681030c16028c44f8015037207d40f881f3052606bc0be88530dc6334c7e8878a8dc720744168f370dc63e421d4c07d080e251c22c8d1f11f1042601f807d128e221426184c508b20e1c1d4810900160ddc1bd84bf019600bc7ee8c50875301f44a38885098602941c38c511c260ea40e6889e95030ecc4c2c431006522160d1803f00fa101c2a685531a3e2f4426184c508b202941c384bf150223e46db888512523ce4733898495173be413081f31dc92a060d1854d17a201f420385531a3e3dc42618e1308fe220c7aa8b250bba25544c2ceb7143a3f344c2814294eb17e444141a3834601f401f80a514ea130c72e4a75814a068c01f8cc88347068c2aa81a300fa384c22c803f014a14a429a839d02122a2c7798a74936f26dc42948bf9eaa12b445f41a380fa130c4a38e13090a068c2ad8a8110a6214459bc64b0f7a2474589cffb0ccd2a061bd83771106227c7aa85dd03e63d2c5404ab78cd60c0441b4a8190a2192c3de87bb123a24147e6814310f1068e03e84c3128e384c22c803f080e02941c3810903463d9c1d48b8514ea0324007826d03920bc417d8fed16c6212c3de894f13ee2cda53ac4bf01c2317c1378f048753384c0e683a90c8614647798c5e928f116476243a99c26161c2568b9886d315341d441bf83ea161a076c80f10e2217c41888210ff2055c1558736807f354c4a3807d09b2101c0528eb5007e130c34f86970bba0ea42a880ad909e201c5198441047a29d43bc403f80fa101c58983a900fa101c05289471d6a2c4c26b80ed01e2034c27484e71aa6129425185290a6a15447dc872d002e09441b48033040a3e8c429826714ca3bfc5408ab71f9a20ac15f80a90fa61f5432a8a730f2a213434b85dd0a0e0c1c42786db0b1e235430a8d4f007e159c0df841107d61adc0564b139aa63ad4769807d1c2613a427380a5094e12941c38b9900662d4c76c8b8509b22c4c3ba8fc90fa61e142908a3310bd3b161ce8fe502113ad603e8ec5115a3ad41bd8ee31aa6136479a885517c21a0c775c7e50ef63b46519884e9d970ce44154ec580fa101c76583a900fa384c7658d5309b20e1c5948ed11d893ad603e84a7014a3ad2768c07d094a220c2c281cd02113b2e6a9894700fa128c20380a50aa23b8c76983a11da23b2a769c07d094e02941ce8e131d6b22fc0844d53928e) (ReplayFast.packedGroup 6 0x98438380249b9f0ea46a188b3039a003c28c826d07863e742ee8dce9d5f14640af826d1d5d3d3e00983f3077d3d1e18d8247039a05ac1014f39994621a279acc5f117d2d4628c826d16a13cb61378ec49c830cec7204f238032156a6d4ce131b513c8618c870a9e371ef43e187bb123a3adc45d890518ea35b477d4f179c8616cc33e4ea1816e20b2391c723160a3a82789cc6f0cf93c4668982610e470bcc17880c11dc908fe34285f711121b7435a8723047e322a787c333067220a41338b051d613c2e3e2877b0f7a253c08f8d6109fa0fc465d475f8a2e1d7a77dc4e109c6222466c86b49dcb07340124ec18f7a247466c4eb7923a323a758c8ad1b4d39ee19d86849cab0f642064a35870e28d401f4d8783e6361a720ccd919a10e5e1cb85a90a41374e08e84fc9ba335e43de4d5398b615b2623c0231ca9303e61582291b2112be15882b30fd1068e0378c948033006442a40a5981e311a00cc531003202942dc85110a7e068c2574c4782e222b44eb44af8b7212ba607c1fd0b7214440b48c6f07b237ba052c0a510a12b2e3de87c30f2629cc6eb8a7f90ce2d6c30a43099296268c40d40a5814a3e6a166c4f306cd02960d18019014a248c1918f588467288440641a3803214c42e180a5034608cc288853f02e205a44568def13ae0f64637423390a200642e180a51f35068e00c85c3014a3ef200cc8550a620b3400c81a304be0ad462341a3981e29fc43a82330fbe2474796406b897e039c639401994fe303c4198875061221bc40882330fce1b2400c82a306022b2a00cc2330fce1b24607830914fe20cc00c882304be2044166851110de14c45d581a3188a05c40b48def001e0f64230802500d602fc146805105f602143fd823d06720abc1af4233981e0c2453f8833046621ba56ec30115b9311e0b78511188e14fa607cc0f0612241e483864a9a5f02140074c4584be14fc14785130a2a3a9a60ac8710bca3cbc34249078f7624144838b390d023b5a607ca7f10552eae2998c4490fb116443e437399520dcc0c58f5c8c1322fc7098baa861314c430483090b62144429f851102d23c3a5bfc45900ee3902304ca7f0a9e182453f854f181d0dce09e8ca8861329fc1668f0b10ed0b364298a7f059a2142167c30906160b3c5e78b7e859b192c41587bb120a1f0c45d87bd059a1ef448e8abb0cd50b3648e84990bde27cc5da86830cd6107428385ef0f260b3416787b30ada2f3c1b983cb0e763052298c531007d33c633387d5184f11046134ccb97c21a1264cc1f705e1314648e8853111a206a53fc0a5126f162c42889b510a522fe70989ae914b22fc29586430c8224dc6c78c5114fe145432188a51731314600f8c5f063603247604937926e29fe17d8b4d10a122fe1a48cc909ce144c3218e0b0192317c1798331004203cc1f28d2489573c8445943eb807e14fc255803f0a7e0fac2a780a50eaa22fc0b98a7f02e61d541a4826d1d6e0be253fc26d007e29fc17b86290182191c01284b5081930066a98eee96c7139c6e9493785e6129c66443eb814a00fc29f83eb095705a4130893687d7153c3aa83eb02e6384c1368b1709560bda1f5c54f0eaa0faa255c4ab0c8d29fe13682f705e203041a58edf004a09242ff84430c6522fe2a78755014a0fae0fe8c48814b00fc05283eb0a2214fc2168a0514fe068c45f88ad13ae0c8c0128af987b23f8245fc51103fa3d7c45f89d694ff14442a7861f0eaa160a502cf570ced0fae1f580a51eb63ac2257ceb1115a07f47ac43eb90aa21441f5852b0c860294257831f05160a8c32987bb0a2a144c00780c912660ccc4a444af87d614ac28a85130c8602942a7803f140a12bc53f86770cfa18a41918321004a1034259895f05f2326473d4a7f915a129c1908c5f16163dbc01944af805e00c40078f21019212ba502c5150a26190c00780c9116612be45684af18bd0fae1f5885492bf0d1c50243eb90a2153c01f80a50a7e10b43aa83eb02ce04d445686770cfa18a430f862b0646009420683d1094612be1998f6516c5128e13682f9045e10ae063803287d7153c052803f0a7e10b43aa817303fa19f425683eb001e31f425184a7085600cc1a28108895b09bc697442d9b0a05c445643eb807e029429f854f02e607f433e8bf30c52187c0078b630f8622ec0b981fd0eaa0fac21684af095a1d5e13382f6895f0d1403e442d82e607f43aa8a4287d70f6c21883ab13e621320d1c45f07d502960528511034610b466584af1daa3d42257cccb1fba0f8425984af094a0f6412e8fef1ff910b60528511034610b422f84611f420f7c25a8ee903aa09742c18ed50c191b8e19981a4885b00fc0d180a5180214441f586e31f4210b41ec83df03aa059c2c18da7004a183476a8cf08dc709bc0648ec5116612fc7af8ed507b20f7c0128dd1006510b601f800f07d70f841c28581085a3f72052c1a31e26068c24c8be10dc6257c27f8af909b23fcc3f087df0fc628b43c98a7314fe21bc43a88691c160294361858f006a159c2b4861508220fac1b883cb025e1d5a57cc64104c22f8457c852b0a2a19041308ee5054634540118c511c153b965f086410c9a1eec482868506663b14705495f8dc600fc29f81a312bd3906709848c98a309840648c511165257e0b7855c8dc7068c3718e410c8619045f0895f15f3))) (q (q (ReplayFast.packedGroup 6 0x112c2c0867d10721cac1ec8c6f072a284c40d827513350c6632587bb120a1a1c78782138c961eec48286870d0617dc4b687c50ef614043de894f0d62284c0f58212862f2d44007423f8c961f143bd87bb120a22b40ef86830d0e25b42fb821397462e9c668401b90a2006402e8f230036212a0afc2fd05520d7a00dc4d90036023e2d9803f08b2130c4d784b70cfa350c33b8c9507b2187c43d8f8d0642293a00dc5010c961ef42d9808f0036190422586770cfa1cac30f8b250b060f640fa8f13004a0c8c094c82b04a6206a00dc64b0a021eec48287c3117613642d9855f0cca183c25b812907b21a142a28cd31e263c3c109881b142630e40ac86eb0e7e006a047c5b3007e22b4047864109522c9452e85868253136425b83d90b663c4c325850102be1ef44a7871f0abe19943078681083e17dc271812914261ac40f586d70d7e2224377879f003504a625c80ab10521ec440c408f8c961364280815f0f8622ec3dd890509921b3404786850a8a334c0808213083a3c3c1ca8a13131a04a464e408f915a16cc2af85dd0d02107c2fb83c309c622b40ef85010c961f0c3de894f0ea21eec332860f09321b5c35f88890dde1e7c00d8829001e00d4047881904a61b2c22b838b075a14841dd843b0b5d023e45681df098e1f1c36487bb120a063c3078c6f02d6099414582a3058208fc78587ee8037140432587c30f7a253c3e2877b0ea2243c1ca8a130d62263423885af08a22fbc00d843b1ac205441df808f00c10b3e05587b082bf16cc7a98eb10642091c0af405d80320174167831710c23ce443a4317859e017400c8ea300320c5c5c28a1a862f305c51c430b84d235fa167c8510032212c4ae82cf00ba0c2c791864b0f8a1dec3e188bb0f7a24744a7868706663cbc280896d1d6e28d45fd8c3d150a301c18b833d063130f622c825f192a2c8c7d64bfb8d0e367c7974a859672205a167c95d059e0c2c02e85010c961ef43e1894f117628d454284590d061a1c2ee833316a2003c064826f1e5a317c1798ee31c2612ac0898dd506612a1622c83e10d9a030426284bc859f0c2c22c8f2300320b3c7098d8f007e2f446338b0886170c2c428479796f220b2233cb3910510c2e00c8a85108a192c3e2877b0f762414431830b0a02284c0f5855f00ba183c23386830bee2e8c2d787970dba03ec27b4a858032212c02e85011437119c32587bd0f76252c48e8eb7120a1a1c3418217150a31d466849a18f0a1d9474848fb872a253c4878e9080bb017442842cf8b6e3d1a0afc1cd095a057c007405d80323c8c0c7849900ba2e141678b8311f62172167c05d00322e14791818f09320b3c4358c1711f7192c25ac7bd0f861eec3c988bb120a27ac4f98bb50426107461c83ad02021b8439d88fb13b204bc0c142cf859e017400c8f23096a192a2cdc459090d159618d816b04c20a2a25acb850f7a253c51a84b50f7a35e43de891d105e30f43dd89050f8622ec3de891d105e3adc6b684e109c62fec38544b58f7624143e188bb0f7a247422c84d91af23adc6b684b51c2622fc45984b718c20304063800f004a0f440198245030a166c40f83170ac9166e0b08c9500ea005469944b58f7a35e425a81df0f7624143e188bb0f7a247440f8eb71ada159627084e31e4112d618d82db82d63642167c05d00322e1424c82db17062174431864b0f7a1f0c3dd891d0f2622ec48289eb13e62ed4109841d075a30e438b873b0cce19ac2ce859b059e0f2c6a9430b9342350216dc05d00322e1432587c30f763c6c45d890510d621144f589f3176a284c1ca8213025230e45f7898c80bb006402e858b05b626d443142db80ba2c242db858b09b2006416d84591c2622fc25b80e317a2325216dc64b0f7a253c48e86671a81017602e84b50032286a02ec30b007e12d42af84d91e46063c3078ec51cc621142808a130c961ef44a78d4103d60b6c138805c85b721142808a130c961ef44a78d4103d61f0c45d871f072a20d424c84e109c6263431e845118f604a40958cd30d0217dc16d82d50dae03642b24ec588b2384c45f84b707b221ec64a4e639e36192a57fc5191a762bfc01941a981e23d340d4828c9687003428b8e6295ff17f4798430b896a00641858a1b90c6192c3de891d1e6d0c2e18588528f3701bc7a546cd8a2e0f841c28a1b16850c2e25a81df1e461b3432587bd0f861eec48e88bb120a19ac33385a909c2138c18c830b06590c6618c88168d9b192c3de891d02d628a46c8415f82be072c101405d908a209428083951426192c4c681510f7a1f0c228844f0d6e2ee44878aff0ea21e6c36684710b5e01747a74eaf80260efa6e7c51707c21d7225ac4d9003212d42c585b71b52192c3de894f123a2a3c4318d419a82211225ac019096a212a353c3d919dd12d679184b509b236a40e68eaf09b236a4123802308b23d4c00780c904de3b1425f83df0d4e111431983471c390c6618c832c896b3c8c26c864b0f8622ec6e787bb120a3d4c7a88da7096a075477344b58c8a19042c185870bba12d4342833305f13d4626c8f531ea207540e98ee71eb2135c1ec8ef3097d3d6607880c1097e0f7c0078bf984de3b145fc80329ea313647ac8f5109ad3d6606080f30ead3d5e38383d90b0d3d4e28b83e11a7631fc03e4f5187b216142c385fb0bfa10ac32084be8e0f) (ReplayFast.packedGroup 6 0x1e4c5398a990bba2f1c6ea88630a0222ec2ee8cd310e2126420786031db221ac4ee8b730a0a159c0c1870f1919375634c8db9845a39c2630c79b00321a6434a822d0c961ef46308d9f8c0639c2502ca050c95041e45481f5065d029e0838111014d28163de891d114b199c33583011b711c3e387875a8f371ab40d4c1a910a10fae3508274835306a400c8dd51b3e139c274879b07d636ea3cdc79b00650fae00c8a050a62189434888a507d528162e18a049b3f367c6ea4df9869a003c6f6c4611e5928163508a049a77144469d4dd5835200646ea84e709d234cc2e186a113f627fc45684c703f611147a18632910322040074de981ca0cba6f3c53f110b117c23088849aff097c6ff4c7f935e32540868a4e83bb14540ee4c678a223b542c18ce50a7d2ace45685cb1a0d1e6e3cd862515651e6e0e98601069631fc3cd858488e309bc5e64225844a38542528d5088af1a8463343978a0219ac3e98785072e1f3439c8765072a238c4dd846908e216ac31e844f05ae0b5406b812b08ad107e30086968353214400c81a9083e35fc2748dbb869239326bfc0191afe107a64ec5dd1ca506a60d480190d42192c3de891d109a38cc4254bcd894e36ea254c00b07c9107e00c8bcd1a6609d40d48b850ab6375426c84e709d23d0c64e841f0952212a20fc9fb08fa107a254c64b0f8a1dec3de883910362e8c2544c9d915a172c64e4dd580322f346d3cb630d2a33243008e7098c3247416e4c178c961ef448e82dd10a52d4e020808a94bf20d441281d185fa0aa41298c30835300640e8862503522acc2fc8e070d290c5e1a58316835307442d9858b0352192c42986298f7a247464287bd123a223440b423f88b212e4527848c83a3318400c81d1047e13a42738c170bf2156c2228633048a00ca11fc01918ce074611f803f035200642fc86a10c52369c195855b14be139c274869115fe2d4c0e88e550066003c6ea802500da32526eac62b1baa071c7cc4a5f803218a452f8de700661eac69d837f0765297e00c834f14bd37560e38e4896a713a42738e13094a2d4c0194da7803208fc2fc8d4109d21a4457f8da71fd607440074da79c26129c0e68dd49a830d2452f4c61847e116400c8d411c26369c7f581d109d22bfc0074c178042008c60b423f8ab600642fc8c61047e2d8c4fd8c9d915a131c12384450c6508fe11f8d3298cf17e434a4c61847e2f3600c8a878d4234ca0e8c51707c2074211fc0190bf22a1c3508bcd0d3608fc4fd4bcd8d422f32543c1a9003217e45438c66979b0d2c6304a878bf232745438ded179a03046f48dd49bdb17e458b897b1bd3074c7038cc8950f0d2c1a6869115fe3d4c7958b17001e118413786470c82032454384ac9bcf0d446644dd58b06190c17c4d9f803235fe1a48cc89a83006464ec5f9039a160c2c283490f372a0c66441a9803217e40d484590f36189458485b70b6a13145bf87070a5a2f441d18589001a35023cdc1a9007e156c3cd8b7f803e2dfa3cdc03f08b200643cd802307b213045e68a9a8f3700940b585f907860b6c0fa889f0f36003a0d4c019193a06a4312864b0f7a24742da8b0919a209840608f11194e31826a9cb631bb535066f48696982f305c012475f88be1d7a0d4c019193a06a4699c64b0f7a2474668c8530e2620aa0d4c01903520c740608960835306a400c8bcd039a0c6c6244bcd807e17e401283d91caa2f343148696835300640d48c9d8d421b5a633cab30d2e31865b18edc987b03f470241a9875200642ad8c3d168631840798c6704c606a2633c0f3001e09940d44c61875217e47ef84d70a320f646f585851cb2075a61ec261187a03cc0d44c3d875217e47ef84d70c8214641ec858503a630f41a68bfb16c600ca61ec0fd1c0a332260bc3d91bd9301e033800e97f71a4470f84be96e722ec53985e919a6082430b471d8bd2184438e8888961f130c22c867b0cee0c7c637840907fe2a6e7c48c948e971d2c5da4a858c7a2d7a44cc5011131297644984c911c322ac33d489991c222642904a399786122250dc1cd0959284e2638e430cf121ee26386768f2f0f64721470781822c3c383473f8cfa3bf403888928daf379c68146cd9bf2384a2b2c5651c251afe22f846116e5006e0ea81468033006c00c85548d4f14640a3462181d203ac14644b5909e0d5442944a9929e238c0ac88fa88a3114403044679d1e068a22bc6d117723a04357443b8b6a1a9a0bac175027604dc7ab401b8036215220fc67b0c4a19f220ec17d0f110e2e13682f686eb0894179431984a61b2a171c1c505e109d626189ad1aa219dc4a68a9b01ca084e7478c94811f253c39783750e5501764ce826f0c8d006e428801b00323c8c5c2818f00ba126432585ef0f76241425a8a0680bb213400dc851003601747918019011e084c3cb85b3007e08fc78b802100460f6472a8d2519de188400785171d3908fe45684a5094e09d2109c23f0b6600fc280821308b219f433b8c950c52187c077864b0f861eec45d89050d9a395401281f50b06190c34383331f59084e171864b0f762414109846685c708fc32587bb120a16cc01f86830d0e177419982e30e460f6420686290ced0b8e321858305c619f213ac321039a3d5432182f6811f006c02e80191096023c32587bb120a1ef4280823f0b661a0c2ee83190c82)) (q (ReplayFast.packedGroup 6 0x25a452d8831100633144174a5b92d2213c403830704a606b422c8add06661a6432a848b00a63f343e9873114b52b766ff8747171d25a64108cf512d1155e22c8556946b201c73c884c93bb2b8c56e4969902e2004730881e8d1f214c3a081ad110a15446918807035a1d0423688850aa2249c40d884f0a6236dc4ee865712d21774302868f0c062d9c01983b51baa02243af8cfb001e04d4686858b198527760d68551057e25a4302868f0c062d9c043803292d31a744ee8dda924f11b40d68ec7110b214c42589690b3e14040d68c61110a11644158c8508821f4c3ea878514e628d45608615109a177434a869d0caa0d3c1a8848b0066293c49349698e82213a442c853109606b463087411d9211b4442835510a92216410887306721aa476b8b770fce1fe436482a71825176e20585da8f73269c3dc82a089df145427748818ebe0f6c1da452b97c2177c436446d910a11640d682b904be2204298855116fe149c6238e13004a068c2438491065e0a2c0b488e9001e0f5423645278a56149c622488184be06b415c888508b21d044b48647110217444ce803f16fe3c3c28d8141027623b461f899106a201d40454f0f84be191c1ed83831bb615f4494488184be11645938b231e6636dc32a88809d7301bc0074db79b6e1a624b4ceb910a6212c4b488549d73097c15c8459164e2dcc5918f33001e264e0d1806f1326384a442c853035a31842a887410572348c12f85310a222eac532888518893a4678a884f109a163c5f08cf09beb098c6d24de78a2214c415c825f14ca2eac6f34dcb9f521dc26dbc6951b3f18146cf4da7985e199a56ecadd10090dce12f837311da30fc0888d799daa0d4a630c8530e822e0642589c5909e271441c49c78c0600ca4b4c3550f16219a3a0c1ad138e234c42a8853138e06b446985530a9a2e0422c874118c220b23a0c4590aa61534630880316e6205c6df82a5062225a43a087ec92d311642488b770c4a00fc24580531f9a25a413f4c6196e602da515c80710360a941298a2a981b04d40074b81970220ac5c1c30106720e5c41c4b7385722dca5c0c1ad0a9a212a5b9cb2704be3f6432388e90a2e3ea24e3c853138e215442681ad0a9a212c2ca85ef1b9620aa3c5c25f1af21e2c3ef89eb176a05f41998c3e95bf2e0442a4acb970621924e7c83f0bde211a4e3c1ad0d46369a43dc45909862b42382c5cd10f515f625b8df5097d06b60d688508aaf14446308f3c8167061c7ce89c7016503166a180c5097114ce3ad870502b507763c887a283b708dc2f48ade835b06a42ab857d1d2214c40ee8641035a3a1477486e3115a076c70f81691f7e182a0edc557003206a42be8e910a62077432081ad1dd21b8c45685dd08be191432587c314e60b5c0108a7b097603945f9867d0d1e162c2998fbf03b63fd45b946e38b9e059c29f41ad83ba00640d4857d035a1574230845f139d06b600c81dd0d3a0ccc34a81a90aae15f474885310c961f0c3e38a730d9206b45ae8c0d1b6e162c565884f100e2eb43714acb906220bc2ef8aca9b6f19f417d884f173e201a606c46108be1904456866f0a7e059c00741ad83ba00640d485570afa192c3de872f0d3a0ccc32286411d2214c40d683091056206c16b80ab13a6008400f8aa1029200c477481db1d712dce4038a21109d2b2e4188a21100507760d481dd0ab91b8e4338c0d103d077600c8557035215f40ee8e850bba1b8c56884b9096e1a3c1e084291e06192c7cf867d0b162b2a371c1a90aae15f4748853103ba3a1445684c70992173c0b6853f0c86144c53d84bf149e3d2c3714a7b88520f92371c0ab1b6e1b8c184492f925e19f216bc9230cfa14fc0fe832883bb29ec2ab81dd097202ac00c81a91d2212dc7518eb10d3a327c1998be5118a191c293867d19ce012401988e907a20a8c63786530f7a1f1c38f86c90a4e19f417d8b73109e0b5c1298b9f10012dce4188b9f100529ee00c81dd097229ec74847f7823e1fda53dc0ab1d461a74527833306121cf60b78f4a86130c24415873d0f62206a0eec1a90aae00647488531035a22b42e784c91d463ac434a8033049a19cc1ed81dd17ca29ea0d6c8ad0b9e14c40b6853f0d2a1a7433983331ede077411881ad16e60c24415874902be206a773c4c3047d273e758800f056a19143208161030e273a762cad50cf93ac61a7869c9d470d4434e43db805e002c1ed80cb097d15f60d4857d0ab93a764eb84b903fa0394012457d8aae3a4429885b90a22302429f88ad168605bc0b189d70652039478f456f8c0615f4449856f097602ec0728f030d1e19ea2bec6050c0619dc33e868f158a00cc007857d1fe93a460d485549d03140440e4e63915a19cc16d4e49856e022a70fc4610c8a10a477484bb02d22bf24bfc97f0f99386e25f8f8301892c463018b109bff24747864a038092280c25f83fd0971155e2ab81a91c353756288806b8c8e2f946a183a900d5318622c806b0b7a2f2c547c1f3113d155e2ab88530a6206a42ae864b0f7a24742888a8f0a7e05bc7e6406b87c2350c0358b42981305b45e54b738c8614ac1454b359e62302400749dd8a2200c41ef870f0b1216040eb85bb001a11243cdc3b30f551d762838b348e1f0f7c3ae41dd979614fc0ee82028aaf1e6c0d48557031e0064630887110c6192c3de87c3129e) (q (ReplayFast.packedGroup 6 0xcdc3d8405f80be11aa4a3c06b10a114a612f894681a3002406845278a52149a693c4c31a4d344608a8d109aa7113424f452b8c1e14aa479ce8d11e534ee0178e1e8e0f1c1c0124bf981922fe2480c2b11201254e1538952984b227c61240d19c4603424fbc51d13ed2e661308b989a4f3df42cd4d11805a39da685c0231c1131661308c589517008c5454cfb890a3f5267ac1151e4d33ae1368eac8147141c74940a18142028a3e0c2530f812e4e4798b92862f181418b4c8d84a63e42630ce651a8530fe08a8f6a9227098c4894b458a322d12371c5150dc5166e261859a9857098c72b4b81806237821f6c3ed19192b4e1bb8cea9133080468543b19c2e22640a885a113a21b442f383b10d5d2b462dc8ad294b70c2c0c3834f049528a608d84f68d1717a465e8546888f179c444437386761a2a04bc5b11a7501ae514806b15a22e0461580b317da318436b8c3f058a025c12f83731a861cfc1d2867118de0c9c52d83d91a4e00bc2234bed8a2216e429c8bed0a752f8e28885b9014a14ea568cc3f15a201ac5148b8101660afc42a8be319ea097c1cb8c4502de23a4042800f1c16117c5324cf5909e2f845c28839109a304c4254be3816628a45c0881b10aa2f845688c61105602dc5ce88db17c52e7619c86df173a1ec246dc46108be236c0b1800e988b236c25b8f070a7a150432185cd1a1d236e320845f11b530fe0598c45057212543314c2b97022152568c06b15a202cc61f8c2b012f0b1433988ad1cc6097c331828b051a059404b88e8985730fc568806b0cde22b426380b319ea05c46154cf5987e2b44035867309920ae412f89270c8e0a344ce807a987f2b44035866f115a131c5c080b319ea30fc75e4cf5970228a442a8c61909e311e47d884a988b2e044158855067204ca61fc16d185714ec2a085130741304e2c68d2093171a945f985c3131619dc28988ad03fa07ec5538e9f0c6d28a603586a501662da45144bc583f6109631b8425088928a63528a28970301ac34f8ad181662da4514c4950cb9262e38285c313151b6e4c787e10fbe13fc3b286db123a1cde514867489af05bc6c8439782d234420c8c4d70a2216c429c853b1e0e0642035c85301661cdc0358397157f1aa46be4397905602cc1cb8737157e01ac42a8adf1f9d2afe28885b10a7214ec783817102d237ba39bc06b016620ac05b8b8100d620ac1cb8fcd0f9a241439b851115a11cde7e687cd120a206c42a825306723f3c7c98f3b0bba16c45e244d78a2216c429c853b1e0e05b40b18dee80d70e5c0598c2b00d60ae412f8663092a304c3208511157e135c5278f3f051a05c46f4406b905602cc1cb8c2b107201ac2888d2280d702cc691881b00d6112c230845f0e6e003c46d82a502c6201a615ca910d462da424a4c1394ca118422f800f181b05a446d4bed9e0e2e3e7d18ce50b0d2e0e163865e89af135c25c4b818d522aba5b5c7cd120a2b467c988549513144453247378e6e2a240a48bec95132a247e64abf805e3a1434e810d1db612e425f83a907fa175c1f287878a2614e209cc647027214ea155c2ab0f0d0e5e1cb885289af12fc1d483fd1bf6378c26b4a938a02212a1cbcb81072e1a8c6a9869892ff2ce45b587de924f097c230845f19f6303455f4397872e20aa45cc97f0f9d221602180e300f519d6128863d11720a322b7cb83109511b643c8f2f1b550e5e42a883910a60ce44258301072d06b620584030c6d02ce0d6846d0166116454f84c30caa12244d7848701c600fc4498fd4816711b40d68885016615342b7869f0e0a2fcc34c8a9315a219dc22f85b9124629ec6d680e512dd15be0d680b30a9a2214236869f17e625a42a885310d320ccc54988ad0cea07f45e58d0d0a7e36b47748643085215f447482bf0267206c41c882b02661fc2059c927110a2e3c0d6855308da1a7c54980b315a219dc33d86410c8a118422f8ac5040215bc2ea40b3835a11b434f869906a2154c549822d098e22b46158dad182610a417584bf0c8219140598ee8985708b44e34c259c3619042c34b8f971e1562537c84b1036201c537884c982728f45714b8f88da06b4442869f0d322d9e4618dda95c7002c2308a7b097d249e442846d035a1a7c34c8a930e821b5c6d68429124e131c56e8c6f1b2211b40d688850d3e1d0436b8a930d3236b4214892715ba33b415c8d36924f1a7c34c867715aa249a56ec4c7115a31bc0ff8678910b11b40d68885152b15443478ebc92d32fcc3828c6e8d1f154429882b90d1e118422f800f04be05a46d28e57188a01c44914885909625a4442885511f714042f2883910362a542d185a110561b7c47d87de952b20e42808d2092d306b44b48553109d25a675e8885835a11b43a08969110a14ac5c2884b109a163454a882b0dbe1f843c28c2510712a566908846910b25a4442846d0dae398c6a183a5109611b40d688551056140436b8e6304be1d042f286df0fc21e14516854702fa23b461f811106a600c42238a5b0b1616fc54a8c2a94b739547894969835a11b43a0884e924f3b3c69348f18b1a23c2442c1ad08da1d042ac43738dae1d0412f8b730c82118422f8373001e16fc44986711a1e0a3409a807119f51d063528ce1115a172223ec47d0cf51a3e2a882b90a4e2992236c853035a2214298868f0e82249c2a8846d0aae) (ReplayFast.packedGroup 6 0x1e5c0b78a5d11d11e5e2a682b9072e301c79f442d8c9201ac040835b04c210b2382c2c50d1d1afe2a882c31c011a3e1308d131a2a0a340b88071004910b628882b9151203542b78927085a15341cb800e885b1aa46f3898886b7064418f826105721a3c1cb828b085a248c0608c58832314442dc842d024f14fc01f853a81031924035835b024e020207cc511062e03e41a6803309ce2c441ef86030d2a16f446c41278e0a214c1a480f908fa348a07cc31701fa251c019408190360d6c324806b10aa020409385dd15be1794427854d148216c458680f8824f214c41c89830fa61d943e689050d061a1426c84e309c20ccc19d8ded11122fdc70588f90896117c234800f0712049c359408186b6262c427864900d6064442a881b0f2e2134040823706762ed43f18a7310b5020641c898b109e236c27084e304ce222437086f30d7e1d9437b8a2d17ee02044f387f1057e27ac4f9817d075a0a7435980851c16049c3a4cee911f11afe271898b109e1d243d387e1176a0ccc35f8807054a08f430b861b0b2613cc5a7830f1f8d236e50388af9baa1f923cbc2670a2216e42b7879714763d7c456479784ce14442dc856f13ae03543cb8fa0832317744c58705032221cc5f085110b7222ba0c8c7050bba14742ef85e50a56064428888af8b02160c78381cd03aa22ba46cc8d90b123ba45fd46bf84ce154415e829b0d7e021446d88fb9c1623e235fc2bd152a0624133829b06161afc47d8c371302382c74a8abd98be0762559c2bd163929be2208a6e952b099c14c4a6f8da6186a52ec0851c1529062a680ac934313a41a686988e8f0c441b38d890e8d23ee47c82bd0d7d1c1634f8bf3086b1c14721435b9036212c41c843511f6215442785010bca110469085a10b4626843bb87a70c360d6c27184e11ba61b4a1adc7e10f4e1ddc1ad84fa93430e5428089a094772c1439188ad15f10d6e344835b0c3528566e986b4938b099c50a495398a628ea47dc84b11f61924035869f138a297421a8839170a254c4274a13846e185a4e2ca130ced23ee47d885292ff0d344a348fb91f6212a18bc31704de03246534947818e097444e48fb886a271244ec02d09d237e403ec3e100f90c5e30281d3062e145c1f0858890d7139c07e83df0c0623647748eef097e0ea42ed82ed0b091f3e75f8854886b192403584350d4a2acc682473784ce0a6c6d882a08c6b0a6c15082bd031910d640d88531072212c4c185010fa61e143b28395137610d429285ab113918be3438683066617745a8456f8a2e352223ec9f10d462d8c70286a313e2107e76e8698880b154462b406b80d62142052c5b9014a3ad45f1436f9cb2097c14d8bdb1b963ba4590427d8d423384456847d13f502b6288836e80d720ac13e85070a0202b4202856f103601ac4258a9517c62132035c06b0a021364354841f1afa379c74888528adf206c03584e909ce13fc15c825f14ca035422f8dd91efd101628084ff00d613642028ee31586206c3a0841f0a9a0ae412f8d59072e38040c6441f90c6300c432427d905601ac26c80ad083e09f47718ac3103621544278d59167217947d3427d883e01ac27384e904fa1a7c40d80330ade0d3c72c456f92d21b5c12f82b919da34dc4938add0c8e3f6433d899d157909f603584d9083e09f2236ca8916e5113e487891d0e6e1caa20fc06b080a107c3a08a40883f136468b8852880b36ac035435d9cb22dca056c0ad10a10b1e15d8e6c844b089466d419190ca16e443640ad928e02b441582c71dc6141c28084ff09b209c40c88b29016e345c425884d10a615442dc8ad119ca160a0c8c2c70a0e1404138819113161a945588ea0832309c405b855306ba06445b587cf10d50d76431856f10c90b1e27484e70a0e140427f82c70d3e212c42680330b72181476a8696858f36ac26c827c855b18d4202862e82670d3c099427d909e378466841338d46107a056c82b128e11b441c825316fa136413880ad10a6213c42a84410bca311c59c897f11f60bf419c8a950fc21f8c3f2844f17da1cc45168a730ef621341568547087a079c5d384fb06ba32fc13e40ad928e11b441c8b7d09b2139c2748133109e214c019869f14de0b1c1a786970bba02b2537c69f0066212c6d78953909a245e2ef8c128267251c5be84e909ce11b441c825310a61a7c0998bf305f61fc408f82a7122e1cbc4a987471f8d04ce34f8271109e04cc01983330d2e1774302895314dd0b1e1638ae09707177c41f4953857a3352236c82b128e20e45be827112a602dc2a9846d10a61a945b4446d84e211b4520c0b714571a945584953928e20e45be84e709d21a8c4a9854d1316197c15f8a4092a7251c5be883904e2254c4298b8310960bf451549538d4613a42738a4104a60bf401987f119b60ccc4a94dfb8d462ac2520c2530ffa00cc17e89530c0229026f4c1fb0c65378e55880b6931715344c54b838d4a154c5c14b7d96fa13644278fc11bc31f5c6eac77b14650c1622083049b5b00cc1348ddb1f86191a5becb7d105536ae27384e91b4b1a8c556803296fb13645be8d17980621525becb7d09ce13a43518daf00652df63328b7d16d633425bec4d90d4636942a6825316fa2da468b4b7d8a9a2da45be87ee9b4b20e442689bd937a212a13ec6d10daa1abc381805704f209f4152815c866f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71c3318467183e064412f89930a1b2c8c007446788b23ccc23f8d428323088435184590d3e0bac0c481c7002a296c2fe8023003e112444083b30f56376c0c88be50a1a003a0e3c559133a02ca0c4c45904421a7c17586a309220afc33185590166139c27486910d1a1db40198fa50312071c70942eb86920c5c3a480fd1139032e110869f08b2032c2338c1b05d6097c15c8a650a26003c0378991051a05c42978b7f065d0bae11086a301960bac2338f0d0faa1f5c539877b0aca12d2304c2a50fd117f622c86088ba30e74007446784421a7c22c834904ce23ec0648ded12c2139c5e68467114d0bae110845909220afc3318531090e122c03488fb0166139c2748691094a0ed40198b711e91032e11086a30d3e116476c85d10196124436682bf0cc63bfc2ac803f090e122c034888d0faa29cc17580b31ca6177453f85659582213a175c4e709d21a4425283b500660c2c0c4800f0532190c1c240cb84421a8c34f84590aca3bfc2fe82bd133a032c729834904ce01747428fe28197088434f86a30aca3bfc2fe82bd133a3b6406583c1111a1f543ca891d109e1d743fb8952819708843518459096e12fc2628a3d05d63894065499d89ce13a4348803303120a7c14c826b163d17f676c85fd111a1f4c3ea8c5514e6203c560880c8acb116412f82b90c8e26744fb8141001e0e0c51a818906f62dfc7038f0f0aca12da51ac18d0456331c4748b1f0d3927de15c825f11da310414c45fd9d9a17f24e3c7851281254e220877509f921f622c88bf1c2628e20c8c69d0166064407e8429097e28f46de41918066346c0c841c7838e090411746cd8922116468e8075058a1b3424882c510fa00fc3314221844236bc4a98c3d0d31254e6d7835112a6271c34a495386a23da243dcbd10b0a2f442968588844308842738699069221ea45cc49114d121ee11084e710f62d8c22c8695085212fc05586990bba0ccc0598d7d0cbe0af4590885311723bfa110c22112a6182c702869492a708847388dab0d3108860998220845b14b401f422195562ddc22c8b290c8e00b42ee822d1a3608841138a35161e1a6458f82671b5a24a414f800f06560a8c15e8b2116823b642e8895302ee321477f830104061f4c3e085fd1c261e1402989f7070e32525a0c39d1742196c7374b29805a17741168d1b044e28d43218cf2961f11642618b0f0cf631ac67b848c946b25cc06a899d0dae2a7c6ac8853109e28d440d4b219062200c41788351cf2205a46dc45f07c236f21edc4bf096e039c1ed4741818e0d34274802d005e236c55e845f04c212e455083a90e8118863108120963b22643184b17805a003c1378abc962b0f841c28b410719294e5298682957b2af417c4af9839a16dc2c14aa1962e2a84578c021162907260e482f695c30dd45fc4add806612b615e84ac86ab0d543fe4ac382ea0bc22ebc2611a2632642eb4a5d9a72219a206c3d50819254e4318871104a254c409497384de25ca51dcc3705f128be12481f103f60bc24dec8b3039e0714769800e914f099c47c88fb0a2603244538d2492b714440e68c730b0d229e1f28c5f12b510d621a867a8a7b14f4453853886ab1fe41aa87f48a7b14f40ff8538931701f40638ded04ba003a03ec02d005e01f24adc021066117f676c85fd10bd251e1a4869890d708ac2c44781848a06240da46378a2a36821bac37505ed18b631b862d044209223a4c26d18391d060ec82f48daf0af45704649897e370425c45338fee2d6c27d442d90be21743fa811f088210b225ac7f716b613f2256c267068a36d2255ca2f13e511f633e840d1c8510b627d895b140d0f2e1ea8e4286b707f40bd4191844206d20bac201066103e61998df2810319240358499010209c441c817508fa213c07c884b0a02064442684ad1db238c44298e331b4e1f4c3ea89b9087e10e43c28a730f2a0e3c4a08a211a9e1d7446b83cb025614ca0c8c47d0dae21ac4bf40f98c9201ac0ba808106b603e40cc4175907205d4426819110a626f40c8817501021d240cc435d82de3b0a0cccd2310a506460ba884d15be2154324806b01021d041ad884f1096163418f850704c20ae414581490a461e043c884ab11ae0ccc0dc8ae682eb2154040864900d605d4216884b096a1924035835d04c2251c320819916e505d60ba898b0a2e28ea0bac1910e8214640ba4a3b801e11843834a1b8d462ae24f5c7f715e117f640588631dc221722fdc349061512b6130831f0d3e19e433d8ad5115a2b740fb84ad1fa512ae4828cca88772f84344435d84c214640ea85fd1d3617ec01980c705ee10ec68941998a2e1904324806b001e06641a2835c833327ac70e82c30a2e098401984ab07be06647618e7f11323ea42c282df125106664f58033019219041ef84bf084638742a982c30a2e098450d84ad051a15d47d48631033223b250dc9eb006603241ef84bf084612ac70e855311323d8c31882df033235624f5c347011224a22fec5fd03a63a6a44ec89d006525fe18b897f00651b5e34f86d68e0f0c7c3838a1b001d1c1e4568d850b7e1c1a0bac1d50012098418f8ae712260bdc06088931fa63d7c0ba498b84c2251e06a856f001d249e2a686a31af9236e2748df891b3008400f85d68f2f007c0b888dc8e931534324806b0572198c24a854d05720e5c3a4851304c2) (ReplayFast.packedGroup 6 0x2f9460d8647180214b405f8631004a091c5ae864f0f7a247438f8fcd063620920e1c185009a31fc020805d08b2363c0d48185058e013425c823f192a121c5e1809d170a39a434e817d0bba27520b3c51502ce14ea0c2c05d08b2013425c80c71ca617fc7a1405d88b2013425b8041038601747808a9880bb013402e80b30386010422c84b70782363c1638185153101760e1804100ba116402684b70972031c01984291531070e0208459009a12e405584b7038602cc0e882c71e020ddc1fd869d06662f94323852d1e260c22121c923004a19f40fe853a83a32f440e841c3809a017422c84b9096e22cc06080c7193e3d040e1834905e2390c1e8803283870b9c467867c830b1774183405d80ba116402684b700622a740168cd7047d0176020805d0d5a116402684b700622a74016823f06961a6202ec03108b2013425b8a9d005a12e464b859b047e038c021834b137a2b9c03c809d005a00c47298d1b1b3101360208851009a01040d484e700ba13042228e13098a0fac70386010486061431885d3182d061627386010696070a02ec04100ba214209cc0bf04d501760268041035201741f58459049e0b1c67d8e8f073a0e7c27484e70066139c22281390b16174c29b80bf001e061407282630521061642986290c9e0a8c5ae8185048a06c209cc6010c62090c01280bf1c1604e400742c788b232542438f89092e01cc0348e0b0a79093e02e804d07d6010422c82c7070e33ec1278489092e212c5c28d3102923cfa163cd8f049f214c426884b0b2a0906314864a845f3744325405d88b208bc5de8e8f1a4a01741ce8637001d017627484e708b2017413086471c0e0dec28d814106963dfc15082b7163d0176060804d008206a41f584e909ce099c6dd80330d1a01742228241004901761cc8af100ba003a120c243055a18c43488175193108be0208459192a121c24b8e6b013a24c2070c247036e07fc318405d84da00cc0e78edf05e10136020804d0986388402684a71c26139c02e8edf01c1017627383b500ba01342528b7109d20bac019404d88b20174120822f0082093c298839d1d1e0b1c27484e70d5a0132163cb33001e236428a8138809b01340248e750065093e120845900ba32547c484e7049e003428a83e50c8e0ffc53c424f80ba32540208459090e125c03480731cd609047c4800f1c0e144c29e855d069e0b1a117c04110a2010402e82411a4e125c127839d08b208bc135cc1b001d08be020805d0482349c24b824f1d1e0e7c746868d0d2213a427380bf0066248c012867d03ea07ec117884f109a22540be88a0849f11646c78c9500e601a470582d68483017427484e7049e09042988bbd073a0e7c7478d2501820094007826d02ce00cc0e78edf0a2a14ec17885d702e9090602e824f1c0e116431b8c950082121c24b8069013601cc04e84e7076a13a41a5800f1c160e141ea853d0d5a00942ae869702da090468d81ae849f017459d804108b218dc1278bbd073a3c72127c459192a121c24b807300d209ac007405d89b20104127804108ce0172238cad518590cae51e8ce71d8a2cca02ec05d008211640e8cd8f10a220ac0e8881a80bb010426c805d049f130c195405d808230fc02e86431c0e11c41c3837b0a36073c17882fb049e214c7f6864b165e1ef2127cc3f00ba190c703847106f6146c0e782f10282347c0118e8f09d2139c636868d09463c0c127447180ba190c0208c3f08b2325424384971cd6027414d405d8082119c0208c3f08b2363c02e8ed910a2192c62887bc88cf0e1c428864b07971ef44a78eaa80bb139c1da804108b2191c64b859b00ba125c7a080731c0e0e1425983d5118e0092183ced90796192c43788751066208c220830715b50f2e3de87c30f2629cc53f85670a0627bc42f432b9db20cac4378c7910e90cae32587bd123a199c3df887086371ec441a42eb869611c4007426b924619f41e5847c844334a424341c7888a18c20e2c86910c2165443a41c39c26130425381c50486111458e82f48323055c4114189823a0d820aec2611df20c6c0f982f681db3ecc3fa87591015032e61b82a08083088434f88530082032c28880d508b2307c11080ed0d1a1f7400740ed8442116428880d5183e1a7c17585d10aad010622c80cb183e088434f82eb0d4606240c882a3057a196415c81770656057426c84e709d21a343b68fa51c2613043d080ed0c86145c68f800f091600cc02980410f72162c0e1881d0fd62f2440041c38f82223441689df10050576110869f0572116460f82bd02ee1a8c32c82a303120bac43e81c7070e3ccc5e8800b16461edc25f88db04a2177405580ed02ba3a044dc881c82bb077c2af83110cd61f4c3e687850e621ce413b8dbf0f62323419a81b90256070c61287190b161c0c6618cbb02b9071e43e845904421a7c175832b0d46122c7378bc301aa12fc2bc85730afe1a74101834f04990646065818908b2307c110869f05d61a8c0e386630322136427386910d1a26741da8b7308ce2f4423f87b7097a003c61b826b11d1119e19581770ebe003c13588e90532010464a8e1301da269c2c58c788323088435184590d3e032c1758189038e198c60f846703222dcc2fe8023003e112444083b30f56003c13580d511d215f404485791d6200ca0c8c2210d46116434f82eb0312)) (q (ReplayFast.packedGroup 6 0xac46458dcc847725a4731823a800f21340c285070c1e212c755858d1ae20e3c510850518f6001a127c60b1d4600ca11dc2b50475001e365825b04b223ac003423b82de3112003c25b04b21acc00387090eb627640de82d1047508be4b4825f008208bc45684c9098e19cc0b885290522010c571423b973e060a117c4291a7612da10fc60f012e02140208e530692099c2ee8e85043e206c41c884d13461f0c3e288bb0df23aa40be8d99054201fc4f387f105762404403421f863e2b9c49980c10192087c6e4813d044b07cc0ec41c782de0b0414541858476164c30b40dd84be021c0c24097808202044288085047e021404b824f038d025e04280dd047e025a102c5730e4d025e04b802d006202140208839109a213c4158e310c961f0c45d88a102fa0d3c0c582251035062e32587c31176291c3e386c914e61ef4397825305520fdc5af83af0315025e042824f012e0d2c0428e5c838f21344db884e812f0d2c0428317005a00c406e8e5304ce177468d8227012e0be46cc82fb0546193c3e187c714e61b24102802d006221344278f031f8e201c08e811b038d05b646e816d0049089612f821f05421184501421f84be0a6472482a0838f288453b8593169d062e21e8a6e81bb18044604097812e071c456408589d2139c01980410316021418b80dc8317021411280850082087c0c585110a32145c007834f09b20c5c035864b0f8a1dec3e386c90f8622ec3de872f129e00d4102882b109e212c5d3822f103639641b78807056e2f243f8422f84a60aa44e983f704f9062e10f822f010a062c02084d9062e01ac102864b0f8a1dec3e386c90f8622ec3de872f129e213c40d8ba705520bf412989d307ee250c0a4805704fa212c2dc8eb515a109f628083b0845f021418b882a83170d3c12f822f01aa15bc0c5800e844b18143508224845f3e0453240858082020404241a9907e2114117883c81bb34cc035408590a202140d4827d040a1364429864b0f7a1f1448e877b0cd613dc18980dc843f010441c41a980820c1c03588c9010a06a430084e70d420ab410f8cda860f214404283070613206c4d2881b0d82214a183c34b060e38d216ec843105220f440c8b7b10090216020808110a2021426c82dd109a213c32587bd0f86247445d88a102fa0c244b4869104be0a6415b89570fe10c26530885285d71fdc27b42dd80822e1441c884d109e245c425408580821364042895900d50b5e2208840833319ec2388676810b081426c834b05ae17743468199060e0b2c24c867b086a0bec7218851170a192c1f487bd0f861f144a7872f0f2622ec3bd881b109a151c4258545055232fc3038ba70da21c543a981c11c5615ac0428b2c85af0d2c17586970d5a0c1c16e826f12e634940dc83c105ad0b761a586970d5a0c1c17582dd11f10c1e45684a7118d0bae32284b1119a3ba216ec34b0d2e1ab459d804109fe190c70588510c961ef44a7884b10720b74721867105d611f420684b3119a003a175c37b07490b7633e858b0d610b5e32384ff10a2192c3de8793109a38c42b6426b83b23122127c6011d6109161a7818b04d20a8211fc6051d6103b6076885e844300bc1ef8dbc84133a1411041f982d234320e3c34b05c5025e4de8cb4810b105c1f6405d87e213d2026cac50cf90106020885100ba013402080850bf206a412281f9038e14442d88097015a1e5c5868a75166a22fa0fcc459005e09ac2628e1309822c241e184450c6207c40fd81f9113e093a0e3c245010a082402685f900ba08fc2628e131612071c1e1845900620f7c1ed800f0b0a2cfc0378ce5160109ae6a184b709720f6405d8b091f1909161228085041235ca0e3c085041201040d48033009a17e402e81c70d3908fe22c8d431e6608fa0e3c45918c2087c7998c7f098a130458481c6848b013402e808508ae214a110c10d0d390826026805d1a8107460b88bca838711645d740c58882079c42d85010f122f1c2a282090da20ebc36e408580ba070c04280410d5a36dc026408580ba02cc02684590986021460f80c48387013402e8da903860744301897e83a30104026805d1b52070c35683490d35070e26185c1168d021622c84c31dce350c799839f1d3a2b4202ec04110a2139c274864b006601043de891d129e116402684e709d207441f581c3070e0884429826b0bf206a4122805d05ae162c57f800f04ca01bc2448085092d0b5e6428cbb151220b2042c34f010a0612135c04d0442097c5914221809a07441f5805d1191070e02684e703a217e402081a9048a0fac27484591b1e070c1104245898a384c26084a5161211142c281f10c61088632583b50ebe116452f86290b162bfc0078459044232520e8c04113b5070e18b8032830b0adc14d405d862e381a026c04d00822142026c1c3009a0614059805d09860744122899704d50b1e123816b036d09ae70982dd0cd61e5c0b885150a260bec127ca3f001d091602e84c310a5074642983031c1e1f543eb864f14e61dec6bf82b3167a12d20e1c05d098623240c2c05d1c2606141a4804d04ce394c62f86010bfe10aa0c2c04100ba130c3568349009a1a6202ec1850082116402684b7038633ec5e88489092e0174532852f1e7d017602081850386116402684b717a22a7421083fb06ee3c0402e83eb035212e40558f970666) (ReplayFast.packedGroup 6 0xae4145828d00f622140108ad505ee25142ba857103aa15dc6c3800f068e2b7447c837d09d608ce224843083bb0b5c0508d850b720c7c130835d036a162c04386a50d3e019c44282f7128a06e4199823310e621b440a852b1a7207745d6423397c21a143ef87e30f2629cc69c823314b90b5e18f826103e70ae414641b581423614043831f036a248c2e68077040a32e432c8537091d06d60f980a11b0a0b5c0da80871b0a1a9421585d50812166c20c84350cae25da215c8930b7e01dc6b541b5810e1a943a1806704c20c7c32c86550516081400a81371b0e16fc0ec822303690b5e04380a11b0a1a9434f806704c20c7c57382f70666043415c828d040a33fc2df83ff08b212dc26c8647189613fc0be885517c228c421d41f38142361418f802305720812050c08700ce098418f866f087a38640508ac703e60ae414540a1814204dc0f9800f085603c416b828d0a26195c69e85388857003c03d8025051a337420386570f0d021e18f867b0856021c21ec4c3010110ae18f86790cf6102c1f8826100120b5c583802518b2010c68542d7803e03c466e4087863e19e433d840b07e2098470c81f7158e009405080f1026e3372033c261063e0b14684828b051a02040388067085607cc01280870cf2102c33d40878d3e2154130831f058a0a34038828b1a120204033842b03e6009409b800f0d3e2d5c16b80871b0e12b40ec851711261cfc1eb85810bba10f44a283330d1110f666f80dd019910ae130831f0855021e130831f058a0a3403380711a120204145868f06ba05a40b88923001e361428983fd11d2021c0668945194a0ccc643858085af0b1418f8d0901020eac34f8b570fca1dec3f0876504c20c7c162828d00a61a9427a846b05ad10d6130831f05160a343cc8d8700ee10ae5078ae68833098418f82c312263e54146820500de01dc2df8c59019a00b408681d915cd103e48286e519251036519897915510fc6130831f0cf219ec47a89230b9e039c7a681691731017602e846883df16e428881ee87db170c4fd43eb84be380202dc05b08d50f6e20382911e9a121426843d1878e17c42b341bf913203cc28b81be8787226407985170a7e06fe2038377037e0092183c45b073a123444c853e80772474487844d0cd6199c23481ed01be0fd436886bd003a1bbc3cf890f089a11a41fa8721072a0e242d6830700c200ec01c872b0ac6354a183c90f08d20fd45fb83070d5d000e00180391aa630d41dac4190799065611e84410022047c27e87770ef21c443a78a73032a0ef42a1885a8763007c26a43ad90aa001c1d5ce8710710ea651287f0874b00c412441218aa62432081cc5f1b660bca075c0eb020604820e4c26d03910e167ca802486df16846aa435f82e2009213fc14904fd0c6e0ab859f189d0c5e1d683af11150c1e1db82550b5a143c39540a991322bca053c25f057e01d42488d930cc6067c0d582990152029c31042dd8fb61b7a168c7b510d50ab6089827d89da001c2784019800e0062127ce8708d508ee0b08187036508d611a833517d508be03b82c5092238340544221927e13f2102c261051a345403b81ff004906c6232808083530c4411e8cab06bd062e2888c730a7e05c40b48def07fa00920afca8f168503f65c28520818b05f42a540a5814a210205fc1710a7501062ef8c5c800f01040408006814b277442240a19e9a3f4a04bc0c70c9102162e3863080ff17fc35640078082062c035818b000e021403f80970c0603f434a8c610d5a02843208b110c4e1e6a050c3df0c0601041108891097e0ea405f8b091bd5025e0428097000e01fc73881a880ff001c03f80a10a2216e458840a1810a025c003818b00fe0294301869d0666115c02080b30142192c3de87c30f8e253c3978a7311761b24415884f1096206c28082a917a6057c1fb86b10c260312052c60307be1a7434a8c6117ca00bc0528641040a224425f85850ce6293c6728290814b0f7c301802f0e1e162406a88ad19ca2bf44b740a19052192c3e386c90f7a1cbc199881905ba08bc05282a904a60bf40af8149057609e41b082310362014c08c829709260282052c81916321fba03fc007010a062c41580b30c961ef4397807f0a2202945688ba5103501fe0208839000e021422b884f012e192c3e286f90f8622ec01983510d3a1774425850119a615140be83ab04762f94150829900fe021c3f889e71036240415a88068477010422f8517162908be41488ef1031062e0038097010a062c1a480fd131600ca0d4c69d19661a620c5c007012e02141a4826701fa2c143918033115a0f6406384ba800f001c04b8085008206a40358e530692099c34c86ad0bfe00cc11780c71542062a117c26110ea21a40208097010a00cc3a080c7069a062c17c82fb063a06e409b81450cd61f544d0869d0f2a1ab430f85dd1a7223740e241a9800e34cc0208007012e0214729834904ce1a64356861f0bfe00cc3a080c70316003417c864915420c7409b813d028a112c46e8d9903520a8c32787bd121e11a41ca884a843f05bc2a0418b818e0d34179400790a2025c0428007109e333c4618e70800f010404b80850932183c10f80b310722134718882b0c96062c3de87c30f761f1c40d894f0f2629cc45d86c9030a2284127840f000e08bc34e83330476201c11e8a770146))) (q (q (ReplayFast.packedGroup 6 0x320a2d6cc73018216f42d640f18b7216c4064887101e221d22d6c4591c2612f41f084618af22602078c4d90f7d032663980c1019209741c580f309760f7c4af40c998e6030420485790b7a16e421a80c9001e2264078846115c115f663980c10b76344c1c58e66819310d477483df097e039c0648025079e003a2bcc26d1fed09fe33e854105f609fa2b1c4dd1fe513c6321829d028223a2254c073098a1222238c0751e7d10b624e849b01ae0db444d43ff87aa0c844558b8687ab19ec2668b0686570c9c58d42f5892201e4261802900e620ea137c4910cc1090e4b5827683ff198c03c8007171619820d1c0070f9e01e603c808082cf0b0c43f407980b2001c22c84c300f2059c2cd8c9709223e241e081a30cfa162c0ff89230b9e01dc2fe84d910aa2f847f987df0fca1e4c3bd8dd70a6507fe261845900f2059c64b8f89034619f41ff859b092201640ff8bc3048611c20ffc05902ce01e426181a30cfa116464b8f8907fe17540ff89e28347059c2cd84910986116403c8c971f122a7c32a80590ce208b42a0826f03463c4c14083d50c8e003c0a0856284df130c22c8f89178611c4562824398ee12a2116c0ef03fa0a24194416780f22a7c2618cfb1d1e00a424886550cb230dc00a822d073e09bc3388c6f01ca0ca412181fd03f6059c32181b711d109be2618e8f073a116433e8139124508b603c84c31d1e116402c8bd1071a0cac25b4079909a01e40dac059109d01e60da84c308b20164003822d092210b464b81c317863b8c63b84f10e0209bc03c8cf708e2007c17a863703b109be261800904dd11c603c8cf71d8910b611684910af2130c22c8059070e3a3c060847117a212dc26c8c29085908b626181b508b2121c0148e8f17860afc47c822d0cc515e6003885488e30e7c4918e4484df116400380c904de22cc63b8ee309e21c0455e442f9c762b1c2e78d068093099c1a489470d2e10bc742860b1c06089c62482f906460124066431b854a223c188831b0fa50d5640f882111e22072155c3550ffd09d613a86090fd509d615382af100106b63018e72834f110453e8614832f0f1c71c4059832e0164238883880b3065c41c81a7035a154c02c85790d4a2d820cbc6a5032e119402c81ad0aa6069c24a89550555065e0cb86a50afa01640d68553034e09d42bc45318cf22b142984275832e11943528ce10b920b1413a81ad0aa6097c5568e4b049214c420186330bfe36946dc80dc8afb251c15f826706920a6c0898e4c832f09d40cb8848872b12544aa4197832e0e54033885515521d842bbc905140220aa1cac1a71095065e0d680590aa6069c425839508d21d9c458880711fa206a02cc27500b20eaa0c9c809089a201202cc6a516c201620bfc6c3109901663528b7708e218e413a81ad0aa6069c4258849100e20ac3f8881b054a00440ab876b023e1ccc39a88b10d8a1be42928193032e02541c9817f047201642bb4579909620ac40d863f100d09d63528275010111c63528471135915de5d986d485570aac40d457198d21fc20d6ca2b0d4a15c432f81ad054616cc2c581a710962e1440385c9103619ec17d8d0502ae20ac4d88a9680a3014400745739036242c40345718d4a197432f81ad0b962b1c15f84948adb20dc129882681130224007456b85860a320d6c6a50cee19e407981ad178a00920d6c6a501e6008c26584030c5a10f455c8328834f1a942a685c3035a197c33b867901e607ec012840708062a9c0d3862c835b170c2a686a50cee06b4212456584460632098c50b0e5604c42a445639ab233e4476426584c609922abca651f0208fa274cb971671139e27384e88a97003428a8c0c8a871544508453d94c62ce2298c677171a19e2297c07107e30adc14643db87b619f20c5c3f10b72340c47a88e501e6062a05fc5cf017d14ae23186368a531a7c34c86971d0a143e217827c86bf0d7c145426584c209947828dee89db14442d88b9089d314442dc88f50cee03cc01281fd07861cb216ec2dd1775139e2df86771196101c0f744b38a5e1232258cad30852160a032c5110e9226045d0826f0ba100de0498095006e0192253c26105ed129632084a38b0610a42c3447d868a32c2238ce430d4a132c68244679552217a21ec081099e10f434f86a508ce0204267843d0d4a213a233cb5710aa24f4768445f88221d3221ec081099e28ac0408839087a212476887770dae1d94554884a887b13644a3843c88af208453587ea887b02045ab443b898a0202036c06d001d10d66a18f28849f1d94127883888570ae41cb816f0832097c04588e88833097c15c88e9005a04440c68d588813117c48a438b83aa0e2a19fc5f7067e1a121bec50917510b5e3338878817702ec25e42ab8fe2201c41c82ab109502867098a9a810f2e0c420407b958e11ec5a4406f8812121a033c067010e1a7c0da806f01420ccc16b406f836a01ec0048261063e01bc20c837506fa144447c800906ba063402588ec88330c7c130807b008607ca1bec261063e0bdc5cc801f004607dc2688d8485af21545ab81dd875224d43b9406f80f6021c130831f08ba01bc51f828d02e219645638488836b01ec00580090102116421e88b31a4a068c3838bbc814301ec0048261063e24cc0218a8b19b901ee04386a50d3e019c130831f014236140da808103ba) (ReplayFast.packedGroup 6 0x317a017c02f0af2116408a8113179a02ec1c6402f88b215e40178097022a2f341c683e50042031c17c8263027a2c2c22c80c71d1e123408981150e820a1c14f474188b2031c7478487091a044c08a8d97013a0a7a396c87513c2218205dc0c705e6317c1ec825d01760092353c63708c2098a2d3c5130a2a1c1207cc29d053605f407c45a58bd2284a20bc1d50d4d05965f2816502d60adc69788e8861f1c8448e8a610cce19ac24e849b0b4e169406c8371082e00743964189861e0622273cb930aa2139a399c85f00b2218a2e3c8611a5a21a21a8c29d0b8e0a62061c8ed1ab20d4404540b9869a0bc40e682f301722ba406185170216224c3a08743158e20e457486470c961ef4487844b08d6014c399828d05420ad465447338e66206c4e087f08e8702e441d4741869a0bcc05c88930cf21a7c428473f83aa073406180b907ae009239ac02f0c4d1cce150829b057632a2396c75b0799117622e848c8e4f003c01247239b260584052471d802e08ba38cc26113c6356409a818d0062088c31340bf95a202fc2dc8539171e0fec7838ac71e251c562a883ea8387136477a81c28e2321042cf883c8e1f14447b04475873a11d479e470996463ae2383c2bd07d60202382cef305ed1c067748f19177a12f221cc43909b613d2366c557064a360a362c4df145106fe244848b037e0e8a361c5b911ea22f433b83c313511abe3218251116d1a96470867681773ba407980ef01760f84028469b80d2122a348c00d0a3218ca0afc1fd1885049e22c8511024e057c79e44b18a222b442dc87550a7212c42c3468d899a2b1c1908267039a2c8c3138a2305ee129428c8043091519b66bd89c70fa5121603a84848127047c15780928c9301a4244462991f2099c59180a503aa18cc25286288c7f043400446338b06161c21483e28c532bc4313c95f05e118863bd8a6a8c3b1a7c32e45a3857e0bd2117c2c5045d15be71e884e886b099c2b7845911f2307c21a8ef3017a12f463b803319ea2a0a29bc05305f607ca081cbc30205121618381711256122c146839d1ca10c1e1478307052507ce12f81f2860f190c1838e50864f0c9c192cac7064a1212193c5570c3a248c03b8327091a14dc1ce85a28c3b188430e892f08bb145422e46218aae123430ec39f1e2512162668ac7124605c424282910c863944259c39d0a7d12165638171099a248c242861c87b710bc13084b3158e130c337817107b60a4430ec53f0dc61172259c2610aae361449185cd00ee3be425986468c2f038c2ea44478bd2111a309c04f13e9165666188068ae7213442985950ae5182e2c78bac89cf062c273441f8bfe107a304c491057e198c2a98017045e206c7fd884b18ca201a2a2c315124108562a482150a89181e15b8c708c0b33043354601845e029c00b45ed85f632422ebc08108b21922117c075092208bc08245d58baa042c00445d5999a042c00543f389ea13dc1f988a28ba3179c3088a150e3900f601e88588b9f25b42fa8cac8b9717d447f44e589ca35722e4c2b904be0a6447681111bbd171e088808a8b7b2c9c75c459b892235a21b7c4410da629bc30e85ed0dba0dba1f5c3eb0e7a0e5c22ec5131d7102a61ea80a91a050bd624886628053124422e807905ea130c2cd80291f4a224c116803f15a22f422d6c6cd01010ede26e81d6811f054404783b68b4739441484027889a127424d8003016a009c1e6455795de05a4052432d9d6e0cb2297c5a3061a056462645298bda39ea01dc90f007632da047c6390c7a023a286c0a50c8d0126003804889df016429441a9854a06a2104c10f041112a6281891688fb39446e54019834600621e8c50707a1098e0618b1681e3098c078445d88b212a20b3c26302cd0bbe12f852e819b0bbc2bc40bd84ce11f2052c45b0149003e05e800e8187030c007406980d2003a027c04f001d011e023800e814b117400740438086003a025c04b001d00d601a800e8017002c066400980120332045c0090115021e414808701490656157819485a30b44252442b8f66219a1a7c163002a06ba168c5b910a508fe018802d04fa08fa069c58b0b6216e463980d300d604e441c884f07560b4442986670fa61f543b28a731092137c26d83910da627b2168c2410cce214a120cde1109d04e609c8d95014216e42d8858b109e214c40d87f1088219b20ebc68316723bb2064c0c9176d051e7448838827316e42d8858b10a6213c4038667047a2b644f640a184be0282078c169028d03563e4850c8143144405086470d7e16f42dd82b91756343c1cb841911d2012c215800f0e0a0e0406a834f05a2155a06ac1d70066180c2c440a184be0282064c4dd0fe502862dc85b105722eac55f406b8b7a032403580d50142020206ac5b9126d0286288845901421f24277406b800e16e42d880c900d603542c5824081ab03c443c406b8b6203242de851100d621bc04084590142306c06a800e80d704e4064806a827303242de8c730b16384c050800710aa179409c857d984e1f8a09cc4590d06136409c89ae89df13bc00740f18c961eec4828c14814311641f0839d0141032606485ad010103262d880c909b2162c078857d10de199c3e68905000e24ec43b457d81e215f406485c714b21364003858b1f5e261c34345c798e6030419985c705f6259a2e3c0f10b16)) (q (ReplayFast.packedGroup 6 0x15440ad851101a6315c29c881b070e260c3e98765156611d40a3415b807e00445ab86a31a4504b628880d30a75024e0c7803f109200445ab86a30a02024c427881b0b3e223c18887d30faa1f340ed8785145a29cc65d89410826054426f86e111122ecc09686b90a9104b61b586b304ae1b2a049c03f00222d5c3518093029219b442740b385f60c040f9882b0692258430b8928812709c428e818f007e21240088b570d46199426c884f09be136c3cd859f0cda1f543e68a730e721694370870313c63d2c17d80ef0126056c096812b0166177467840b39ca61a74415833305a9024e33281df1a9e3274197403f807e20ac04980b3109a001c05b80e18102116423640b38126201c0038855007e20ac19c830109b202cc04085a30bde2ed43f087df145a247460289e11036212c15c825f072e23a420c8ddf09562f54051803509c60c5a049c081057a004433280070d52154c42a803f10560ce418084d908b2363400a87810126307c11a86430a22145c79980e110360b1c5bf8eb9065e3372070c5531b1a0054003885504e21b042fe87df0b6e091c34281b70bba339407083f90b0908d660f882b000e215426c86471e7a097c20483e1103602ac59f85dd1739024e2a9800710aa21345da87df123a30144f0881b0e0e212a01fc00710aa004433286a909b202040178459046a213413388f9007e187c2d1847b0126271415e8add02820a6c2148333097e252477987cd0a2615c2049c4d90022199400386a9010208d401f861f0b4611ec22c88f9012613c223dc08108b200bc61b8ddf097e10a42eb403f8102116447c80110cca001c3548235005e11ec2b986550cae189401f854d091613c43048b528ae7004433280070d52020411a847b0b461654049c2a30572206c1888807109a001c42a80930ae6047c3f845958102168c0088665000e1aa442a823508f6116447c86630b2a0504134459584ce116426c8595135e12fc45f83fd0902317c0ae86218666206c4c189490f9916561338c3711d111ee040845911f2099c426802f000e215426c8553057a363456e801508f630dc14d833305c20bb44a485a70f9a15c64e1884a88f7116425f88bf0842038211ac459005e13646d48e1d0e9216dc0e68dcf019b161477983df017a00ca008c4d9019a004442688d316ae08d441586e3010108d6008884d019a08d426c88d31afa378a008c47b100e157c11a8d7d0ae22ddc32e827510360c44008800710aa024c5fe811f0ae7116400384d9016e1d2c415833304ce191c31b81278a263bcc79a409390963fec6324011846a35f426c8b57128e20ac42485710cba11ec5bb8275100e1b0437a84df09b6049c5fe83350022024a2b8c2351afa13640408b571092251c7e687d30eca2da440d8571107111ee55880cc824f30443f840cd846a03345578806819b033411a8d7d109e331440d40cd909a0334332812716ae1f3c0358080824f213426c835080d701ac09340cd819a08d423d80810cba197c151884f17fa047c6be82bd1036201c11e874688f713644a38b56819b162c11a84d9109e163c2cf884d10960334288853b0a7211ec5ab8695171e180c569447b824e0202066c4d9109a212c0668b570d321a541a686030e4503360668080846b136411a8b5708f6213c2b9858b0b1e167c426884b010202cc066c459019a26022b9c84f10aa2d5c33280810f9e1794427855113de16543d6881b0c4212143f8447b846a21545ab84d90aa615340598081100e212c371884d1ff631943c5881a846b199426c80071092137c26d847b10561c142a9854d11a6201c00b884b16263fec2b989bb0fa61f6441c86f70d9208bc3f88011046a024e37980928e0b11ec41584d9109e110450b87a10b3e212c2a887048f4330bc64247059056201c1a8856f1cc22132371c02f08b236a43a48e1d0b6e07346e780cd0b0a1c141fc8de888f713644a341c98dc6014c320847b0a7e19f40a482fb13f103462658ac70986390c06881c88397132c56384c303961a423cfc2bb1a5e0a7236cc6d90e511e6e429884b1af6213a379c6f30dc1107e1898d63123d04ce35182cb0266107a29bc5370cd5004e00986cf0dc11e6606e80328f2f215c27e44e78eaa371a0d9c16f0aa20b0c0d981b7043a33a44f1441f905627c420f869482670d240998dbb0226043c39b4351928e234c6d7869506a21a62157c8f309cd00c6018802d04f902562318b268127047c15780931cbe02523c4c1bd0376065a1a9c4d909762d5a1a8cd9f06a509a613483508f0f28ec49447799d7210646ef476d84c20754286448589220b14242476b8bba179444b885486a72cac1a941a7834e2ff23afc7a913dd1d762658ac70ce62f123acc57d15d51d3e052848c80f701ec05243b180460ec2303c25f0c0d032e1a480cb12c11d3675c8488890b01d42428c2b01491d0e50487f085c73dbc1714741873a15e2391c27d00663d1434c46e3891e122c56386e301491c063228722888b01d4160816f060d0e963168425074a111203ec39f00f90fae2a782b507d50e362888b8f0a7d08b6116853e8237046c36942879de61c0205dc5130a2a301a04bc267012e00ca03ec5c50a8100be05d802f08b201f41f08517071a384c0e68f55040231f205dc02f001a031c0168267012f0d1c55e402f818e00bc45f8579068e) (q (ReplayFast.packedGroup 6 0x1e7419e833b17fe00aa2dbcd8718910106220804088bb097c14e8d7711d10dae5a8826115ae16c423d8581089e25120c1c5191b0104be28082a91c2e06c40ac82570d0234c4359836b12c500160c1812f000a27621c2c4f71df6358433342ef84be31bc177838486bf0adc12f8c6f05de0d7a163c641064a0e7c22e40bb8a2a02ec69782b7058d169e13082b706920bbc4b085d50535169675c851714c9165603a8efc8ae719f417d8c308967144c259457198be2af456480311d6115261a486a1199e0ab434b453b8cfa25ec0e68ac6861f17e4350830f0d2d14de12b86b681a3133406844f381222c9a255ccc90a7512760728008886f10dc2f3861488f7344c1cf853f02d20a243a742c980d23ae41644475856e24cc4428cb888df099c31380d381a60be2236cee50c65113e0e981cd0e7e00cc1e98b810e4d0e360528925071910ee029853f070e266a216c5010b9e0cb2214c2f105f20c8c2ea441b84ce089c11580bd05e2034c15043c581a60bc21aecba706b90c0e5b38cce855b0d2413385ff0a1e0ab40878302803709b400d415f9786057c17b43918b0e160c59584291a3507ce02281f2871b02943a643898e821aba1aecb4f09f50d5e1cf86cc8697376c18dcb3111850c3e1a6834b006617fc2d988c3084e161416f8678860734446a582a085a71bec06b427f817639fa127c44109d1090e0b789cb1b2105ce28a86430eaa05cc2d383b083c71234029827e836334d40f1878280032ce40d88001109106c67f981b103db02043048491057e07fa0d8c6830bde0c443fb8a4c8003215418880031ade000405ac11d1499000620486eb13061f5c3bd87d30e620c4405a800104aa09e45128062816b260c3e686e50d0e0cf41b9831108121b8437d8bb3093a035c05a4153820612240a9848a816b328412b80b482a7101c26a80e711690336133802f08b21d2470e8435164610ec0668e12829707545748af10d2104c640d884b0636201a06cc16918563434029846e816718fc17b40038006119424a80b28007056c06c8153000604c40a5884a8263292c519400382b603640038849089a11940d8884f14661ddc3ba8a2d049e2474333830f03da04c400141b182660c0a0a9c15b01b2001c424844d15521d843b286e50fa612746bd884f026620ac33582d3143d052e15f884f0d462f5a059c15301b2052c0ad800710920bec0d880b31f963b344b080ab186a1b9442787cd1af502ce00380b2836303640ad800710921134121877503610c0e180882a84870bec0038849123a1c84333849b093a162c1e080ab12c23f2c181897713c614d41c641b182b63b420a9c14b02b60904335414b81b204cc06c86a312aa3f2c415815b000e21246fd8b6d04ea052c5f88a4c8297094c226898306221d8c4b287d30f9a090c3f480570eca1b940a9814b072210b423440d988da183c42a81b11092036415c835d04e213741c486870d060dcc27285dd08361dd427b841506ae1b8433586ed0789106e26e844d123a1c8422786671626126c27f8d4c86bb0ae4226854d0db609c426e8c0310561a1c1b984e506660d7417d866b0fae0f143bd86e9082a1b721aec26706ba1c621e2c44d0fa61f343eb87650dca1dec235849d144a2e9c01c806081b321540d8884909ba300c226846d01b2106c26e8c031056183c1c482670d0e1a0c19985dd1b862d442d88a410a2226042c18883009e074c025873681b306c44248475103a0f1466c8c8f18ea1ad442a84dd08f6036423ec5f508110f161e287d288eb21540d8884909ba300c23a447b90aa137406c868288eb1374226841b93060c443e68a53120a1b941b984e50936127420d88890df6035c4b2446d88ca056c0408849075611f4236847b0fbe11d448e872104ce19ac2f6849c88f7056c23d885488fb21540ad83331dd63b5a23ac7df123a119404083ab08ea20ac78680b70a2215444c7447582b6215423a847b9276213a23ac46501021f843ef824f123a14da236c6650f9d035e01c80d701690fbe2b78a511625036642a87df123a2c4c2af866b0cce07b43f2877b0e42113426e849b093a0fbc06c846d14663402236c7e1078b1d9455443898fbe1f943bd84f7023e00ea001c44d121e2474390839108d219ac530838901be1b5436886b70ea6000a092c7f10efa201a074c0e9024906ee3c886cb0ace15a412c83c9078a06ec44d44178fbe1c843f0876508d6035c24e440989ca0dcc4444377830e105a1b1caa91089033658481cd01990b562e4847c858f1cf447441078c82097c00389e3051e03bc1148107065e343c30181f51b36161a11ac34916a107ce43a886910de141c2ef88d48353144c1bb8538824f190c093415b807e2d5c0ad87d31306206c059866a82b7024c4038011007e2d5c351884f047a056c2ee81a910360c4415289830faa1f6453986c903b70b3430d41a9802200fc5ab86a3109e024c0ad85dd100e02cc5dd8ad90cd5056e01f8b5700221a8c4278093100e136434e83330352206c0598011007e2d5c351884f0126201c0ad84d90d3a0ccc0d4881b03b61d9472d89390fe2121441c8e531d120e1c0508c6683b700fc5ab8093100e0044351884f047a1364425831b0b3e206c33387d50fb229cc3648a21151a177434e833309e602cc1b141478e2e2222069c0e50ba9024e01f80931096) (ReplayFast.packedGroup 6 0x6c133850d10aa03c4265866f1a3e1a32078c29d04ce2c8c256850d09fe029402c8489090e01b47d4883b0c6a271419982df02fa3b5c43d87e10bba1e32076c00110a6003c00d829d014a019c02c885504ce05dc2ac85a304ea04e459180f1158e12240298bc300da3ea405e883b0c6a0bec1998ed70fc21f943f387310ef61b2422b80ed144e201a09cc29d04ce143405280f98a360dec04b848681e30c842e081cd04060b8c126401b8002214c02c8267053a003c052898110aa2d5c00d8ff3057a12b46ca85510fc21f9400a8a2d0ef6092c5ee853280370004429829d04ce003c02c80a5130215bc42a8b5701e1003e000885300b20a74133800f003623143c7813901f20754168841b12e103e642980590ade03e209cc2bd1b2a09a207cc05910aa03c67f987e314e602ce4278bbb100d006e00782670002214c02c884910aa006c15e8b57053203c44af884f0fbe1c840598c1f03aa112c52282188167214c2e48089933e212a00dc85510921374007800110a6019c42a884900b203c4044835b003603e4059880f10161794406858d0eb1006e28c801a81131f8c53987df0f260a7413380d100ce19f404485c10a3205ec00d40f984ce0c8c17085d5054103c63178ff28167003c000885300ce02cc28c838b06b6006a059c00110a6019c02c885504ce3fcc3ef87e30fce1e4c53986c901120bec19180b305f20ccc1aa82a517cd02ce0dd829c81132e1414e826701a2016433e8ad50165003e000885300b2212442a829d04ce05f40a0813d030e191c225878f001e022431783910fbe1f8c2c588ab0e4229cc574838b052e0a5405584a1078216242ee80f91f6a1cca044c17f10a9003e000829d04ce214c0a0864709d604f409a80d1001a016471d800f1c8e134c1d986710b9a189c22483e70861010e1fe87d0801f0a7413381390a2214340ea83908003199442a80011d7e000442a8849053a003c30484dd10aa3fec52b87df0eea1a0c56582eb19462152007c0010cca0a741338b2301e2003c314851900862bc40448bd1080213ac1d9815f05e20bcc0e98ccd0c69057e1a3834502bd0226021829d01e2199400786290a3219041338b2301121a6c243815308060ff41a3834509d60ecc0af40898cca03c40218af1053a003c31485190c82099c5918001092213ac1d98015011212345e18103017a0bdc1a380330afe15ec1884089853a124401182671646100c1fe8481011201440bc82bd0cb61964316417984ce23a414d8ab10aa605e417686230b09022661b8089017a057e70e898480870a740788665001e18a428c864104ce21540ad82050fa2010c248801502be123426a80e701e60bcc19981dc82bf0a741338b2300da3ea401288e9039a091c2a9815f036d010e14e87d104ce2c8c15e865b0cb210941d281fb0762073417b80430919081614e8267164600041d1400f8b162c2433387cd120a0a741338b2310aa056c31786870a1a003c199857505f103c6000829d0572086c07885b51a26081210dc29d04ce2c8c32085190b7a2dcc2b584eb0766344c10d808915ba38741e98311888610c210dc26712520b8402840f1853a099c323876d094a257c23789288003199414e8267000204e428886290a1a03c40b484ec8003199414e80010d521b5c42a884909ba19943548b771fe61f943bd84b510aa212426e8ff30fc629cc403860b109d000642a884909ba0a7410d83eb1036260c18887cd149a24144a483590001086e42a884909ba0a742a685a304ce10f415c8397014a23a43bc8c37051a0c7468985d3073e1234201852b0d061a1c2ee83330c621e1c10d8abc8a571f94258c77b075110f642a884909ba0a742a685a304ea206c52a800088531fc442588071792213a078c29d04ce04e43b6850d072203c220dc41b0c190a761c1829d036a0204024838190aa2d5c51b429d853a0e042eb80590102212444b852a870302042588381053a016421e8267083606342eb82a1152a10a415f857b092a191c30e804b1656377a2ebc059010221241a4852b96ae103220dc345083512c62318c1e881b213c425840d10710e0602c829d087a156210cc4a511560bda0c0c18104310a76033843d0102099c29582af0962260428885b90cae32a414e804b07020de40f7459b864233a40bc443d870610f42be808110aa2d5c02c8b948afb1a7c35280488707214c1bfc003107106ee5c2807900922d5c02c88551fe61f7c3c987e314e6025c1338067046606ec05982fb0fce1b242b781b9027a0b7c14c82a3057a0afc07689eb11ae06d2059c0590ade01e4133867d0b1602cc0dc856914fd02ce05982f08467003422d850d06f6121c2cd848c812f01e40248b5700b221542be8ff30fbe1e4c27584d30ade099c33984cd09960344286851b06fe0e0c2eb83750466025a2ebc00b0e6a06e44278ef7109915f603c82670afa2b1c26680d10642143433c851b03ee0bdc39a800a8afb01e40248b5700b221547f986770b1615f40da404980b21a7c02445c980b2213c02c857d09322d5c7f988548afb15bc2be41bb8a3614320abc61903761e8a031c64f0c1e05640a881570f762dbc3e386c90f7624143de872f089a2ecc22984550e4a1acc35d86ef0b9220dc17e820b04f2047c08e80628b93137423ec47d0d0516be1548c8086772ec42d78189023a))))) (q (q (q (ReplayFast.packedGroup 6 0x56c1d440a1808601c442988550002056c0508f7a8153213c40381950fe101c602180791092032434f80a900b20c9c03840c98152097c15c80591afa156429385570c8d02a602180590ade01e41ca80590d3e032442a4071808615bc15c8b850002215426e81d70fc228b42a3817d11da3564088808b0199010e021807101520164024885281530ae4000804300e203840548cd50d3e214c00188a50fde21042208a4881c3097c15c804300e214446fa86bf08ba10644c08ddf009502a6040884910aa1374000883903ae1f843f287650ef628cc23340498006000441587130fae1dec3f7811f02b613da021c04300920164054869f00022154161871504be2c8c07081d7115e06d2070c4d916aa1e3c79985bd192d029e0eb87e50ef61d0a024c04300e2016412f80490aae2602024c2b90ab22dcc066866308ee09a409a89908087010c0388001014e012407082b9124e2dcc06680c3026a041a070c04912aa2ff44278195100d0126429815b0002150c50d8048814f010c053854315721f3a021c0011056214c021885502b62d6400080d9967220aa053c855000220ac03880e110922804050c85302b614aa021c2b90d46029c06c80010cc6010c2ac816b02c20294050848b09122f4420385db1e49028614187088087001c00080a10a2205a429a8b8f014a010c24340d98d46195406c80a10a2205a40b8853904ca035206cc85302b6000412088a4814f214c351800100e2029c32a815b025a012602488a4814f000405389e300ee001c000822905020cbc5918d0f03ea1a4475c40a7860e0a3c149864501b101c600082c500e2029c11782f5092201d4242826f0d3e005c0d581670526029406cc229037d029e03883830d3e0b1400382af00b233b400080d9014e225c06e81ac81b31a7c1a840a7806204543498033084e0bbc01185bf1bd5025608e811a80e30004415885500e21214040884909ba03e403885110142101442a8485000220ac02c884f012a17940784095800220ac42a8071090a14440508405010201644278095109213740eb87df0e421f843b282c501b2126c1e08ef106bd0256036819280e301c442a85ad10921374000882b014e025402c80f8812b215426e840c80e32154162800101c22d5c081871d00e22dcc04a88930c8232a420c8d791ab1040e000882b01f3300c4294071803e01c419540c990921374000882b0d061f943bd853d019103c642082dd100903b62b487890acd033612f87710ef223a2061c8ed01860b5204bcc0b16710046403881b0fe2047c0088195109d0046000882b00b21a8c4298011136501be000853080db179416e403f826e0892017c14703810066426884f10961d0c2c6875e801f102c03740098b02220c1eb87cb00490006133829d0002001c22c8009086a260426180cd0f9d0026000829d04ce01e400c82b9057e003c081800918be384c1094009800201e44298267053a1164323802f00320afc15c800f0206056c003800910aa30dc15081411de60dec0c6848b043a08ac32c865b08660fba007c001005e0ccc007402f80320ae4000807910a6099c14e84590c8e001c42a86210a2614547798abd0062049a00cc29d0002099c22c86470012006428a851309e207fc7d4802f0cbe00fc23f8286807f0004133829d08b2191c28a85131de6002403c8007091a13042628e1302ba1aa42e98aa706d205ca017c00700f2214c0ad88550a9a213457d884e80330024000807910a6099c14e84590c8e00bc278803f06662a540a0851b1bbe168c3048018807f0004007c07910a6001c42a89490f9a2c4a004c00100f2214c0038855053a0024199800f0b4600fc4a487730751003e2a885530031002625682bd000201e44298267053a1164323830b05362af47798513034607b461b400184ce00041a48009057a12b42fd829b001e2af42ea8067803e0394135400f801e214c000834904ce002415e829b053a17ec5918ccd1a5e056c4b082fb0cd6012625887d6801f0004007829c8013000414e8009001f1a7c1ff80488013002400780010692099c1d8806701e6025c6ac89290baa2bb2033c34904ce31244b080e70baa15941504009801e00040998349053a099c06883b100ce01b404b89610412039c004409781e60cc2036c0010692099c6ac801b1251019e574851903aa237a007c0010692099c2be8067001e08d4574825d03aa06b40728e99125205d40a5400f853a00041338067164615f41a480a50a1a003c4c08b730206123411f8d1f031a2bc4065406780020d2414e826700ce143403680a5012e333461b837b1cd5025e2b882f880db000414e82670a1a02942be834912520a6c15f810302a6123432c837b128e1a5c131850e80cf0004099834904ce019c1508245027e1cdc07282090011019e00081330692099c00d8d99057e022c74281131ca5006e09e80d3027d003e05284910c91000600d800f0002214c02c8855053a099c076849116ae025c0338ac7160a0ccc2958ed680cf0a74000885304ce003c00d8097164614340528067107619f4036852d0919019e14e80ed0002214c007801b012e0ffc32a8659092200545ab80590852019c02c84ad0b35025e14e82670a1a019c02c851b012e08cc1918ec481db006c0008853053a099c007850d014a03e414e80ed057a19840008853001e) (ReplayFast.packedGroup 6 0xd24000802d001200a42fc85b1030614442c0844f008a02b429f854f002e04244a282851a260c7414483fd020a0dac2494045805a17e42d885110b02001c56984271ca5002600085f90b6200b40c1851115f20114052849700121182022c5f90a2216c42c0802d061e00a40c1844f03a6001c26780450d3a0d3416f82e90066048c4c083dd07a6011c07a846c808b001c33f83ad00de14442fc85b10b020f0442484d9093626543b7402d8bf214442d8858107f201bc0148a871d1500a62d8870e803701641a48267000e006c016806d0542091411182f105f2184c072800a80370004133834900f20bcc17d8029000e011403881450c8e01540dc801b00b201fc43a8861038a204403386690bba1f4c72987850b8e3e040c8407f84ce001c1a48029008a01c40a286470122118a03cc267000e0d240148045003636641518071028a191c02a81b9026e016408585d501ce33ac01080e31df201e47298cfd08c602642478387012200047524079800201642ee85ff1db201e40f9887480f32e1432687bd0f2615a4406885d1416207a02ac07900aa258203cc34906160aec67e8e530bba0a8c133800700e206e402c82fb00ce214c7fd891e80cf000443a88691c5a218202ac00106920c2c15d8cfd128e394c1338007003601c40a28137021601fc6754045957a01e41e2402980b20d241338007054201540c38abd005208243098067001500a6133834900b20a6c15a82a1030e01140d081a500523444156808b04f901162ec8b03158500a6000826706920a6c15d82b5054601641658e530bba17fc01980f700523fec33387d3129619340228086805300a443140878002001c424867f10ea21a443081c50ff619a4716811f0faa18143ca820f07a20d0a02ac00104ce0d2414d82a3054205f402c8007031a2e1409e813f00aa0be417d810f1ca61774043886911ce1cb2043cb8512590166036826706920a8402c813f1892088c58181d90046007c0f8809305360a8c043409384ce0d24150818d034a05b432085130d4e00cc2ff8e530117108c318405984ce0d2403682a100b204f411182e71579016602c8267069201b414d82a30542021e0be80110bba00044288d3f0c9d0166133834905f2039403688530ba6021c13383490542022c0c6822b00b1022e133834905f20a840038515026a015408784aa810f000407285d305f6099c1a4829b0542001c15a81a50576061c0cd8541070e021c052849702a5021e33f83ad0cd61f4c3b28fda80db0d24133800700da034c178406d80da0d24133800700f2089c02c40818a260de429f4079957a076400f85d480db0d24133800700e2073c03640719d320152036c85300da394c13380070692006c6cc82a300de193c3de891d109a19ac53082fb109e25842ff810b006501be000885080db000413380070692006c6cc811301160adc428806b939a206a02cc0311ca50156178849d05f1012600086ac8087067c784400d84ce00341a68a6501ba0de429f816f1952366414280ca805300042ee887505360a84151841c8033160c2278580802300047e24003863e0f6a000c0111072000c42980110102010c427800110560eac01482530882287c425801900da1b5a00cc00110560bf4001885310920eac1298043003202dc403869f047a0a94157806f0f2e24442b7884d0b16047402b850702ad00a600c881a8023006440d8043109e000441580110086012445c8d9500aa2154354802910922d5459c87e10fc628b453985e51526212c5ce85cb178e02c4057836e80ab00440248d9511720004415869f10a6056c60287750f4a212c280859f137227b421b83930882025427c4049800220ac1298011057a010c00a805900921b5c03587f10e862a4c42582a705fa047c3bb87750efe1cc4516891d0d92015413b879b16320fdc1b3814902a20ccc19a8231035e1dac18b80c480d7004415e86d70cc2010c26c884b06a2267c054405980860064000885500e2016442480790986116403581c3014d01660008855008613740534049800220ac34f885302b60c12008c01109222ddc024869f10a600640008fcb1056010c42782bf0e261f6436481291036201c098823d054a0d9c650811900a63a5a008c04300320004415881b100e213c3a2801110a9010e02c804300e3215400c885302b6206c00080971055012600c80011d79010e02186a30092124455880190021012635180431522154c00c8b770021010e02c83828033006402c885300920dfa00cc049010200644278043131220e4001885300db1a7c1c040438092010c000807100da214c001808680db012404083ab0032213c41c844100e2156442480430ade00044158807109a02cc11e806d0a0e1e9c3d287ad0f5e21541af87650f261dec27783e908d61b1421c84fd0666036c07685930da21b740de818080e31544024884f008620e442684a91095012600c82c50c0100660388043000220ac02488550126006402c812110a612541f58ffb040d0066021804910aa01c4049856f003201c400a81b28127024c5aa807910a5012603882c30086286c061885302b6012438a8ed914ae1dd43d28a251d75030e021807114360b0c34f8661092a2bcc2c580a98ade069c42740a1800e2122038c07110a602a4050892700920ae406680c3026a278c17d891b0eea)) (q (ReplayFast.packedGroup 6 0x19940388bc3090e0e1c13382f305f6390c1f4884b170a206c292852102b2060413c85610c7a126a014c079017e253409d8e4301ca1224246807117a2051c6d18401014e0b8417280c701ee00c42878193145e00a4318419385760c2a072c0bf0276390c1f480791a0a003c33280e5070e2f4405384d902f32e14714864f0f8e1b243e2877b0f7624143de894f109614944a8852103d63714503818081cb0394714864f0f8622ec3dd84871cd602744a48333053e05f40bf884b0d02334a072c0711786051c24340bf8182051c246848700e601c203cc00f10aa02fc03c80ed00de38a43b483b680f302fc0438855001e05e41ea8677112603bc072848d17a20d4c0c98079049e20aa0c9c8551c52067a0bcc00f033102fe0438855001e05e40378e290c9e064c3dd80ed158e2264482891903ee02fa0c9c08707fe21540078e290c9e1eec4828563001e021c1ff807b09b2064a0d0c64f0f7624144158adf0dbd067e32687bb120a075a0cdc3fb1c85064e42a8be11c5225420bac0ef01ca12345e8810281d72f4468f858680f703340ba4077819a03bc0728147091900be01788d6801f003c037807b18de132c03b80eb00ea194c3de894f08e20524048884b14ca123427f8ae482ef0ad40c940eb80f605dc73e8c6f099601dc037800f00e20e3427980eb070e0244049417780f60c7c17d806f001e193c0bb8ecb10a905de3e386c913fa1fc2091c0cd024612220a3c103177a03e209dc147129a19f2092c17710a9048e06681270246121a03dc607024a04ec0cd8ac70b820c9403d84cb00e2122c68f8bd11eaa2e3c4f2419b824a04ec56385c1039601ec2d241258c0e04ec192819b1cfa2b1c04482db024a213a0cdc607033506765d188a309ed066e09d80ed001e01bc0c8c6530f8a1dec1d4815d89ba215209dc67d00de024412f86470a5a024a075c3cb0ca502ee3dd890509ba3dea056cd451055027e0ae8f7a80ef31bc18f85570b9a0e7c163822d091900de59185bd0521005615987f4801f0a8c037809f095e01dc0c884cb002a01c4049838d001e0e7c0c38161015a06bc01b862b15e5027e03b84cb04be0a8c23880750c0e04ec0c88161091a0e64697805101d6027c0ce80ba832b0ac440a413b80ee0d5c238825f00ea0a8c3b8813b0c8e0244037407780de097c1518c6f0c0e0a341458077004a05ac257419384be191c0c8c0a50e02061c134418d8a02179c47f418389ba25420c0c67f010e183c19d417b8a7e05244fc41798cee38bc33c4177923203b4066867f010e25d40bac6770cf608040538acf01f105ce2a7821e82db034c2c341698182059c5a280f682cf036c28b858082bf034c7ee415d89b2029a0adc58101a600920abc0d3014d054e2ee8e4e829703040814147810e19ea0a2ce4305e5050615b868e826f1f4c3f0813680032f940008ea6809b0e844d4804c817f0ccc52140858a9e04f404280c101ee144c0d48539017e101c05340858a9e03e404b80f101c606a41f28a7b004a10841238084827f38ec33c80e31c8504f628a8ab4805f083c01741398a260e7429c413587d204d45e741379c822ed2001c003063e0a341458885007d04d60dc8e4305e104ce2598eb8807f129c1ba803e8263357c4848888825b222439d850311a227641b889f2819f043c0674127814e3de40814123977a2a746f880f882433fec5c2858b014219fc42688531096165c2cc8e7d060627fc1d6883909b20c7c325898d10561ef41c787210e5630d412c8b748113022442741198ff20c0408c411b909e21342c7885282330acc49041158a0e32f42f941138a0e17c447f4095888229dc30d8237022a0ebc08984df0dc21b3c27e8095023e084475741158882079c53b83bd077608441104113888213ec5d180948107020c019400d8a22003200cc183003102d628980b4803f007c4ad411189321342005c4990015042e24c8462821312641f140cf8932033a083c49909d5040e25e884881f312e442440f79de6212207ac4c1109103c626488488183030442440c7818e2122076c4c31091038e263884881c30f7c42440db87c22122069c3d9109103467748848819b116442440cb889a105a064c6a10635031613380ca81870aa429740bf8a9e05b2003c0070b4d02ee5f2879e816f0adc17740b59ca202ea059c26d06ed02be28880be815b0ad411d40a984da034203fcc2100fd029e25b8848813312ec4244097897e2122000c0010591024e0008d8e81170004249408780021aaa03fc00110d101e6000886e80e3000424b406d8002210a033c0011045016600087fa808b00042ae403780021552016c00110c100a6000855a80130024014806f0cfe0eb441c8ce3109500a6014802d0a2e116c03788530c9629943de891d1c7d00b60008851005a00a4184402d801200a401685f91ca2011403780370b2a0bec5a64037800e2124014800900de09c4232885310962a4c3f8864b0566047c4ab89c90f861f1478584df09b60c5418988bb0df21dec36a86d109fa1bb436e803707720852022c001008a214202ac315016901164298e5113920bec1d381831d7216dc148402d80de162c4da8853005316cc4ff86a11aa200a42d9830f0bf2001c079832903f607d418d8df70a2e26ac70a40298b661a8418785f919c219e46818c6f0d2e0ff46f54009805a) (ReplayFast.packedGroup 6 0x24143e188bb1082217c41089510a02240c397890f129e023c3428d4718722fbc097805f16ca30ea038c8550bca019442a8bf500022bdc0078e290c9a1ef43e386c90f762414043885f1bba01c459c88310d4a03c40718e43160d01c62fb85f509c61a04047818903622742032c00f010e2154000806300ca2bdc53840658c961eec3e289050ef6105403240698b72160c2c087551e0e22f2028c00f010e215453880631c52192c02887bc80cb192c3de872100c6357c50084dd133230d4169840880a3014440d40639a0603c40718de4801f01bc32587bb120a003c42a80870ac60104031400f8c962154427884d17c21eec48286df0f8622ec53987bd0f26253c5c28185109602242a38505001d018e42a884d015a213a028c94f0e5e030c48785291abe17ac047888913a22fbc02f40419c7604fc0788922806b000441c402f84a60bf40f089d280530c7c26b401f86ca07941b040139126004c0118f128027224c0ad400f9432308c2f08413020200ba000c06f003e003c01a881b1c5200a402080010c9a1ef439787c70d921c7c00480a110560bf44e9807100d2052456888bd008a0e1c0c7864d0f8a1dec3e1875108820efc1dd83af14d6004a020c00f006a38a4000803d8c9a1f143bd87c30ea229cc0508e3d012900060078035003e206c0508e290052213c35083ed14da170c1818ac7099a1d740fe81fb0966033c598827d0a9e00042398479039100065f28c1b00023e3a00fc029001e00d4714803d0122007a01ec0351c6e003c7148029008200f432080a51c8e02a40b1867d008a390c1cf8538807b00a40078e29006a206c020864f0f7a1cbc0288ac703be38dc3e18a730f8a1dec3a880a1007a213c42685910ba20252028ce370cfa0bec7218389073e12340f18053008a05ec289851506923eaa020c58b1c6e00f642780411099007e71b881b007a007c0228064807b14442dc867d05f6390c1cf848d00a605ea00fc5110b72028456384cb039a007c60484a3073a042201ac05100f200a403985c30c1e003c714846500c601dc41b8a1d0ada0bf40c7854f027a192c4a18139006a1ef43e187c70e5e1c7c1be88bb0d92274c038814915a221b43d9811502261b8401586ed0d6e1ca401e814f18c501de0078e290aee23da031c05100f200a403985c3001e38a428e80ed019a19f417d8ac50c9a1ef43e187c700c61cbc38f88bb0d9220dc50e856d13a60fdc0c7854f0ae605245688077028e21b401280ab022a044c0ef82d90dc204ac6574063801e014407680cd1c52193c3de87bb0e3e241403180d880a301ec03c8073001e38a4014815d0c9e1ef43dd872f120a020c42a85110b861a1c6ad80510c5e0ccc2ee82fb0642390c191838916962c342a784e68107193c3dd8905109a2bac42a407d84aa14da03dc079005201cc2e1800f1c5203b4066867d05f6390c1cf848d00a627e40bd81490a26145403e854f000101e6007881a80e7003c714802910aa021c479842f00e60ce40078e290ed20492039c82f106217840c1895101da136403d4029805201ba038c0b1066d01a619a89be8053212c0078e29005219343de80690a0201ca034c00f0052206c0348e2900f2002432687bd129e1f143bd87c311761d44539872f1062030c28080091062028404a85e900e101e65c2864d0f7a20ac039c81b05fa2f0412980a108ca1cbc39585af13a609e422a845302a22ecc35d86ef007a193439282fd0f8a1f1c3bd86c907ee082c1b083350dc2136c1ae4071888201c40c68072807b047401e4073914613f2034c06900dd01c62d089e880d3212c00780291c6e38a432687bd00d21f143bd87c311761d44539872f129e206c050884f174625f4061818d012a17a44514069801e38a40148e370c9a1f143bd87c30ea229cc05084d9109e327404a406389b2206c41580f906720b3a028c6870d060ccc2ee853a805301bc048885500de01e403485b300a200a40078e291036193c3de87bb0f8a1cbc482877b1ab624647b982170d022e8c094806304ee09ec17d80df0cfa2b1c20a8d6503be1c2a034c029001e01bc71481a080a301a4028885480d303b40148079001e35442d9867d158a05d41948aa503ea07f4075848d090e049c03880db0136027403485191152187c0db8ebc80a301bc01480ed024601c403c800f1c52193c3dd890500a212345e8809e80a3003c71480ed0246120c039894d01da206c41582530ae500a642a806f005203b40078e290ed224646ad8681042e193c3e2877b158e077c6b7819c805301e400780290b6619f4721832300de02fc08388551c52193c3dd8905017e24646ad83330bba2d440728579018e1224246807117a2100443d81d305ce0ecc02884310105031e5a88069018d039628b83d70b01031e03880e9178635a46198487022e2f44200887b03a62a0205fc0d30206029e0b480c71c3900a60378855001e38a432787bb120a1ef44a780791a0a19940148d5b12321a04053848d070e02fc33e8e4307d205e205fc3870b1603f442540a7801e38a432787bb120a00a448c8d5b0d0201e46828665014e01cc09d8e4307d202fc1c38178817f38a432787bb120a24641998d5b0d02121c735809d053e05f40bf40a780a6003c714864f0f76241401489190666356c34087c70d921f143bd87bd0e421cbc4a780791a0a))) (q (q (ReplayFast.packedGroup 6 0x144445e85390292274c13b82fb1056099c1a4804315d2139a007c003000e206c154864f0f7a243c050800b089a11a470880570f8a1dec362872f00be00643e18a73085610e4007872a8017001c000800310360aa432787bd0e5e00643e2877b0f861d4453980050142210401185b9001609dc0a488bd004a013444185dd012900960028ad1117a14442dc800304ce0d243238081004a2ba40cd8cee804b012c15081a51951002e00285110006001c40d80a100020bec17e89d71052099c1a489610c8e02e4574804f01ce002a011c001000619fc41f83ad0f650066003800310360aa432787c70d921f143bd87c311761ef4397890f014219fc128863b0c7a094c12a803500be3844362827308d20e1c01180190006001400380a1000220c443383490b7214444c088bd0a72010c08584e6803310e434580188047000c003881b01420aa432787bd0f8629cc45d87c50ef600d470882730d8a243c397805f04aa095c129863b0f8e1b2433f802b09b6008c00c82370bc6076a011c4d91062394c2ee8903022a0c5a00cc9d10686326a002c00500dd003e284850b0d66111c1088a6e800f01bc00180a10002001412f800f001216e428889810216004c6548007008a02ba003c31f000e0312009c73d02de0204023400f8c960004001867f075a00d400287bd121e11ac029873d0f8a1dec713800f109e1a841818aad0b86338426c8249075203241a58798801f00f40014005909600d40018ddd0141000e000800f00060014011801300da215426e8029005a009426e8a01003220aa012c511089a16cc3f087df0eca1c84234849b070e0f0429c854f03dd006628885b30d061a1c2ee8333004a0062014c85500ce137455487610ece243c48288b10eea0dcc20a84f71746228c280815911c500661338019028900962888b0d0a9e01a2011c003004a062c28880050002004c036844d10aa13740078023105602bc5008b250fbe0f046ba4025802600b40028001002601b4226885509ba09c4001855f004620ac50084e90fc21f7c3f280cb0eca1c843bd846b08d22d9461a849b144a0e3c01c8411079a0184378875a80470014000801300da113442a84dd04be0c7c20787610ee611ac512805307e20162009c855000a000c2af8001107213745bc84dd089a01943f087df0fca1d94390877b00ba11ac234849b186a1b1427a836d08be035a002c003001e0004002803f00263af401f854f17d9004e28885b3031602bc59280d31e0e3c4c0e88028800b01bc42a800f0006001401f8eca800b003c001803f0abe00d40098e290c961ef43dd87c70e5e1c7c48286c900460d0419f8005121204c438b802f103a06c402840238c961f1c36487bb120a1ef441688170362062404789091abe351c4e84013806a003c001805b05620acc01182a304be000c031800f0b66192c5f487bb09b2241436f85dd02ce004c07880e30ce60094145816b02ca12ba011c03f0b66200c3f6864b016e1eec01180d30082241426c86890062054a02dc271007e16cc32787bb0f8e2414364882b16721b7c1a08005067e242426c85dd002603c4071802503be212c028c6dd0dd2193c3de890f17b21b446b38f0b08a1010606980e30b66004c04c8e1d021a0372009cf13004201043208012807f16cc053803f01c6034c05f8cef01a100fe05e82671c860e2c17982f701a20d1c0e68033004a0384078814a805303c40124005823a0bfc1b0400380de000c0028001005200fc423886d0c96113441b87bd0f861eec3e2890f0e4222ec3bd846b0d8a014c28387b3063215b412d873d102a028c0ae89570936306403083c7177d00fe32580290176000a014c00500a200fc3278e290052065201fc05100060004423844d10da0b2c00287bd0f8a1ecc3bd86c5007e209c0ae802b8e42113424d802b079201f437e403f889a1ef4487846b00a61f143bd86c50f8e1b243e188bb10da1ecc3908267059600a418f86751972205401f82b701561ffc0518c35093e016c0cb84db04720d0c5f540518596000c00780050b8601442268b8900ca1f843b2894b08d2193c32883871c5205cc406406589ba246423e84e50df600ac3ba87bd14ce13da015c44d121e00aa028c0030002273c5384003909a141c42a8035000a003c0018e290c9e1eec4828f8704ce193c3dd8905140e193c3de890f0f7624143e188bb0f261cbc26c881b00ca17bc5da8d470666040409a880709c2017c44486b513e62f540284003800625747c3400384be003c00285c3000200a46c280f101c605040128003095e05c432784750f760ccc75940658b8602142a7813d01a101465cd8257062d0016037800510a900ae390846b01ae30d2002c64b1a56137427184e1109a212c5c285ef0c96240c3de87c30f76253c3c988bb120a3aa45da8d470dbe30e4015812d0e2e1cec3868c5b02aa0012020c0e302ad003e0378087001e014403285dd0002062c71485b90cee23d407988550306010419481fd0d8501962dc867711ea03cc28885830b0207d4566405190aa00040328e2900e201cc41c8051103a254432684e309c21ef4487872f00be1f1c36487bb120a1f0c53986851a8e01e403b405f950a017a03cc43f191101de38586d303ce0c341664051800221540328e2900e201cc41c864d0f76241402840738c9a1ef43e386c90f76) (ReplayFast.packedGroup 5 0x11ea012c04705820142002c0050055007e42685cf026d0016307808d000a0094017864b0f7a253c487891d005a219440a8195003d00b632587bd123a00b4589402f804a011c03a800304c20adc303877105f60054017401f803e211c01e8c7519b21b445ef851f029a2ee44c6402d800600a400a80d0804b00ac016860f011a001601a8005004a211a01ac0470067272c303402d805a00aa00ac047000e0052017cffb190500b642a8b37000600a4068804702c202ca014c003000e02f44e5800e804b192c3de87bb120a1f0c45d891d107a2bd463a8c8f0b96357c6b6832d1df6015200ac1d50716146468985b502d9003e0238003000e2514199834717d200cc26c800e8007011c02c82a3000612bc12f8025002a05bc39e84d7007203bc17d802903f60124009898100fe00b4017820d00b500be023873d09ae03bc68c803502de00e41d08172805b04cc0234015804a0054502402580060164159802e802b013c0048ffb00b2000c00a804700b2000c027800900fe140c12f82a300c1000e02c8e27008e000c02780a100b20a8c0b7844504fe0094016873d0072113421d4025808e090c00140238486011a001c025000601645028022804b013c0508003004a192c3de890f123a22940214025808e1c042388607006a01040498d1f00b9000e02780a10012009432587bd121e000c0214025808e013c00484710c0e052417d8b850242320c506802480c3011c6418d571419013e027882b120e2152021c0430049014605a805080470ac4011404f80b2389c01580470c961ef43dd891d120a2adc0a1804f0bde3cdc373884c809f013c325405f800a20e2001cffb129e24743348abb060220b4281800280bb05dc023405b823220c202cc71b0055015e002884080a33a0c023404f8a021ef448e86670b5216ac3e2877b0f7624143e188bb1ada173c3338efb07e5009e1da8026809b362c00d4049830e0d3a023c06f00d600aa000c0010235006e000801a80230004008404380020d8a020c0011bf900fe00082aa807b000416b403b80021f3a01cc001181d00d6000822880630004024402f80021ff2016c001108900ae00088528053000419740258002218a011c0011025007e2d48886803303d42da80be801f038404b400b8c9a1eec48287c3117635b43de8eb70a02253c48e800b0f8e1b2400780fb067a3b0436c801e801f1514216400b8b5619a40f48522800f030458480a6800b192c01d87bc800720b43588828800301bc0058005000629b41f680f30012001c050800102221524562400b800e000c40d82a90c9e1ef4397890f000a028400c800b089a11a41c3800f0b72)) (q (ReplayFast.packedGroup 4 0x12bc0c84007803e033400c8007004a1d5c6c38036801f113400182cb0c9627244c687bd062a0c4c487891d0e4232dc33383f5003a1af43ad86ff01fe0db4013400b80522152002c9b5000a167c42540059ff60014004884e800b000400282b30fe1001642a818f0016212a000c02b006a0014018808d000600b442a864b0f761f14482877b136a000402b8d5b0c223672000c9b5000a00d40078003006200b401d80430072005c4ae8000802f00841cd801701160114082802f006500060028003006200b442a8ed7066600ec01c80430b16013c00080d1007a003c654815f053e0f3c697402d8692251c551802d0a1d00ee002803a8073000c00f89cb007100160018005008f002400d40138026011a027c1f9008d00de01b80468093135c02340438282011a020c0d5008d00360068046807b02d40234039838e011a019cc07008d00be2a58046805b037402340259a26011a00fc261008d003e15b8046800b00ac42a8005008e183c046803300bd0016023800304c200140128017056e02d40a0802107d21714016880701160ac40828053003e005400380bd02da00bc06882df001d007e32587bb120a1f0c45d894b1072221c363884d0b3a18e400f402f808e098400a800701a6034460382f302060a241e1402d808e050405a860701ea) (q (ReplayFast.packedGroup 3 0x6b4006804a8017001c001801b000e002400180050a2200c400f8349128e2a8c02081ad021e0972003c02b000e000425780230009001e42a864d0f76241400387c50f8e1b243bd87bd123a002a003c0010fe1001601580070006006c00a800701420014000855f002e12bc32687bd123a199c0078710802f000c00380050c961ef448e80170cd20bec2db801f06922ba40528036802f212c00a859f109d005600380470005001e59b8001000e001432587bd0f761f143e3891d120a1dec36484af000200fc42a800b823e107c6a38384800f157c003800b001e20e2005c003002a034400540078006001400380050002) (ReplayFast.packedGroup 1 0xde000c003801b0016001c05080050002000c026810b001216ec0128049018a15946244009809a0d240048511003e004c65480110542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441057 : (runProg 6 (evenMask 217) (s2441057,get4 s2441057 0) p2441057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h107 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u36 := (R (R (R Z4103 u43 43) u100 100) u107 107)
  have good : Claims4 f s2441057 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4032,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2841⟩,⟨(R (R (R Z500 u3 3) u27 27) u43 43),Z1301,Z2156,Z3231⟩,⟨(R u7 Z706 7),(R u32 Z1485 32),(R u57 (R u51 Z2490 51) 57),Z3488⟩,⟨(R u51 Z905 51),(R u65 Z1684 65),(R Z2747 u125 125),Z3775⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4059,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2891⟩,⟨Z575,(R (R u91 Z1374 91) u123 123),(R Z2302 u61 61),Z3292⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1516,(R (R Z2562 u52 52) u58 58),Z3543⟩,⟨Z982,(R (R Z1741 u66 66) u100 100),Z2765,Z3823⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4119,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1190,(R u48 (R u36 Z2028 36) 48),(R u121 Z2942 121)⟩,⟨Z616,Z1415,Z2360,Z3331⟩,⟨(R u65 Z834 65),Z1550,(R Z2593 u122 122),Z3610⟩,⟨(R Z1025 u5 5),Z1852,Z2788,Z3861⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4150,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u121 Z1249 121),(R u121 Z2109 121),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u70 Z661 70),Z1457,(R u48 Z2390 48),Z3385⟩,⟨Z873,(R (R u32 Z1610 32) u64 64),Z2703,Z3707⟩,⟨(R u6 Z1063 6),Z1895,Z2808,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1116 7),(R u70 Z1950 70),(R Z2854 u115 115)⟩,⟨(R u91 Z512 91),Z1312,(R Z2166 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z721 71),Z1490,(R u57 (R u51 Z2502 51) 57),Z3500⟩,⟨(R u91 Z929 91),(R u36 Z1695 36),(R Z2752 u125 125),Z3784⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4079,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u71 Z2000 71),Z2902⟩,⟨Z579,(R u32 Z1388 32),Z2307,(R (R Z3314 u96 96) u112 112)⟩,⟨(R u1 Z795 1),(R Z1528 u96 96),Z2570,Z3550⟩,⟨Z992,(R (R Z1745 u66 66) u100 100),Z2770,Z3829⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4123 u43 43) u107 107),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1210 u72 72) u96 96),(R (R (R Z2063 u72 72) u100 100) u112 112),Z3052⟩,⟨Z625,(R Z1427 u96 96),Z2365,Z3339⟩,⟨Z845,(R u91 Z1573 91),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3616⟩,⟨Z1035,Z1869,Z2793,Z3866⟩⟩,⟨⟨⟨Z451,Z4159,Z451,Z451⟩,(R u121 (R u91 Z1257 91) 121),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z670 70),Z1465,Z2424,Z3412⟩,⟨Z880,Z1640,(R Z2722 u61 61),Z3713⟩,⟨(R u6 Z1074 6),Z1905,(R u51 Z2813 51),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z4045,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1126 7),(R u7 Z1962 7),Z2862⟩,⟨(R Z550 u44 44),(R Z1320 u122 122),Z2265,Z3247⟩,⟨(R u71 Z729 71),(R u32 Z1494 32),(R u121 Z2519 121),Z3510⟩,⟨Z952,(R u36 Z1704 36),Z2756,Z3801⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4086,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,Z2005,Z2908⟩,⟨Z596,(R u32 Z1393 32),Z2315,Z3318⟩,⟨(R u1 Z806 1),(R Z1533 u96 96),Z2579,Z3566⟩,⟨Z999,(R u51 Z1758 51),Z2780,Z3833⟩⟩,⟨⟨⟨Z417,(R (R Z4129 u43 43) u107 107),Z417,Z417⟩,Z1216,(R u57 Z2074 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R Z631 u69 69),Z1433,(R Z2377 u112 112),Z3372⟩,⟨Z854,(R u91 Z1579 91),Z2688,Z3656⟩,⟨Z1043,Z1880,Z2800,Z3875⟩⟩,⟨⟨⟨Z459,Z4163,Z459,Z459⟩,Z1269,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3199⟩,⟨(R u70 Z677 70),(R Z1476 u125 125),(R (R Z2433 u107 107) u112 112),Z3420⟩,⟨Z889,(R u1 Z1653 1),Z2730,Z3756⟩,⟨(R u70 Z1086 70),(R u6 Z1918 6),(R u51 Z2818 51),(R (R Z4022 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4052,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1132,(R u7 Z1973 7),(R Z2883 u64 64)⟩,⟨Z563,(R (R u91 Z1370 91) u123 123),Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨Z739,Z1500,(R u121 Z2532 121),Z3521⟩,⟨Z978,Z1724,Z2760,Z3811⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4113 u43 43) u107 107),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1174 32),(R u48 Z2019 48),(R u57 Z2926 57)⟩,⟨Z609,(R u91 Z1405 91),(R Z2325 u125 125),Z3322⟩,⟨(R u65 Z826 65),(R u32 Z1538 32),(R Z2588 u122 122),Z3589⟩,⟨Z1004,(R u36 Z1806 36),Z2784,Z3854⟩⟩,⟨⟨⟨Z433,Z4137,Z433,Z433⟩,(R u57 Z1234 57),(R u121 Z2096 121),Z3097⟩,⟨(R u6 Z641 6),(R Z1453 u61 61),Z2382,Z3378⟩,⟨Z863,(R u32 Z1593 32),(R (R Z2696 u100 100) u115 115),Z3666⟩,⟨(R Z1053 u69 69),Z1886,Z2804,Z3879⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4167,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1292 u58 58),Z2148,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z688 7),(R Z1480 u125 125),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3437⟩,⟨(R Z896 u66 66),(R u65 Z1675 65),Z2738,Z3761⟩,⟨(R u70 Z1095 70),(R u70 Z1935 70),Z2834,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4034,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1105,(R u70 Z1946 70),Z2846⟩,⟨Z501,Z1303,Z2158,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z714 71),Z1486,(R u57 Z2493 57),Z3491⟩,⟨(R (R Z919 u3 3) u27 27),(R u65 Z1685 65),(R Z2748 u125 125),Z3776⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4060,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u71 Z1993 71),Z2894⟩,⟨Z576,Z1375,Z2303,Z3295⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1517,(R (R Z2563 u52 52) u58 58),Z3545⟩,⟨Z984,(R (R Z1742 u66 66) u100 100),Z2766,Z3826⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4120,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,Z2040,(R u121 Z2943 121)⟩,⟨Z618,Z1416,Z2361,Z3333⟩,⟨(R u65 Z835 65),(R Z1560 u27 27),(R u51 Z2613 51),Z3613⟩,⟨(R Z1027 u5 5),Z1853,Z2790,Z3862⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4151,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 Z1251 121),(R Z2112 u107 107),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u70 Z664 70),Z1459,(R u48 Z2392 48),Z3386⟩,⟨Z875,(R (R u32 Z1611 32) u64 64),Z2706,Z3708⟩,⟨(R u6 Z1069 6),(R Z1900 u69 69),Z2810,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1118 7),(R u70 Z1951 70),(R Z2855 u115 115)⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1317 u122 122),(R Z2167 u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z723 71),Z1491,(R u57 (R u51 Z2503 51) 57),Z3501⟩,⟨(R u91 Z935 91),(R u36 Z1696 36),Z2753,Z3786⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4080 u43 43) u107 107),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u71 Z2002 71),Z2903⟩,⟨Z580,Z1389,Z2309,(R (R Z3315 u96 96) u112 112)⟩,⟨(R u1 Z798 1),(R Z1529 u96 96),Z2571,Z3555⟩,⟨Z993,Z1746,Z2771,Z3830⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4125 u43 43) u107 107),(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R Z1213 u72 72) u96 96),Z2064,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z627 u69 69),Z1428,Z2372,Z3341⟩,⟨Z847,Z1575,(R (R u51 Z2620 51) u59 59),Z3619⟩,⟨Z1037,(R Z1874 u5 5),Z2794,Z3868⟩⟩,⟨⟨⟨Z453,Z4160,Z453,Z453⟩,(R u121 (R u91 Z1258 91) 121),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),Z1466,(R (R Z2429 u107 107) u112 112),Z3413⟩,⟨Z882,(R u1 Z1644 1),(R Z2724 u61 61),Z3733⟩,⟨(R u6 Z1076 6),(R u6 Z1909 6),Z2814,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4046,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1127 7),(R u7 Z1967 7),Z2863⟩,⟨(R Z552 u44 44),(R Z1321 u122 122),(R (R (R Z2270 u100 100) u107 107) u112 112),Z3257⟩,⟨(R u71 Z730 71),(R u32 Z1496 32),(R u121 Z2522 121),Z3512⟩,⟨(R Z975 u52 52),(R u36 Z1705 36),Z2757,Z3803⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4087,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1164,Z2011,Z2909⟩,⟨Z599,(R u32 Z1394 32),Z2317,Z3319⟩,⟨(R u1 Z811 1),Z1534,Z2580,Z3568⟩,⟨Z1001,(R (R (R (R Z1796 u67 67) u100 100) u107 107) u115 115),Z2781,Z3835⟩⟩,⟨⟨⟨Z421,(R (R Z4130 u43 43) u107 107),Z421,Z421⟩,(R u57 Z1223 57),(R u57 Z2081 57),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z633,Z1434,(R Z2378 u112 112),Z3373⟩,⟨Z856,(R Z1584 u96 96),Z2691,Z3661⟩,⟨Z1045,Z1881,Z2801,Z3876⟩⟩,⟨⟨⟨Z460,Z4164,Z460,Z460⟩,Z1275,Z2144,Z3200⟩,⟨(R u70 Z679 70),(R Z1477 u125 125),(R u48 Z2444 48),Z3425⟩,⟨(R Z892 u66 66),(R u1 Z1655 1),Z2732,Z3758⟩,⟨(R u70 Z1089 70),(R u6 Z1921 6),(R u51 Z2819 51),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z4053 u43 43) u107 107),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64)⟩,⟨Z568,(R (R u91 Z1371 91) u123 123),(R (R Z2297 u46 46) u61 61),(R Z3261 u125 125)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1512,(R Z2537 u115 115),Z3522⟩,⟨Z979,Z1725,Z2761,Z3813⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4114,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1178 32),(R u48 (R u36 Z2022 36) 48),(R u57 Z2927 57)⟩,⟨Z610,(R u91 Z1409 91),(R Z2326 u125 125),Z3323⟩,⟨(R u65 Z828 65),(R u32 Z1543 32),(R Z2589 u122 122),Z3591⟩,⟨Z1013,(R (R (R u36 Z1820 36) u44 44) u52 52),Z2785,Z3858⟩⟩,⟨⟨⟨Z434,Z4138,Z434,Z434⟩,(R u57 Z1235 57),(R u121 Z2098 121),Z3098⟩,⟨(R u6 Z644 6),(R Z1454 u61 61),(R u48 Z2384 48),Z3380⟩,⟨(R Z866 u2 2),(R u32 Z1595 32),(R (R Z2697 u100 100) u115 115),Z3670⟩,⟨(R Z1054 u69 69),Z1889,Z2805,Z3880⟩⟩,⟨⟨(R Z469 u66 66),(R Z1293 u58 58),Z2150,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u7 Z694 7),Z1481,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3443⟩,⟨(R Z897 u66 66),(R u65 Z1676 65),Z2739,Z3762⟩,⟨(R u70 Z1097 70),(R u70 Z1938 70),Z2835,Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4037,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1110,(R u70 Z1947 70),Z2847⟩,⟨(R u91 Z503 91),Z1306,Z2161,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z717 71),Z1487,(R u57 Z2497 57),Z3496⟩,⟨Z925,Z1687,(R Z2750 u125 125),Z3778⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4061,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),(R u71 Z1994 71),Z2896⟩,⟨Z577,(R u32 Z1386 32),Z2304,Z3301⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1525,(R (R Z2565 u52 52) u58 58),Z3547⟩,⟨Z986,(R (R Z1743 u66 66) u100 100),Z2767,Z3827⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4121,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1196,(R (R (R Z2059 u72 72) u100 100) u112 112),(R u121 Z2944 121)⟩,⟨Z619,Z1417,Z2362,Z3335⟩,⟨(R u65 Z837 65),(R u91 Z1571 91),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3614⟩,⟨Z1032,Z1860,Z2791,Z3863⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4152,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u121 Z1252 121),Z2117,Z3158⟩,⟨(R u70 Z667 70),Z1460,Z2398,Z3388⟩,⟨Z876,(R (R u32 Z1612 32) u64 64),Z2713,Z3710⟩,⟨(R u6 Z1071 6),(R Z1901 u69 69),(R u51 Z2811 51),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4043,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),Z1952,(R Z2857 u115 115)⟩,⟨Z527,(R Z1318 u122 122),(R Z2168 u122 122),Z3245⟩,⟨(R u71 Z726 71),(R u32 Z1492 32),(R u57 Z2505 57),Z3505⟩,⟨(R (R Z947 u67 67) u115 115),Z1698,Z2754,Z3787⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4083,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u71 Z2003 71),Z2906⟩,⟨Z583,Z1390,Z2311,(R (R Z3316 u96 96) u112 112)⟩,⟨(R u1 Z800 1),(R Z1530 u96 96),Z2573,Z3563⟩,⟨Z995,(R u51 (R u36 Z1749 36) 51),Z2776,Z3831⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4127 u43 43) u107 107),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1214 u72 72) u96 96),(R u57 Z2070 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R Z628 u69 69),Z1429,Z2374,Z3351⟩,⟨Z849,Z1576,Z2684,Z3620⟩,⟨Z1039,(R Z1875 u5 5),Z2796,Z3873⟩⟩,⟨⟨⟨Z454,Z4161,Z454,Z454⟩,(R u121 Z1260 121),(R (R Z2141 u44 44) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨(R u70 Z674 70),Z1468,(R (R Z2430 u107 107) u112 112),Z3415⟩,⟨Z884,(R u1 Z1647 1),(R Z2726 u61 61),Z3735⟩,⟨(R u6 Z1077 6),(R u6 Z1912 6),Z2815,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4047,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R (R Z2880 u52 52) u64 64)⟩,⟨(R Z553 u44 44),(R u91 Z1353 91),(R (R (R Z2271 u100 100) u107 107) u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z732 71),(R u32 Z1497 32),(R u121 Z2523 121),Z3517⟩,⟨(R Z976 u52 52),(R u36 Z1707 36),Z2758,Z3806⟩⟩,⟨⟨⟨Z368,Z4088,Z368,Z368⟩,(R u32 Z1168 32),(R u48 (R u36 Z2016 36) 48),Z2910⟩,⟨(R Z601 u5 5),(R u91 Z1403 91),Z2320,Z3320⟩,⟨(R u65 Z821 65),(R u32 Z1536 32),Z2583,Z3569⟩,⟨Z1002,(R (R (R (R Z1797 u67 67) u100 100) u107 107) u115 115),Z2782,Z3837⟩⟩,⟨⟨⟨Z424,(R (R Z4131 u43 43) u107 107),Z424,Z424⟩,(R u57 Z1225 57),(R u57 Z2083 57),Z3095⟩,⟨(R u6 Z635 6),(R Z1450 u61 61),(R Z2379 u112 112),Z3375⟩,⟨Z858,(R u32 Z1589 32),(R (R Z2694 u100 100) u115 115),Z3663⟩,⟨Z1048,Z1883,Z2802,Z3877⟩⟩,⟨⟨⟨Z463,Z4165,Z463,Z463⟩,Z1277,Z2145,Z3204⟩,⟨Z682,(R Z1478 u125 125),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3433⟩,⟨(R Z894 u66 66),(R u1 Z1659 1),Z2733,Z3759⟩,⟨(R u70 Z1091 70),(R u6 Z1924 6),(R u51 Z2823 51),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4056,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),(R u7 Z1976 7),(R (R Z2885 u52 52) u64 64)⟩,⟨Z569,(R (R u91 Z1372 91) u123 123),(R (R Z2299 u46 46) u61 61),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1513,Z2541,Z3524⟩,⟨Z980,Z1727,Z2762,Z3816⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4116,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1181 32),(R u36 Z2023 36),(R u57 Z2928 57)⟩,⟨Z612,(R u91 Z1410 91),(R Z2327 u125 125),Z3327⟩,⟨(R u65 Z830 65),(R u32 Z1544 32),(R Z2591 u122 122),Z3593⟩,⟨Z1019,(R (R (R u36 Z1824 36) u44 44) u52 52),Z2786,Z3859⟩⟩,⟨⟨⟨Z437,Z4148,Z437,Z437⟩,(R Z1237 u27 27),(R u121 Z2100 121),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u6 Z647 6),Z1455,(R u48 Z2385 48),Z3382⟩,⟨(R Z868 u2 2),(R u32 Z1604 32),(R (R Z2698 u100 100) u115 115),Z3672⟩,⟨(R Z1056 u69 69),Z1890,Z2806,Z3881⟩⟩,⟨⟨(R Z472 u66 66),(R Z1294 u58 58),Z2152,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u7 Z695 7),(R u32 Z1482 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3445⟩,⟨Z898,(R u65 Z1681 65),Z2742,Z3763⟩,⟨(R u70 Z1100 70),(R u70 Z1940 70),Z2836,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4038 u43 43) u107 107),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1113 7),(R u70 Z1949 70),(R Z2853 u115 115)⟩,⟨(R u91 Z506 91),Z1307,(R Z2164 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z720 71),Z1488,(R u57 (R u51 Z2499 51) 57),Z3498⟩,⟨(R u91 Z926 91),Z1693,(R Z2751 u125 125),Z3780⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4062,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u71 Z1999 71),Z2899⟩,⟨Z578,(R u32 Z1387 32),Z2306,(R (R Z3313 u96 96) u112 112)⟩,⟨Z792,Z1526,Z2568,Z3548⟩,⟨Z988,(R Z1744 u66 66),Z2768,Z3828⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4122,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1202,(R (R (R Z2062 u72 72) u100 100) u112 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨Z622,Z1421,Z2363,Z3337⟩,⟨Z840,(R u91 Z1572 91),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3615⟩,⟨Z1034,Z1866,Z2792,Z3864⟩⟩,⟨⟨⟨Z450,Z4158,Z450,Z450⟩,(R u121 (R u91 Z1255 91) 121),Z2126,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u70 Z668 70),Z1462,Z2422,Z3390⟩,⟨Z878,(R (R u32 Z1613 32) u64 64),(R Z2721 u61 61),Z3712⟩,⟨(R u6 Z1073 6),(R Z1903 u69 69),(R u51 Z2812 51),Z3886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4044,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),Z1958,Z2859⟩,⟨Z538,(R Z1319 u122 122),(R Z2169 u122 122),Z3246⟩,⟨(R u71 Z727 71),(R u32 Z1493 32),(R u57 Z2506 57),Z3506⟩,⟨Z951,Z1701,Z2755,Z3789⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u71 Z2004 71),Z2907⟩,⟨Z590,(R u32 Z1392 32),Z2313,Z3317⟩,⟨(R u1 Z804 1),(R Z1531 u96 96),Z2577,Z3564⟩,⟨Z998,(R u51 (R u36 Z1752 36) 51),Z2777,Z3832⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4128 u43 43) u107 107),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1215 u72 72) u96 96),(R u57 Z2072 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z630 u69 69),Z1430,(R Z2376 u112 112),Z3353⟩,⟨Z850,(R u91 Z1578 91),Z2686,Z3654⟩,⟨Z1041,Z1879,Z2797,Z3874⟩⟩,⟨⟨⟨Z457,Z4162,Z457,Z457⟩,(R u121 Z1261 121),(R (R Z2142 u46 46) u58 58),Z3198⟩,⟨(R u70 Z676 70),Z1471,(R (R Z2431 u107 107) u112 112),Z3417⟩,⟨Z886,(R u1 Z1650 1),Z2729,Z3737⟩,⟨Z1079,(R u6 Z1915 6),(R u51 Z2817 51),Z4021⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4049,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R (R Z2881 u52 52) u64 64)⟩,⟨Z557,(R u91 Z1365 91),(R (R (R Z2274 u100 100) u107 107) u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨Z735,Z1499,(R u121 Z2531 121),Z3519⟩,⟨(R Z977 u52 52),Z1710,Z2759,Z3810⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4089,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1172 32),(R u36 Z2017 36),Z2911⟩,⟨(R Z602 u5 5),(R u91 Z1404 91),(R Z2323 u125 125),Z3321⟩,⟨(R u65 Z824 65),(R u32 Z1537 32),Z2586,Z3570⟩,⟨Z1003,(R u36 Z1800 36),Z2783,Z3841⟩⟩,⟨⟨⟨Z431,Z4136,Z431,Z431⟩,(R u57 Z1226 57),(R Z2086 u43 43),Z3096⟩,⟨(R u6 Z638 6),(R Z1451 u61 61),(R Z2381 u112 112),Z3376⟩,⟨Z860,(R u32 Z1590 32),(R Z2695 u115 115),Z3665⟩,⟨(R Z1051 u69 69),Z1884,Z2803,Z3878⟩⟩,⟨⟨⟨Z466,Z4166,Z466,Z466⟩,(R Z1291 u58 58),Z2147,(R (R Z3205 u122 122) u125 125)⟩,⟨Z686,(R Z1479 u125 125),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3434⟩,⟨(R Z895 u66 66),(R u65 Z1673 65),Z2736,Z3760⟩,⟨(R u70 Z1093 70),(R Z1926 u46 46),(R u51 Z2824 51),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4058,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u7 Z1978 7),Z2890⟩,⟨Z574,(R (R u91 Z1373 91) u123 123),(R (R Z2301 u46 46) u61 61),Z3291⟩,⟨(R u48 (R u32 Z758 32) 48),Z1514,Z2560,Z3534⟩,⟨Z981,Z1736,Z2764,Z3817⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4118,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1186 u8 8),(R u48 Z2025 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z613,(R u91 Z1411 91),(R Z2328 u125 125),Z3328⟩,⟨(R u65 Z832 65),Z1549,(R Z2592 u122 122),Z3596⟩,⟨Z1022,(R (R (R u36 Z1825 36) u44 44) u52 52),Z2787,Z3860⟩⟩,⟨⟨⟨Z440,Z4149,Z440,Z440⟩,(R u121 (R u91 Z1246 91) 121),(R u121 Z2107 121),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u6 Z650 6),Z1456,(R u48 Z2386 48),Z3384⟩,⟨Z872,(R (R u32 Z1609 32) u64 64),Z2700,Z3703⟩,⟨Z1057,Z1892,(R u51 Z2807 51),Z3882⟩⟩,⟨⟨Z474,(R Z1295 u58 58),Z2154,Z3211⟩,⟨(R u7 Z701 7),(R u32 Z1484 32),Z2488,Z3446⟩,⟨(R u51 Z902 51),(R u65 Z1682 65),Z2745,Z3764⟩,⟨(R u70 Z1102 70),(R u70 Z1941 70),Z2840,Z4031⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441057 ok2441057)
