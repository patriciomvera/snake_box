import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 15435874321) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 15504023779)) (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 102816082649251) (lf 139652204838996) (lf 102816082649251) (lf 102816082649251)) (lf 114912455614661) (lf 57731273498697)) (node (node (lf 2080579607) (lf 3424613) (lf 2080579607) (lf 2080579607)) (lf 3959857203) (lf 14027448523) (lf 15906726061)) (node (node (lf 4228112411) (lf 12483338298) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 6376087579) (lf 2023651))) (node (node (node (lf 73733) (lf 3211535) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 126454038577176) (lf 6912532515) (lf 6912532515)) (lf 8338874188302428700867) (lf 59930162274341)) (node (node (lf 1543675923) (lf 3506497) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 128658296356966) (lf 7315267629) (lf 7315267629)) (lf 7969930299079227113608) (lf 15638257865)) (node (node (lf 119307280490633) (lf 3195245) (lf 119307280490633) (lf 119307280490633)) (lf 29140480991253) (lf 14027432137) (lf 13503584176538449985582)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 745557) (lf 25233924200))) (node (node (node (lf 1630343) (lf 3522841) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 109963242962996) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125907840344261) (lf 1062977070778040484)) (node (node (lf 12013756563) (lf 3440975) (lf 12013756563) (lf 12013756563)) (lf 3288719403) (lf 129207314784459) (lf 1925227)) (node (node (lf 102814874558611) (lf 3424633) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 14698569875) (lf 140203773452463)) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 6510338079) (lf 892989))) (node (node (node (lf 1417361) (lf 3506473) (lf 1417361) (lf 1417361)) (node (lf 6789194545579406164104) (lf 136351925076026) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986883) (lf 13208364209366475784230)) (node (node (lf 117108257235091) (lf 3178845) (lf 117108257235091) (lf 117108257235091)) (lf 16040452267) (lf 13758980293) (lf 1071986469458690250)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 136351858458792) (lf 6375923735) (lf 17248919729)) (node (node (lf 8338730055520019054755) (lf 11274616849) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 140200551866527) (lf 139652943691934) (lf 140203773386943)))) (node (node (node (node (lf 9518817198302440767492) (lf 3547567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229502117) (lf 16643981329) (lf 125906229502117) (lf 125906229502117)) (lf 5570617411) (lf 15772475619)) (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 128657491050586) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 87421443301523) (lf 3359079) (lf 87421443301523) (lf 87421443301523)) (lf 417827) (lf 13893198023) (lf 15906676909)) (node (node (lf 6375858207) (lf 14228168788) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 122610245066955) (lf 1859763))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 98967321215016) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 13134568224772871192612)) (node (node (lf 1812127763) (lf 3457347) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 139653681234026) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 7969714099905612644488) (lf 3244399) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387137825643986964) (lf 6107603027) (lf 16040943791)) (node (node (lf 6509830175) (lf 1105937) (lf 6509830175) (lf 6509830175)) (lf 499757) (lf 794709) (lf 136905775456473))) (node (node (node (lf 79791760533807327459983364) (lf 3408159) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940892388331913224) (lf 125356405981236) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8412634141899923931268) (lf 1892455)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (lf 3154468903) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 120407194820755) (lf 3539321) (lf 120407194820755) (lf 120407194820755)) (lf 3422871575) (lf 1531270608053633044) (lf 16040960209)) (node (node (lf 3422871587) (lf 15301640199) (lf 3422871587) (lf 3422871587)) (lf 516127) (lf 8523604059) (lf 210015244632158))) (node (node (node (lf 1679533) (lf 3244331) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 13422559304) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 927851487757353094) (lf 131407143526599)) (node (node (lf 99516339658901) (lf 3162463) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 15906480325) (lf 1071985919098699946)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 94902964506261946789871642) (lf 188022797156374) (lf 15638077617)) (node (node (lf 55528894275619) (lf 12482723857) (lf 55528894275619) (lf 55528894275619)) (lf 139650795946142) (lf 1585320401457250336) (lf 1153061708313116862)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 13624713411) (lf 15772442787)) (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 15435874400) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 66527500509225)) (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (lf 12550840499) (lf 16040714439) (lf 61030076833871)) (node (node (lf 12819112095) (lf 1089632) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 122060489244874) (lf 16712130791))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 119858042454056) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 97926090784102505085681668) (lf 130307497681093)) (node (node (lf 82814444134824463330082835) (lf 3375433) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686309) (lf 58829979607107) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973740181) (lf 680003) (lf 17114718415)) (node (node (lf 87046200935750735069642768) (lf 11274616839) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 696397) (lf 141303956185273))) (node (node (node (lf 7379382255801213173892) (lf 3227941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 139650057355316) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 61029808365607)) (node (node (lf 46731190542357) (lf 3359063) (lf 46731190542357) (lf 46731190542357)) (lf 7449468967) (lf 1679437) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 170427658059798) (lf 119311307415701) (lf 16040927409)) (node (node (lf 11476967587) (lf 15704342535) (lf 11476967587) (lf 11476967587)) (lf 4228341807) (lf 8523604047) (lf 1720444884026638398))) (node (node (node (lf 647185) (lf 3211569) (lf 647185) (lf 647185)) (node (lf 58827831861283) (lf 136352864600136) (lf 58827831861283) (lf 58827831861283)) (lf 1646665) (lf 9076870068535266394310)) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11215841098488869093392) (lf 7449747535) (lf 59930565189677)) (node (node (lf 12684861589) (lf 1187973) (lf 12684861589) (lf 12684861589)) (lf 11584825526706189451290) (lf 136903762026649) (lf 1071986469257216176)) (node (node (lf 55528894341157) (lf 14227767313) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 6778806339) (lf 3162371)))) (node (node (node (node (lf 1597587) (lf 3260685) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 116558433779736) (lf 56627600613411) (lf 56627600613411)) (lf 14161600707) (lf 59930162520101)) (node (node (lf 1319057) (lf 3375425) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 126459138850916) (lf 4094009387) (lf 4094009387)) (lf 128106595131529) (lf 136904835916005)) (node (node (lf 1261021641035644936) (lf 3359083) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550824083) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 14966579355) (lf 15436128358) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 999919527894007962) (lf 25233924200))) (node (node (node (lf 581639) (lf 3408153) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 128654135607336) (lf 26940786663461) (lf 26940786663461)) (lf 117111747289283) (lf 130307766132901)) (node (node (lf 14161191059) (lf 3539273) (lf 14161191059) (lf 14161191059)) (lf 15906218149) (lf 120410416455883) (lf 16712016041)) (node (node (lf 10404224882845128286226) (lf 3539315) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447589) (lf 14698586323) (lf 131407411994799)) (node (node (lf 88521290481808) (lf 12483354682) (lf 88521290481808) (lf 88521290481808)) (lf 103916332482716) (lf 6510338139) (lf 1153058410315186360))) (node (node (node (lf 630801) (lf 3375401) (lf 630801) (lf 630801)) (node (lf 128104447402121) (lf 12483035194) (lf 128104447402121) (lf 128104447402121)) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 83418980840616371454885892) (lf 3490135) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819243183) (lf 663629) (lf 131407411962059)) (node (node (lf 237595) (lf 3539325) (lf 237595) (lf 237595)) (lf 136901614280873) (lf 972894631594852500) (lf 17248919785)) (node (node (lf 12013854883) (lf 17046683655) (lf 12013854883) (lf 12013854883)) (lf 69823216705567) (lf 140202699612319) (lf 141304358756543))) (node (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 12101424440460528091144) (lf 9076870068535266164902)) (node (node (lf 1237015) (lf 3260771) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 6375989319) (lf 7315693613)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 136354006204568) (lf 811091)) (node (node (lf 99517145063587) (lf 786449) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969645944864) (lf 6913024035) (lf 3227907))))) (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 99517413531813) (lf 15436226662) (lf 99517413531813) (lf 99517413531813)) (lf 5033730115) (lf 15772459235)) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 129204361715875) (lf 14630518874) (lf 129204361715875) (lf 129204361715875)) (lf 119310502125765) (lf 57731273498665)) (node (node (lf 204823) (lf 3457381) (lf 204823) (lf 204823)) (lf 3557187619) (lf 14027448519) (lf 130307900350669)) (node (node (lf 6375596059) (lf 13422362629) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 6107586587) (lf 2023635))) (node (node (node (lf 172037) (lf 3244303) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 128653061865496) (lf 6912598055) (lf 6912598055)) (lf 1613893) (lf 13134568226422340206660)) (node (node (lf 1812111379) (lf 3522881) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 8560226109437932765320) (lf 15638257833)) (node (node (lf 119309428007061) (lf 3309933) (lf 119309428007061) (lf 119309428007061)) (lf 33538661720085) (lf 941365585509941392) (lf 16040943847)) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 745549) (lf 141303956300009))) (node (node (node (lf 1122313) (lf 3162395) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331929636) (lf 116560312827956) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125908377215173) (lf 1044961022799544484)) (node (node (lf 14161240211) (lf 3211601) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 120410416439491) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 3449251) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 1744981) (lf 9372022478413690945710)) (node (node (lf 3422855203) (lf 14630838362) (lf 3422855203) (lf 3422855203)) (lf 4228341791) (lf 69825498701903) (lf 25502253116))) (node (node (node (lf 1679505) (lf 3522857) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007083520195) (lf 128108608643239)) (node (node (lf 99516339626131) (lf 3195229) (lf 99516339626131) (lf 99516339626131)) (lf 12819226791) (lf 15906480331) (lf 1071986469458690218)) (node (node (lf 237589) (lf 3473791) (lf 237589) (lf 237589)) (lf 136351858458776) (lf 188022797254726) (lf 15906513073)) (node (node (lf 1351717) (lf 11275477032) (lf 1351717) (lf 1351717)) (lf 105015844126878) (lf 6510338129) (lf 1153061708850118878)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 16644186232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644359235) (lf 15504007363)) (node (node (lf 927837191354318982) (lf 3506487) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 66527500738633)) (node (node (lf 83573018345606) (lf 3408231) (lf 83573018345606) (lf 83573018345606)) (lf 417811) (lf 14966972619) (lf 1067481769849749676)) (node (node (lf 86441664369572614550798358) (lf 14630469637) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 122610245066907) (lf 1728691))) (node (node (node (lf 1220741) (lf 3424531) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 3422740499) (lf 3490115) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 16712016101)) (node (node (lf 7969822190145161576596) (lf 3285391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136010772) (lf 5704933443) (lf 17114718439)) (node (node (lf 2214830105) (lf 1187975) (lf 2214830105) (lf 2214830105)) (lf 499741) (lf 6510256157) (lf 136905775456441))) (node (node (node (lf 79791760605864921497911300) (lf 3178785) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716168335525) (lf 126455917625396) (lf 101716168335525) (lf 101716168335525)) (lf 8412670170696942895236) (lf 61029942616135)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (lf 4228243499) (lf 981897982156300482) (lf 13355938164705535279146)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 4228177943) (lf 119311307530437) (lf 16040960177)) (node (node (lf 3422904355) (lf 15301927012) (lf 3422904355) (lf 3422904355)) (lf 1040447) (lf 6376087583) (lf 210015244632126))) (node (node (node (lf 918828892453732484) (lf 3260715) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1035937878814244998) (lf 131407143526567)) (node (node (lf 117108525703317) (lf 3244383) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 1062963875027697860) (lf 1941613)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 1540282755110715414) (lf 17248690353)) (node (node (lf 29140078370853) (lf 12483436602) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 1859683) (lf 1148553160883421374)))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 98966247473176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 14161584323) (lf 8634112179769926238370)) (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 15704342624) (lf 1417261) (lf 1417261)) (lf 114912455598217) (lf 13282128667113555558440)) (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (lf 12148170915) (lf 16040845519) (lf 61030076833839)) (node (node (lf 14966595743) (lf 15301640197) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 122060489244826) (lf 17114783975))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 1035923583082487942) (lf 11275075624) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 112713432342723) (lf 130307497681061)) (node (node (lf 10134659219) (lf 3408201) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 12175256455500821782594) (lf 136904835899561)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 679955) (lf 17114718383)) (node (node (lf 88521357631641) (lf 11275395112) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665309) (lf 696349) (lf 141303956054201))) (node (node (node (lf 7379454313395251101828) (lf 3309861) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 109963645616186) (lf 97318121824393) (lf 97318121824393)) (lf 4899528771) (lf 56631493189671)) (node (node (lf 46732801155093) (lf 3408215) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 5167996997) (lf 131407546245291)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 170428463366166) (lf 118761551708356) (lf 17248936145)) (node (node (lf 12013838499) (lf 15704580202) (lf 12013838499) (lf 12013838499)) (lf 4228341791) (lf 8523603999) (lf 141304358953183))) (node (node (node (lf 385055) (lf 3244337) (lf 385055) (lf 385055)) (node (lf 10994520702001000833058) (lf 139651399532616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 57729796874309) (lf 9076870068535266394278)) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 5302214727) (lf 7315742797)) (node (node (lf 846764701413228692) (lf 10200743941) (lf 846764701413228692) (lf 846764701413228692)) (lf 11584834533905444192282) (lf 136903761928345) (lf 1153052362329948336)) (node (node (lf 88253503491431971867082756) (lf 14228267092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 6778806307) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 3293453) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 119856968712216) (lf 3154452519) (lf 3154452519)) (lf 15235342531) (lf 55531981545509)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 128658162139236) (lf 7315234859) (lf 7315234859)) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 1261025489527685128) (lf 3391851) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 837768498751226002) (lf 12396576851988690042896) (lf 69826438291503)) (node (node (lf 12819095703) (lf 15704342533) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 6510305365) (lf 25233924200))) (node (node (node (lf 1122439) (lf 3424537) (lf 1122439) (lf 1122439)) (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (lf 125907840311491) (lf 128108474179749)) (node (node (lf 10403111059) (lf 3162443) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 129206509478091) (lf 15638012073)) (node (node (lf 10404368998033204142098) (lf 3252619) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447573) (lf 14295916739) (lf 140203773485263)) (node (node (lf 88521156264080) (lf 13422878792) (lf 88521156264080) (lf 88521156264080)) (lf 103915929829532) (lf 69825498701915) (lf 1153058410315055288))) (node (node (node (lf 368669) (lf 3408169) (lf 368669) (lf 368669)) (node (lf 101716705222821) (lf 125356808634426) (lf 101716705222821) (lf 101716705222821)) (lf 6912811079) (lf 108202919607636519910162470)) (node (node (lf 83418980840616371656237060) (lf 3539287) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 16040468655) (lf 630853) (lf 131407411962027)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 117112082825364) (lf 15906709713)) (node (node (lf 15235080355) (lf 17046757502) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 139652943790286) (lf 140204310388959))) (node (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 12101532526851584983048) (lf 9076870067985174806694)) (node (node (lf 1677910035) (lf 3342691) (lf 1677910035) (lf 1677910035)) (lf 797232803100295312) (lf 7449731143) (lf 13429720636300764741676)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 103916399648923) (lf 136354006106264) (lf 811059)) (node (node (lf 125905424130211) (lf 1187936) (lf 125905424130211) (lf 125905424130211)) (lf 175926021586976) (lf 7181459523) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 125905692598437) (lf 15704342545) (lf 125905692598437) (lf 125905692598437)) (lf 5570601027) (lf 15369789635)) (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 128106595147973) (lf 66527500755017)) (node (node (lf 188435) (lf 3506533) (lf 188435) (lf 188435)) (lf 3557187603) (lf 14966989007) (lf 130307900350637)) (node (node (lf 4228112407) (lf 13422862408) (lf 4228112407) (lf 4228112407)) (lf 102816351084699) (lf 52232909905947) (lf 2023603))) (node (node (node (lf 303109) (lf 3260687) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 136349643374616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530236715075) (lf 13134568226422340206628)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 139653412798566) (lf 7315234853) (lf 7315234853)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 119309428007049) (lf 3342701) (lf 119309428007049) (lf 119309428007049)) (lf 1387141674136125476) (lf 1728595) (lf 17114718443)) (node (node (lf 2214846489) (lf 17046741118) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 745501) (lf 141303956299993))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940888539839889416) (lf 119858847760436) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125908377247941) (lf 1062975421309026468)) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 129206509461699) (lf 59930565173291)) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 5704933445) (lf 16040960233)) (node (node (lf 6644080675) (lf 786439) (lf 6644080675) (lf 6644080675)) (lf 8523341883) (lf 69825498701855) (lf 2089087))) (node (node (node (lf 1417373) (lf 3162411) (lf 1417373) (lf 1417373)) (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007486189767) (lf 135805726957799)) (node (node (lf 117108525670547) (lf 3277149) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 14027432133) (lf 1071986469458493610)) (node (node (lf 499741) (lf 3506559) (lf 499741) (lf 499741)) (lf 136351858360472) (lf 188022797254678) (lf 17248886993)) (node (node (lf 29139809902627) (lf 12080021521) (lf 29139809902627) (lf 29139809902627)) (lf 139650796044462) (lf 6510338081) (lf 1153061708850118846)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 17046683665) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97322144410151951708749891) (lf 15504007331)) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 1053944579064430763) (lf 139652607492186) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502125705) (lf 66527500738601)) (node (node (lf 86871620378758) (lf 3424615) (lf 86871620378758) (lf 86871620378758)) (lf 3959840803) (lf 16040714443) (lf 1957999)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 122610245001371) (lf 135255098540210))) (node (node (node (lf 1351813) (lf 3490067) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 109962437656616) (lf 127005338427555) (lf 127005338427555)) (lf 55531042054213) (lf 130307766132963)) (node (node (lf 5570224147) (lf 3227973) (lf 5570224147) (lf 5570224147)) (lf 12684992683) (lf 58829979623499) (lf 15638241481)) (node (node (lf 7969822186296669536392) (lf 3309935) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447603) (lf 5704933395) (lf 16040911055)) (node (node (lf 6509830173) (lf 10200743943) (lf 6509830173) (lf 6509830173)) (lf 4094074925) (lf 794701) (lf 136905775325369))) (node (node (node (lf 110512261243017) (lf 3277089) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 128654940913716) (lf 92919941079177) (lf 92919941079177)) (lf 8412670172895966150788) (lf 61029942616103)) (node (node (lf 46732801122323) (lf 3473749) (lf 46732801122323) (lf 46732801122323)) (lf 7449468971) (lf 1053955576194228418) (lf 13355929156955920744490)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 170428463464486) (lf 119311307530389) (lf 17248936169)) (node (node (lf 6644129827) (lf 15435874311) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 69825364451407) (lf 210015244501054))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 1035941177416278150) (lf 131407143297191)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (lf 3288719401) (lf 1695823) (lf 7315742821)) (node (node (lf 10805813397) (lf 1187845) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 136903762026697) (lf 1153052362330144976)) (node (node (lf 55528357437477) (lf 13422362641) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 6913040483) (lf 17249067257)))) (node (node (node (node (lf 1597575) (lf 3195149) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (lf 15235326147) (lf 1876069)) (node (node (lf 663569) (lf 3522875) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 16643981408) (lf 3288703019) (lf 3288703019)) (lf 128107668906181) (lf 13282196222757233557544)) (node (node (lf 10330320810210796666888) (lf 3211625) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12148170899) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 10671579287) (lf 15301910628) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 122060489179290) (lf 139654621749478))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 1035923583015338118) (lf 125355600674856) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111478853827) (lf 125909316706469)) (node (node (lf 10403094675) (lf 3424585) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 12175328513094859710530) (lf 128108474212521)) (node (node (lf 50031738724379) (lf 3424627) (lf 50031738724379) (lf 50031738724379)) (lf 103915996995733) (lf 6107586627) (lf 140203773485287)) (node (node (lf 725166411895472272) (lf 12080701492) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916332548268) (lf 12839366270349736509468) (lf 136904835801273))) (node (node (node (lf 237585) (lf 3162407) (lf 237585) (lf 237585)) (node (lf 101716168335497) (lf 116560715481146) (lf 101716168335497) (lf 101716168335497)) (lf 56629748359235) (lf 61029808136231)) (node (node (lf 46732801187861) (lf 3424599) (lf 46732801187861) (lf 46732801187861)) (lf 11879702699) (lf 630859) (lf 130307900334283)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 1396149972701069334) (lf 972894631594852500) (lf 17248936113)) (node (node (lf 15235063971) (lf 16643981319) (lf 15235063971) (lf 15235063971)) (lf 8523341883) (lf 105785658228184424664121374) (lf 141304358953151))) (node (node (node (lf 647199) (lf 3309873) (lf 647199) (lf 647199)) (node (lf 10994736874783114616866) (lf 119860995244116) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120437257) (lf 8781695141208057757862)) (node (node (lf 7822230218758660702340) (lf 3490145) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879702701) (lf 6375989323) (lf 7315742765)) (node (node (lf 1302559) (lf 10201636888) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 136354006204616) (lf 1153052362061512880)) (node (node (lf 88255274378863047984037892) (lf 14630469649) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 175926021685296) (lf 7181492323) (lf 3195139)))) (node (node (node (node (lf 873787397950718084) (lf 3326221) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 10201333784) (lf 56628003282983) (lf 56628003282983)) (lf 14161633475) (lf 59930430971941)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 136354743648356) (lf 3288703013) (lf 3288703013)) (lf 119311039013001) (lf 128108608659625)) (node (node (lf 1261025489527668744) (lf 3441003) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1482805) (lf 14027448525) (lf 13503584176538450182190)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 6510305357) (lf 3080313))) (node (node (node (lf 1237127) (lf 3473689) (lf 1237127) (lf 1237127)) (node (lf 57727112241189) (lf 139649252048936) (lf 57727112241189) (lf 57727112241189)) (lf 125908377182403) (lf 130307497435301)) (node (node (lf 12013723795) (lf 3195211) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 120410282221763) (lf 136904835670185)) (node (node (lf 102815008792731) (lf 3375481) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 14295916691) (lf 140203773485231)) (node (node (lf 1335331) (lf 14227767303) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 6510338127) (lf 1121531562716496056))) (node (node (node (lf 9887797121271134814212) (lf 3424553) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 126456320278586) (lf 128105521160357) (lf 128105521160357)) (lf 6912794691) (lf 13208337187768711561254)) (node (node (lf 86321931657363) (lf 3391835) (lf 86321931657363) (lf 86321931657363)) (lf 11745452199) (lf 893005) (lf 131407411765419)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 118761551593620) (lf 15906709681)) (node (node (lf 12013887651) (lf 10200743953) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 122610177917086) (lf 140204310388927))) (node (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077023240) (lf 1908841)) (node (node (lf 1677910035) (lf 3375461) (lf 1677910035) (lf 1677910035)) (lf 1466419) (lf 7449862223) (lf 15906726117)) (node (node (lf 6375612447) (lf 12080685108) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 1794139) (lf 679987)) (node (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 175925887369248) (lf 7181459491) (lf 3326211))))) (node (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 125906229469349) (lf 15704662122) (lf 125906229469349) (lf 125906229469349)) (lf 5033746499) (lf 15369789603)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 126458467762266) (lf 129205167022243) (lf 129205167022243)) (lf 110514274869385) (lf 66527500754985)) (node (node (lf 253975) (lf 3539301) (lf 253975) (lf 253975)) (lf 483379) (lf 16040730831) (lf 15906676941)) (node (node (lf 6375596055) (lf 14227767301) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 12765570287405265141786) (lf 1859795))) (node (node (node (lf 565253) (lf 3293455) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 139648178307096) (lf 96218610196643) (lf 96218610196643)) (lf 55531042021443) (lf 13134550210374361710628)) (node (node (lf 5570207763) (lf 3359043) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 136355146301546) (lf 7315365933) (lf 7315365933)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 6789122479188201341064) (lf 3162479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1387141674136125460) (lf 696403) (lf 16040943823)) (node (node (lf 53328528793625) (lf 1187847) (lf 53328528793625) (lf 53328528793625)) (lf 499765) (lf 6510256205) (lf 141303956299961))) (node (node (node (lf 79790579942186610048679940) (lf 3277083) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940892388331929608) (lf 12080382004) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7822338331541218279556) (lf 1062977070777794724)) (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 102815008776339) (lf 3506553) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 5704818709) (lf 17248936173)) (node (node (lf 2886000675) (lf 1106016) (lf 2886000675) (lf 2886000675)) (lf 516143) (lf 6376087631) (lf 69826438225983))) (node (node (node (lf 1679517) (lf 3195179) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 119860189937736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 128108608413863)) (node (node (lf 117110136283283) (lf 3342685) (lf 117110136283283) (lf 117110136283283)) (lf 16040583343) (lf 15906513101) (lf 1062978719843958954)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 1531963) (lf 188021991850006) (lf 17248886961)) (node (node (lf 55528088969251) (lf 12080783412) (lf 55528088969251) (lf 55528088969251)) (lf 139650796044446) (lf 6510223393) (lf 1153061708849987774)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 17046839422) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13356277955) (lf 15772442819)) (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 1053944578930204834) (lf 15301640288) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 119311039013061) (lf 57731139051561)) (node (node (lf 86871553228934) (lf 3457383) (lf 86871553228934) (lf 86871553228934)) (lf 3959840787) (lf 14966972615) (lf 69826438324327)) (node (node (lf 10805829783) (lf 786437) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 120410684874907) (lf 17114800375))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 116559507521576) (lf 783718705347707014) (lf 783718705347707014)) (lf 55531042086981) (lf 128108474425541)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 58829979639883) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973740197) (lf 745555) (lf 16040911023)) (node (node (lf 6509830169) (lf 10201653272) (lf 6509830169) (lf 6509830169)) (lf 4094074909) (lf 794653) (lf 141303956185305))) (node (node (node (lf 6198790635083801870468) (lf 3178789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447402149) (lf 136351522422836) (lf 128104447402149) (lf 128104447402149)) (lf 8412670172896167501956) (lf 57731273252903)) (node (node (lf 29139004497941) (lf 3490133) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 1053962173398221003) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 170428463464470) (lf 117112149942421) (lf 16040927441)) (node (node (lf 11208532131) (lf 15436144742) (lf 11208532131) (lf 11208532131)) (lf 8523341855) (lf 69825364451359) (lf 1720444884026638398))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 58827831894059) (lf 128656283091016) (lf 58827831894059) (lf 58827831894059)) (lf 1035941177349128326) (lf 135805189808295)) (node (node (lf 117110136348821) (lf 3342687) (lf 117110136348821) (lf 117110136348821)) (lf 3288703017) (lf 5436465223) (lf 59930565189709)) (node (node (lf 12684894365) (lf 1089553) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 119311307448473) (lf 1153052362330144944)) (node (node (lf 55528894308389) (lf 13422960712) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 7181475939) (lf 17249059064)))) (node (node (node (node (lf 1335443) (lf 3244301) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 109961363914776) (lf 2751782947) (lf 2751782947)) (lf 13624729795) (lf 57731139264549)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 17046683744) (lf 3020251173) (lf 3020251173)) (lf 119310502109321) (lf 15638257893)) (node (node (lf 1261025489527685140) (lf 3342697) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824099) (lf 1712209) (lf 69826438324271)) (node (node (lf 12819095707) (lf 15435874309) (lf 12819095707) (lf 12819095707)) (lf 499771) (lf 120410617757850) (lf 2039929))) (node (node (node (lf 319495) (lf 3375385) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 126455112319016) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 130307766132933)) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 12175328519692063703115) (lf 16712016073)) (node (node (lf 50031738707987) (lf 3473779) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 6107586579) (lf 131407411994831)) (node (node (lf 88521290514576) (lf 12482723847) (lf 88521290514576) (lf 88521290514576)) (lf 103916332548252) (lf 1826911) (lf 1153058410315186392))) (node (node (node (lf 368657) (lf 3309863) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 119859250413626) (lf 128105521160359) (lf 128105521160359)) (lf 5302198343) (lf 13208364209916567371846)) (node (node (lf 83418980732527781374738436) (lf 3473751) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702695) (lf 7315497035) (lf 130307900137643)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 118761551708308) (lf 16040730801)) (node (node (lf 11476983971) (lf 16644104312) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 140202699612367) (lf 141304358887647))) (node (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082665643) (lf 14227865684) (lf 102816082665643) (lf 102816082665643)) (lf 12101532530700077023300) (lf 9076843046387410583718)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 7449731147) (lf 7315693645)) (node (node (lf 2214846491) (lf 11274616837) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 119311240331416) (lf 1153051262549885104)) (node (node (lf 95119098552483) (lf 14630920282) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685280) (lf 6913024067) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 3162383) (lf 1089541) (lf 1089541)) (node (lf 6912548903) (lf 125354526933016) (lf 6912548903) (lf 6912548903)) (lf 15235375299) (lf 57731139018789)) (node (node (lf 1204243) (lf 3473729) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 139653278580836) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769540) (lf 16712016103)) (node (node (lf 101715094446217) (lf 3457387) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834789) (lf 14027448521) (lf 13503516619794991923246)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 794715) (lf 25233924200))) (node (node (node (lf 1368199) (lf 3490073) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 102266661453876) (lf 26940786663433) (lf 26940786663433)) (lf 117111747322053) (lf 1062977070778040516)) (node (node (lf 14161207443) (lf 3342667) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 129206375243971) (lf 9150634525732254580904)) (node (node (lf 120407194837147) (lf 3408249) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 14698569923) (lf 140203773452495)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 8523620447) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 3457321) (lf 1286289) (lf 1286289)) (node (lf 128104447385737) (lf 128655343566906) (lf 128104447385737) (lf 128104447385737)) (lf 6912860231) (lf 13208364209916567142438)) (node (node (lf 99516071190675) (lf 3440987) (lf 99516071190675) (lf 99516071190675)) (lf 12819226795) (lf 14027432139) (lf 129207851638955)) (node (node (lf 270365) (lf 3408255) (lf 270365) (lf 270365)) (lf 101716906541208) (lf 5570617367) (lf 17248919761)) (node (node (lf 15235113123) (lf 10201735192) (lf 15235113123) (lf 15235113123)) (lf 140200551866543) (lf 139652943790238) (lf 140204310257855))) (node (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 129205167038635) (lf 136353669906516) (lf 129205167038635) (lf 129205167038635)) (lf 12101532530700077006856) (lf 66527500755045)) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (lf 434227) (lf 100949364644900102929465414) (lf 15906726093)) (node (node (lf 2080595991) (lf 12482723845) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 6376087627) (lf 203416228479026)) (node (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 106993846205060452603936802) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x268c3e1878d15ce1804616c99b0dda264a5a2c02700421a145a24c2b96f224fa614c8cf184f1e6c40389469563309443c810312e603e44b68969003e1e7449f880111922e9c4c380ed025a309c0298ab10aad309e612810312e603e443c879d127e2004464893d1016256c5d3898701da04b447f804d12ee20a44cb8bad98462eb2612c879020625cc013802106ae25dc61388290f3a265c49e893f128a202c400880512b6232445b8c23174e261c2b78c24984f21e4081897306ae25dc013802110521e744cb893d127e25144058801100a256c46488ff116e2e9c4c380ed18462eb4612c9830d2211ec5c88451042a19e2611c70d0e56268c5f5c3cb0f952eb60138025175a264c3468627172217ac10a8672975b25a400f8601088619c4321855908c6080429e801c972b1a343438993132e180422186430ab2080429e853b00392b961ad87ba92070d6c3dc48cd96de253a43cc99f17d62b944bd810312e600940118b95119a1e444cb82ff065221e443e887f10022014403885b1206233c61187bf0cfa2f9c4c986b10d66260c60c8976919b040c4b98ae512f62e5446687b8972b0094011835d12ee0bfc194887910fe2004403885b119e2eb461187b70f221e3c4cb89a3043e0f2c5ca4c238ae22f7a610c725162d2eb601280210cfa2eb25f5c99f17d6263a60fc80b12b62f725f5cae512f6009401182ff065221dc405895b17d630762df8c1b87961f3260cc0250042087c3448244982f16fc5ee8c159696158a608c94311a92fee4ae88d095cb040c4b9835b15ca30645fd89a30f1e23363dd857111992fee081897307962fec4c748cd930e2e9c4668805120630425fdc35b17ba305c4ad87bb101630545fd4c198f721efc3c789a30796305a572cbeb15ca0f2c4c78bdd12b6202c47e8c1095cb2fac081897306b60f2c60b87bd182a2b9260bc57115cb261c4c78ba715ca2f725d6cbad048930560768b3298272cd447e4c118cfa1a7c3558c0f932e2f9c4c94c0d8f02302e10386af0c81302622d8656980f180c3c64c0581ce05340624c03804a008c5c3c2ff170d300610386af17ff180c37e864097270e5c1b648e9929623a2414c21f17251ffe03b87ff10512ff61ce836c97f7231c5ef4bf98f121b8a5fbc7190f912fd617f832897e705341c74bf18e0e01aa431c80910c52fbe37e877090bb250c42e4bed96de23f25f5c7ed13452fa65bf8b3097cf009c0128b6297cb110c31f4be3957221ea5f0c5ed0cb92f7e5d3898697bb16fc3e64bdb9796216a5ecc73f0fc52f5e171808a97ab200c4794ae595ca256a5e9c69f0f6d2f4644d8bcf92a621e25e6c6850f3d2f2e4a988fe97932b2c42c4bc7928e2f1647b883e96932d243e54bc397721e6a5e0c70f0cc12efe21f8552977b220c4ae88989777200c4a048439296210a5dcc941128622725dbc6bd16ed2ed60cf83e897671f3427e87ca97630c441c44baf80ee04ec4108845929a21125d6c21f0d3e265a5d5c56309f61f225d4c80b12b61f325d3c02700462e962938548974721f41228ba1900a217a5cfc4c70b312e7621c855297371cac3f24b99927e2e5e4a98950972b009401182ff06520d34565887697271a1c5c8c02500422e3e59f824496c32d8442f4b8d8e1a19ca5c5c5390b252e261948881901222025c3c329170b21e45c1c801170324fc3ce4b7f8a92240c49788cc96fb233c5bdc8f710fd2de64a988c896ef0d643de4b7595e621f25b9c7cb16e324f45b7c95d12b52db659a893c96d7009c0128b698c4e2d9e586879e96cb116432b4b638bda189a5b0c92f12892d7e3e58b5d92b62d6e4058b59927a1e725abc36b111f202c4474b55804a008c1944b3f967e217a5a9c44309512d4634c87b6969f15b43db4b4d88be158c27e8656969723545a4c94312c12d1e2fa877e968b116c23d4b438a5e171c22f8562968322dc59fc805128a1e7a59ec80b127a1e7a59dc79f16172c2c43c486b908e24ac4354b3986020e741924b3785fe087c194865d10ee2cd64ae890896671e0c2ab4b31885a189a597c5ed0c49044e17f895b12c2202c40188771132221c19383f702260d3a596c2c104e52cae321864109d21c240354b298c86190427484469633144458c4b278e8214440454b25850e1ba2591c2290d4e19da590c7230dd12c7e3c8878c963b17bc37686c6963717bc3768ac50d8e253c4ae891896330b9c0454b178f1e1fb43f14b158c1a0072589c281071d2c462b2810314392c3e3c5837b0b252c3647f8b0b92a624fa584c107020a2c02583c34d0cb22c164448b03925e243a580c22104462af655e800895ff0c9457ec1e30c892bee05e878c95f30e2457bc19f0b252bd60a6859295e720144814af182060d3a577c21f06992bb650e857314d12bae1c487850fc92ba64008879064d2b9e3c986090f192b9640588c695a700240f88ad295c71b8c37482bb09c601aa570c82115bf017456ec7f710292b6e3f8800895b3183c26486e695af035456ac00915a70174568c7f11296204a567c34d159b24f4565c95d11052b2626385d70b212b1e1ea87ca958b0e9c3e14ac3885a29a2560c461157f130c2104abd80ee1fd44a688209577208403b4ab99006255255bc93112ba24f255ac41508221b82559c2290ced2ac63c5853b0a7a03b400e8aaf83f20d0a556c0ed0ab1) (q (ReplayFast.packedGroup 6 0x14c456d4ca98b6e1642653c5ef0dda0eac31184db00b9329608b8ca3835e27ea650c1030231327e17e8103193b0efc1a74c9b992e27ea64cc3911925325e2d489f2992b108c2ad4c938dda1f0a646c21f0cb9321e2d489fa91930c4c18a801c8ddf17bc377842f0c45034630f89e303de279c49988ff1192078c0688c81140e321c4f9856d13de1a3c6464c918236323e441895d106d32365038c8b8bde32263768622990f17bc2938c750a92031c1a14c818f661ed46404c8598d2280a640c61518fb026c5a240d18c3e278c0f381ed1266281c2f789a712da023463e89ef0ada27cc4fd842f084e149c2d5805d10261fcc3f8800906161dfa065c9a712da023406580d115a931f6310861f13c607bc4f381e703da254449981e30c2a026c215842518fa1ecc3da8b4498fb27ec6408c7c99071e3c3c64c7d940e17bc63e4c81934e25b4046853318ff00243f887f3102616bc02e4c7d98ea0cfc63dc3910f8531e6183877e98eb0bf43bf461f83c6026c04b861f140631d450586a704ca09ac10a87b306b2279c17f8615013a026c6348775141e1c341e58c77869a2d244434c758c3e280c30a86a318d2283c04e809b00c601843ce893d1016256c1e587cb18e71c346324c718356033c08b47f5929a1fd2637c1ad15c32b8403b4c6d88a2159a635c1030acd31a604e809b00c601843958c658e161dc2417c2a3053a0ff2402c82f01b11b3e08183508cb70bfc1a7461f9192078c30f865b1009135e36786c909ae12ca3fbc6ed1589196e5038c650f66282c3cc893d1016242447f85ef0c2a027404d809700c6018438586ed0fee188c4f784230d76128c132877108a20854386865a98cf1c3c5f547f78f66282c3cc89411006227449e880b121208dc4a888ff0bde269c4b6808d0dda1f0c31184db07560ea402e8c091026205438987110fe61fdc40f887100ee0bc44fd81a907920fea632c5ef0136025c130826b042a1ebc35d8a0b13de1e6449e880b1212317a631c35904d520164648a07013a026c30f88050dd61dcc3bb870d0d721aec6314b3d967a2422631ca0b13de232430f85ef18c31e7c5d2c93d10162424604461f83c6026c04b867d0cfe1a0430f826b141627bc1ac856d0ae6279c4f989df01a62e92402c8ff140e17bc402862298b706bc2f44805940e17bc0f1842318b627bc21689f3100a282c3cf893d1016242430a809d0136018c0308c090e1a1c2c3b94c5f88b6197262ec39307ed201604e809b012e15c435c89df0eea0994135845b0e1a08541ac865b13ce243c17f8103100a22241a84c5b8c92027404d809700fa01ec4d586bb04ca128c11a801b08dd3166132870d042a196262bc6a90ce13156409805c98a71a2c216862298a310b45b3862295b71fcc56d4c4f88b6158a626c9551897200c4a0879c9893034c1934c47894627ba621c0770e3e209c476892c95a32b440044c4196ea189245dc94b11750ede20884e108990ed61db8065076930fe27384e50c7d30a63978c23845a19ca5cac72f0ee92dae3958a02968b0184031809d0e161dda5a0ca730d1e2a7a558c6010c8522de45b8a6d0d1e28da45bc6810d0628b243cc4650ce1217e3c385589053040c4b9801f12d225b45a08b6b00a603e443c897713061a446148987180625ec0768829024e068c01280210f3e2514402885f004e22dc23d8451168a265c12282151282200c44e893d1016256c1a58c2307ee19ec1c88789068120a643c8829168225dc5b58983180625ec012869100421e7c4a2880510be092401388b708f6114423f8517168a265c1758245042a24fc40088ff127a202c4ad810312e6308c33c87731562310a5b5c879172a2daa5d6c6a10ce52e5643c8b4112ee040c4b98025004230fc4c3856f01da2e543cf893d127e25144058801100a256c47f885f048a087c4cb86a117592e564b4801f0cfa2e525a0c87916d6040c4b983571882260c4148879187e261c0768c3f130e009c01280210f3a2d0449e893f128a265c4058801100a256c47f88b70d46311c4c9868b0c5611fc375851718461db2623c969003e180410383430c860c54189843d003931162db8c1a988331044bd8c0310f1310e375862b132531060818973188215bc4c38c3f10f1310643c810312e603e40268357025a03b44c38c3f974e2e0c4644c3d927e1e6261dc96117761e6261cc92f116d2e465b9879896832d143428b40905321e44148b6b980625ea558c67d004a00841ab8977048a087c34b899690532ac433e8879020625cc013802110521e8449f89451002201446488b7174e261c2b78983168a11ec4cb84510d2e1d34351899312ee2dac5c885eb042a19ea414cab10cfa21e44148c2f930e30a66148ba690532ac433e8879020625cc07c896d12d2007c076879b128a201445b8829025a157424c898300a62d143518996905319f443c879b128a201445b810312e6009c010835712ee20a45c88997042a1d3434b86a11326260c5b5847b0bd6114433d4c2588861572558cab1184a21e4081897312d2007c3ce893d127e25144058801100a220c4ad88c912a222dc5d3898701da15bc4c78983168a265c61787870f1614f429d8343003a30740e789a3186f1cac3394c2f985e0bf43c4831112fe30c44d1872b186b19cc1df8c33842a0d32618c3d517b930be1a08391183a) (ReplayFast.packedGroup 6 0x335a6c1c6250c5617c4218490d9286243432c4d81860e0f541b64d7f8b7229121f3c60108ca19da1f2c3e7010a0f926bec68508b61e6465985689af70f742e987cc9af31dec69787ca96932d244864d7788d2140c28887709aeb0b841454b6d8cfe1e6c5b6865c9ae70d0c19f817101e535c61cb8a5e96532ca401786429adf139c2914d6d860e35ae1df834c9ad31ae463a4d6792661dfa583c21f0bea2c1a6b2c1fb0c812f5e01f8bd69ac71ccc6b0c3df0fc9357e17b87330ee9357635586469aaf07bc6ab8cd49ab7275c0454d598032006c18d441d8b26165420e84cc997b17b42f78aa098f331e465e8800903f252c40f4d5796ea0c926aac4110999354e545856d14cd354632b8c130c45353e3bf8cbd0ac53536015802f0ab5249e4a589269a9707ac1d183030649352618083249a8f0bfc5784d458f1e1fb43db4d438d6e347a6a0c94f12b725744ad8c1c99eb027404b845108b633d2464c9711356232269fc7230ce12fbe04e809b0e462fba687c56d1a1d232e4a188ca9a7b1cd43f149019286240269dc95d12b62faa41dc943107534be69789629a7307bc59b4d378dbe1662669c5ed0d06334a45ac943116934d62fa870f110534ce4aa8887069d2236452888c9a630f2c5af4d2f9606195a696c6df071d34ae03c805f1a5303040a74d278e1a1b8a692c971135623243c64d2388b6158c32b8d219606235a68fc09d012e26ac03e84a7095210d42374d1d98761f3218dc31b0f19346e61d87c8993f19f435c8c9e97a71e445e94d1999921f2268bc09d01361bac37687710e46281a686c67d0d0a343268ac70d0f95344e1888c069a231a643394d0f8d622d4a686cb5313dd32d665a87a096a7027404b8b52993f327c32c4d0b862a1e32684c6ad17c9341e355877696f71804103869d0c85233e4678b7b064d34162f786249a071a7431f4d018696197a67fc34f16120d32411c82300ed204e386872b19ca204a67ec45b0acd33ee5cc879899f31a5c31f4cf78d5e278a47ac8f711e932c600c814d196133d625089ee99e71e2c2648ad9070a1662678c099012e0d6c2b88ce099df14bc4004ced8dd61902675c7db0dc133a635d89e299cf281c392877299cb1cac3928a030bea281a646c5ed1919338e4ac888106493386076813099bf17d432b4cdd85fe0c9265cc4511971336e073834499b30d84076836499af32fc3c64cd583de2cba669c1ef0c4d1b6e36d838e99a31a7c3ba4ccf8dd6188a666c0d30651332e4b088879286221a664c961198f250c4864cc583de0c945ba8b30998718243704cc191b223dc445493185fe202e40589310efd32fe00b80190c2532f64698953126532ee04e809700fa26ac031897108de11342514b15935625c43058b1497ab2f544a04b5b8a4e1594468cb5b11a132ce5fd893c98e71a443cf48079002236408183bf060e201c445834e984f309c46c490999660c9a47fc9fb141e281c47f80d10bde18542df86ed0c4a23f4405895b013a026c031806118e61f2247fc7af01a2281c2f786ed0c4a23f440589090d6e23fc4f74cb98e1a195a659cbfb10ed235638687c8900723544018c8592c23072400c1030ac911ce0688a0708e620044ef4b458d162d9c59848018bde1bb464389f30ae215bc50589ef0d1632b2239c0d10c2a027404d806300c232cc385880114162d1433e84730eed31d61ac87b888e719f44fd809d01361dc43f6870d141e06bc50380d10bde16fc3e4895b101623c447e85e90c5216a423989f30ada27ba5a2ca070bde03444fd806300c21854385809d0136189447e880b1212256c2d489f30ada27bc47f87af0ee21fb463a4919834e17a247fc06300c218543858a070bde027404d8b450ee61a7c38688139812280a400c06300c218543858a070bde32145078cad0bde25b404e809b011a19f43b8870d0f3a24f449f880b100224644ad88ff12a22c7436487c90c52324c20184d3053215fc27a816500ba12cc45d8812990b281c2f78615195a19f433f8c84956f1dfc55b879e988f027404b867d0d1e311a65bc79d196b24f4405895b18352e0e5c188fe99671bb45034cb1899a1662657cb85065532b65b386249147259c1fb88099012228a64fc21f13c53266387865698eb1c3441fca0f0fe716fc3e440d1940e078c0688801107222143f98a0b18ea20fc4f181ef13ce32641888343018e327c65689de993f15c464d4c998bde078c41f89e303de279c4f58c99018e327c4ef85710ae627cc4f78527085a15244638ca5901624c463c4c9f93d632bc64cc1e30132025c1a182fd077e0d3c07c8127193e277a640c3bf060e2bc263ac7f31902282a568c2ff0d9d2ae6183834e9107087c32c483f8136025c35c826a900b2ae448047f3970603423f8c67f0f31187e33e879884771c3c32c415b8d1a1e7a068ca0712a232640688a0b0c3e278c3468c9b03de279c0f381ed12a224cc47f81e3140e17bc4d3896d011a056c4ef80ed0ade0d144f78c750a662b420adc0d11416187c4f1868d0f3e251c403883f127a202c4418c9b0a8607bc4f381e71266078c50385ef134e25b4658834505fa31d4298853302060d440048ca504761fc408d87f302b62012658c0d11416187c4f1868d0f3e251c403883f195f031c656c1031949329e215862295a317bc3768623192610945688ca69957))) (q (q (ReplayFast.packedGroup 6 0xe5c6494def925623b46e9c5ef0c45359e1ea87cc991b2a7c51e8c8d1549355e04285e08bbf1844189878c8bb7177c04385da97df020c03f85e096471d343ac86e093b714ec307878c93af067408749d38c1619c24e7c3130f1a075419f49cb86820d1c189820c80a7025c02949c7951e167c54249c38206286a4dfc01b03ba132c37449b99372252a4ddc3150a7a1e324dcc7c3073a291c4dac59f148926ce15486e2935f23642cf8936931b005c18a898c9357019c0a749a9808200fc33d49a58bda268610f899d915219742afc55f06a12666322895d83a225724cac1ef16712636073898986860d0415b820c930b05e440f49818d4a1ef24bec1ef064925e63018539087a25d6264842092e315b44b7c6b10f7925ae37082af0dd125a60d783fc92bb0aac1054953860e0efc10f834d129b2ef41fa494b94b2167c52b494383da2cba49dc2ff1bdd24e63418d56803b262400e4937932224ea49ac9a1127124be4d289369257267449a4921930a24ba47dc97d125523e64ba892091ef266447d48ed932a23e2471c97911ed23764c088ec91b3263447148978f222c8a045c97111b900ee4b788d8805300a401d403192d600c200fc01f112d00b60168bee80a700a4029404f8052013a028c02900a101260478048808f023c023404b811e012a024c0330091011e0198046809700cc0254015802a022a009c01301150046008808a803b26fc00e493b938e007249cc9d7003924de4ed801c926b274c00e492f93760072495c9b5003924864d7801c91f7273c00e48f99396007247bc9b3003923b64dc801c91c7270c00e48dd9356007246cc9a900390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e489792d20072041c083003900f601e801c80bb225c02e4009912e002203bc8ed00ed20ae495882a903324ac40c47fd92561ff23fdc92b0ff51fe649d87f890a324ec4284833927620ca408c93b102123064a68920917b253447148ab929a22f2433c94d10cd20c64a6883090cb252c432485592962152424c943109102c64a180b09153254c6b348a592a62372448c953112120964ae8824912b229444a4841914a2102413c8f7104d207647b881c914f23dc46c440d925e10323bfc9390efd212649a877e905b24dc3bf45ff91f617fa415c8f90bfd13fe46084fe881b22a4206482791561032412c8a70819062e424818a816320ac058481d905a02c203bc82700ed2066412807680bb207402e4817902e01723fec81900b900263fe80088ff71fec00447f98ff20022592c611164933163478cc49aa317b46a84b09806a2c22580c037160136b63ce8a949aef01046bb40c38182030a658c54119612db62f68b6c9b53180c6e94d438ada350a5e0c5f5178136861ae8dac97371e4c5cd43e78d360f9a6b7c35d1b4133563418cd4985318346144b2780822c9a590c60916410bc604982f0836302440d840d78046035a06cc02301b107ce01281f283eb00940fa4225806e0892218c02708612c8e3068b228093008402440478042011a06dc02301b5146e04a851a809700840254bef855636a2291c09d1add11be34b8bee88db01042374469808211a2235c04108d5112e020846c805f00bc22540538076014a078c09d0a4500ae01580f081eb00ac07a40f3805603ca07bc02b01ed0bee04d82fa837302640dc404f8076013a0ddc0990375014601d8050965b0a5459641b5813206d258cc0411631043601e810c821700f40854233807e08ca117c03f045d043e01e810e888f00bc2234213805a084a0dbc099036d08c601f8230846b00fc11a444d805e1132224c02f0891113e017844e842300b4108420d805a0832107c02d041d082e016820a9b1b02646c64dab805636aa6aac4e11aa90ede01783b69be71acc3de4df186a60d3c10a877d18da19e26f7c77b061207cc3124ded835e0fda6f5c06907752d1e26385909267254c4998b469bd3144c28287748a0f1dbc28387769bcf131c30487370dc137965ae8bdc9bc725845ee4de1898e145248fc92f123d377e6e8879c849b09342514ddd989a324a6edc3db0f95376602681309baf1b5c2cb494192821e726eac32510f7250c43d4dc98b9229d248dc953123520863c787e4902b16bc38a80771042253440a8dc90dea1bcc02e4dd38e061b84270863e9ba3254449f4dcf83320e224a0c941128625843f94dcd8dfe1c04035481f903e01da6e5c2af0515361e22d8d8699bf116c66f4dc98f860ebc1d685ad00b9371e16982d1069937161ee8dc38b8a1f326e0c163064d36fe3be835090370174476881a9b7b17246ddc52f0ac536e617f810306a233042b44db7972e234a1a5c34b0f951fd63fa800895bb017456e887097f32fe41c34db580ba10c440b88ad927622b26d9c2c505860d326d8c0c7064d36be3be88009b5b1af42b987be9b5702d40b480f69b5307441084da7809a049a6d2c1d903ae0e1a6d1c7890c06181c14583869b4301342b9812e9b3f040c50c495192a625443e14d9d8ae61ef26cdc5bf1a35366638787c89b2f0a1c1c34d9586220e1a6c9c1e30649364621b863e9b1f20dc08d4d8d831a059c0da4d879b0e195a6c5c6b30f71243e497870d121e197a6c4c52f14e9361e3bc85669b0b110431f4cd7871e0e1c0b58ae297e31c245f840c38186) (ReplayFast.packedGroup 6 0x14e451e8a0d13462a5c2be8301073a0efc2d7882b10ee2204565888f12b20db41b587c3053616b476ec7fd108e0d3c5c2c17f015204ea415ca81170a2aac2d78a0d13460c041ce882b12aa253c443888f1e0520ae1ce8301064e031c2d78a0d13b2268c3e185ad0aae156c2b8856d0846289c53980c9008a3b94298845310560e6440d886d1a920794180836d06d63b7403981831dea353a5c2cb85073a0c0419380c707322a047508a9f0b5e28344d185ad1896156c40b8893088620cc1b6879d14e63b74051894702fe05dc06b8bc5008a046a783c45b043e197a23cc51908ae11e2770c1890b7a2aea5d7c51908ed2d5e2f686830c4d20ae44988b5182211e42f1856282af36b42be8f0714660f544fc898f138a0c041ce882b152a2d5c4aa894f10f6223c5b7832706da1f2c3e68bb302ae028c7708183175d2d5e180839d0f8613745ab88e702b2058c1b6832710f6224a415c9f9131e0c041ce882b1e16253c4478b6f06da060c3e64f0b86020e743e184dd16ae312c473889302b20db2473c5b50ffa2392415cc4d073a3a844fc898f06021f0c62588931056058c470cb85064d20ae26e8301073a16d447088e711ca210c02e839905361bd443b888106e2252409d879b0006001405786871056202a783cdad0afa0f547838f0a9e1b004c4714f0b92ee2784180839d0b5e16fc3e6896112be21ec5cb88911a920c9c1b6836b052e070405185ad102e206c3fe885110da211c0fa813b192601cc13a4f09802624d2783c57d183e01d62d78301073a1f0c2d68b570b7e1f344b0895f12ca20ec43d889111ea2d54193836d0146394c56f8075102d3c16448836c80eb3b74461883300ea05fc0bb80d70bd2046c022851a9e070d3c1b6817f0b5a3b725abc30116ad395e72b80d69e033bf406b4eff900a1f0a77ec0a10a66159277dc00301ad3be63878aa29def14642f44ef58d8a09d2779c02300423282778c4c101e13bbe22186469ddb29fc775c5390aad3ba643f8bc502313b9e22185529dcb35241cc81e515a93b8e29980a90ac93b7e21e85529dbb0c041cc83270ffa028c423813a9b6336c42ab4dad9b5a3aae2d48a969b5b0c041ce83d50b52263c4fc8dad00e6149c2e98edf0f9936b66d68a330afa3b744fc898f06020e747708eab0f953b86180839d0e2e1c6c1668a9315220dac304869f1126225443d89591a9226543e181e319da2a3a76eca330afa3b7276fc96112be21245cb88910f860dac2d885b30d8a073414d881b10da09d276ec9c5131e27e4180839d1dbe2ecc755c96112be21ec4488eab07320db42d88edd1086315276fc301073a206440f88471dbe1f0c2d885b318aa2d5e1cc829b16ae21da76fc30112aa253c43d888f1dba0db26d6ca3306020e7454a8ea1151e36b449f893d172e22445b787c306d61f2c37586c304da1c3476886e31525307e60f894e9dbb0c047558327019a04ea76dcb0310592eae2e88baa9db313ec2b14ed78ba230545fb4ed58f2219ea769c5bf1d613b46300860315223b3e3878a929d9b179c23f4ecb83ae0a22764cb6f18613b1e06a80cd18aa205c56d8811043201241224eb787263ada75dc5731d750926047809304913b161b68ec38266164a760c2c705a2090a2d3c5a715753afe5dd88929d7b1824371486b827621ac13a4ebb8d621eda75cc5731ca93ade0698ded1d6b2f441934eb38c2209f43714eb18a4e1592757c39303520fda756c10314213aae180839b01aa0c9a754c015002200fa753c86715753a8e30086fd1d453a963008ea38d2e1902750c1ef0d1a2cec6a44e9f83de18aa74ec50b1aa93a6e2d5836c9d331c5c3e545ab912a259a2d3c5ab0b4e2b7a1ccc30107313a5e295852d15b53a5629b87f89d270f1468e4e91940227345704e8f8d2229aa746c5fb0a6a22a2745c21d04322af2744c70f1a353a1e321863f0572082a742cc3f01e10e661cc8e8383d60c92740c8bb18a939fe1ea8e369cfb006c0e78b289cf720244b34e799ace0f5410f8ccb1c6d39de10f8e369ceb0bb45704e738d561902738c3d5069d39be2fa870f1152257c3e44e6d8a2211a2735c6010d321e443384e698a7610f42104e678c0218fa732c50301e1398e1ec83d715c139865c289948ff7035c3fd88349cbf1a7c3dc4e558f22395272ec801144d396e33e86249cb304dc56a4e579066205a38fc92d0e3d395635287b69ca7025404885e89ca30bfc4544e4f951e16e454249f793ee0054008801311b139364058b589c970c1c4544e49860222a2723c79d151538f63c787e6827338f409c4e459152257a721c95f1acd39062f688a89c7f29dc2dc8a749c7b211455d4e3b8a5e159271cce390b7e17245414e39952e16e45464e37860e0d3271ac2790dc938ce54a859f151538c6282850f094d38be1df8e2d872e0fd2715c28719ad38a652f8e27877e0db2712c48f092a1dc2711c93511da37744954e21820615a270fca971c3b167c5464e1b953e1a3451e4e1997e201ac22286449c2f0b8417281e09c2b08b433d4e13850e37343714e119b9a1b82707c0890a163836374896b0511382e35086709c13143c28584209c0f06740864e058a1e11b211dc5f50475380e549859f151137f66fe8e0195521bb454f4dff8332053a6fecaa91ba62a7a6fdc07d00f217826fcc47313fd37de65e8c889beb)) (q (ReplayFast.packedGroup 6 0xd6c7eec0ed06813f3e03380650e153f2e1c883449e63159c774cd210cb90fc610f810308b61a240228c6b11ae236c5d08841111a091c08d83f106a531c620c850308d9233e22e845f1579218e2b388a911a5204607285568ad705142cb4115822a2a7c7e5842305fe0c743c88aa50f561eb43c18781102229cc22d856b06ba28f410f8689119e242c431880c919f197c32e870d0bea2aa437e8f308ad70e9c22d82ff063a289c081856b1502218c46985671c4214bc2db8a8d1e723baa431c3a7179e36c2408cfcb022a2a7c221880d9d562a02327c9550f8515ae29380d3119e152208acfcb08460bfc3c88aa50f5a1e0c50689d90bda218c1ae8a27074e040c7e7832710fa21dc5798acb17f60d4408a86230d02193c5398ee9101a3f147bc8a96822b1e447e5842310c60d74513810305fe0e9c3c187ad154a04547e7832710ee2b2c7d78bcf113621fc5e28bfb03e207a411b8a0d13b2268c37b88111dd229cc22d8c6b18e214cc2b54ee98f223f2c2118863046e11c40258ee89fb7103c2364ee98f223f2c211886306ba289c08182ff074e3ba41934fcf818e034c2ab8a809ef316f4710456b914e17b437b881718aa1fe4298845d0ad6209c27a8fc510e722a4442411582060e9c11b8aa50bda108c17f8a0d13b2268c192887d10ee21fc5e78af315962fec5e2889b0c52189c1a88faf069e1be437b86810c9e08841e488110096045456f8c55157604640648adb0a62103427a856a822b033c0d5811490230e9c407881115be21cc0d582f107f9218e55285ed0c2a0bfc50689d9147a087c0f7868316ae23f44838b351596218c646865906a2091422d845f1b8e041c0818f789f970bfc18e8791154a1eac3d387850f023f2c1ae8a3d043e3f3c1d3832510fa21dc5d08b0315960d341de83bf14c63f6c54f85ed12721a0c37582430cb20bac386876e9fb7190c74381ff12ba0e1c1c7816b07753f660818a269f9f078c0f78fce95d32ba44424fcf8c862a7a7e5c7830f5a289c7e581030f222a943d58fd31f9e154c5404fd7877e298a7eac78507120e3c15683ba9fa70bfc7e8c3a7064d3f3e293887710fe2fec5e285670232114422d8043094a29ca7e6c389055a0e3a7e5c0c701a6156454042c98592071c1394fc997620e3416f8dca9f8f081c3204fc3874e07bc7e14f9d8bd61e1c7ce86229a670f2c17f8d3315893f161a78faf0792207a7e1c90110f618947e0c77b06493efe26984309f033e043114fbd93f6004c00889369f7717cc181884895a707a45694d3f8c1234fa7dcc3ad0df21f0a7dbc5f3060622a27dac03915be3ec27d9c60b0c1a24aa7d8c4f903122aea7d7c34f059e0d427d6c53108a6159a7d5c0c9060a0c9a7d4c04d09493e9e31c863b09d538363c48e0c9f4b004c00a803c8b9b17345fb4fa38d8a0dc27d0c7230ce53e7e29887f49f3b108c2a94f9b888a33e27ccc095011e11fc4f64f978b9a1f227a8c4231ea13e5606988e096172c2c193429783820a5c13a4f93838a07d2676c1e319d93e461668aba9f1b224c4b08f8c9f1f210446d4f8d86d61b0c3e54f8b912a25627c4c527145d2d463c88b509f0f105c284846896fb2df42a44f8588b629927c1c0c70a913e06579882c9eff07bc1224f7d849207bc4fe4429885211da7bdc039006a159a7bcc81f0093203402445ff89b62b52004c0090bfd3dde22d8f758cae1de42b14f738f221a7c3de4f718b5e16b462a4f6f854a1f0a7b6c39f0f853dae37a87c29ed306bc1fd4f678bf2086432c4f319e621b8a7b2c5531ec710447b0c4e108913d7e78f855a9ebb0f146f64f038d363c0a7adc5a91501217e2b686b10886217c3214f5988b611da7abc811102d3d560d780d69ea7114c79f4f51818e156a77ac2c5048d206640c81b0839b073477a4f4f90f60c9a4b7c57312dd3d362d48a2e9e972e5c4424f498c82191435884469e8f2f8c1934f458a7238e27a1c71908b234bc5fb4f418886156279fc5310ac53cf62938562930315cc4c04f3b8ada3b9a79ccf1f1715213642685909e6f1bf431f4f359066035a799c95d0dcd3cc64ae86409e5f2e141b64f2d878a3cae1c98dec9e5318443c64f27808a11ea792c199018921360cc8596903320644264f2389b217a2790c4ab0dc13c7e0b480b500553c760b4855a9e37224444d4f19843e1e6c6e0cacd1c6d0e6e180839b1b813c2e26e8ade9d6f114423e4b9386023ada4dac26d0dc501d603a8a47136a01d45288a470afa3c2c4b0895f110e2e5c448830707aa2e4c78bc39f0f860a6c1b54b9387aa16bc2d689e512f631544218307069e2e145c94f158a32115c23e4f138df2250a738c3071ce13c461e281569e1701d47858a509e1f03940b94acf8d0e087c567879a9e1730c4523458189be03c20abc3971bd904de4f38011002a004c47d407582ae387c0ab80751466167c518407582ae0c041ce807515060f5409b8877111e160209bc3d51e160e746a48399132a078c0f28a8f1e1e2a0c4fc898f138a0c041ce836713721bac26e85a5102e38e43e6852f12c2257c42488910bd60db432081370d321fe42fb8a909e172a0c7858a949e1f253c5b78e390f993c2e1ce83010f3a24fc49e88910b032dbc1b685810f993c0e3008be480eb055c1ea8dad183e167c2a180749b5b167c415c5a914e9055e6d681571502) (ReplayFast.packedGroup 6 0x38407389df026e06bc1d38ac50796447683583f6a23710542265119829a165a88bc23504c9327e5a48c9ea22b116c6a8511393f61e043db878700c61aac35b910f0aa6325a673c09d01361bac3768ce6a2231c94503510f882a1122886cbcb11a5442e20a90b8a21301846b482112179441e454888515e1441670380c495f714bc722907a817f02fc57d50ff8f2e440487f83611936026404b807901da440e0948557017e043a87fd0ff2203026404b8079016543fe65b8a0f00f601e403e8357026e027404d872b0ee243f637590fb874e377a5a9c69b16a53b7e29d8ede8cf31e0433c4cb7a1ee32da87cce2113bd02ce09781310166043a67bcbfb16de269c04e809b011a25b422d8c4f0ad23dd43bc85330a621c3438787190f9a197450381850dfa3a2c67b8770a1ef16fc4fd4cf58a3617a2209c07b00f201f403189f30a4e158c67a844d076e104c2cd859113ed43d616988cea1e703b42ab50f18ef60ca27edc4a71fb612a2620c68f03de31044ca4b7f8f262dfa2afc77d0abd3d8655a8f60a1df298c69a8a5ea1db0a1c37350e586860cfc0b890e4a1d70c4419f90e987620ecc03550e78626181c1a1833f0c82190c0b884e921cb0aec0354bff8cfa2ffa871c3df050a1cf4870c7eb21bf1e0437150dd8d4e2dda7f6cb3517f63dd42b185690e321de429885331fd93dd659a8bfb1ee92496152832100ba315445489250c32071437d85fb15b5436e2bb804f09453a5630386448a6b14d474a50d986223f7209cc5870302056409c50d7920221ec7e08626a1ab1a8c869c22b0ce5329e37b8ca6a1a3179480150cf8f962ecc83882c71575383618a86090f0a0c4c4d483111c1a105c338867b219b1a8c11750cb804e009431550c980ba249437d50c78c323f027f3c5391fce2e2a862c53d0a7623e2861c9df0026005400888f8a05b0bfc8164c7185fe0d3207ac4a918e2129205cc0b901e943060b8802aa17f0d341a7821f0206288285ec09b012e09943da8260a177108c2ad81af0f3a251c5e280c721253cfe2008f3e9f4b01ec03c807d0a4a14e42b185b913ed002e0058fa48e07002c3814ea980163aa270cc00b1c31384e0058e129c57002c7154081801602025f7c00b17dd38460058e1080ff002c03f403d801600f2041c00b010500fe005803e8083002c02049a9801626a25f8c00b17e1335e0058cd69b9b002c6e64d73801635ca595c00b165501ae005806a95c7002c5714405915216bc20285ad0b5236d285cc4e9089142de2e487c8a16b15bc01550b38ade04a2858c4e10995406e156901aa15f05ac0a750ad8bea2122855c2ab051142a617f8b3aa14f18243c9867a95a70d041a28359041910be217842715a54296005803f008219f433f88f7214718243918674a1432d3422e84b7104d427e2f681ed1286427484f50978ace13e42b24943965e250c84b509f9d162aec12182a115bd427610e8ec10cb1426e0808565213305f408b41ed83da425e0f38ad4a12b07a41818328a127040c08b4c2b985615225bec52701a62df2848c6090e72405a5bfc7350fc92df6347842d16fe2df2847c45b211b14bc2dc8562a1170bbc0f68242a1130e4c1808938a10f173c3e650858e4a1f92067c3af019e0caa2e8c5d117ed41fe297907e96fb07bc5be877b1661420e38787caa10310942f88626a0ff17242b2507d879e2b8283dc5c90f9941e629785b90ac941de2938566a0eb164428986e0a0e71cec2eb87eaa0e305ec0be87cca0df1fac3a687e6a0db1f0c835cb9711350b0e16782c2839307240df832485870b0c1fa452d861614b4454506981422b527fac42d1fea314a6f8c887182237c2833c3bd173541960818352a0c710bc830c4dd0c45417e3ce8e8392b624f21d1c3a31d0541761ef8386a0b70e8c1929059853a0fd282bc39107110e961d281ad200541563518672a0a73d5c023505189f2195a827c2e707d1413614283df071d412e1d383cb05fe25844b3887b110e2024192834d047241261d383f4a08f0bfc1e48107069d41161d38324a087174422b85629a9b0e9c1fb4c5d877e31724c8c81f001f21bc178400d8d4e1ef2005c991001e00340058d4ca08316f477b503f8d720d7a81ec1192077323c1a84b7d83de1a3c5be4f479e8e1f0a81cc715103d40de1ee834f030e1f3281ac6f709b63a7a6a6cd4d135d40ce3ce90319966159a817c5390ab540b62f68d4e9a9b003c006800b0b52353429c801c89ef13dc815c403096540a64468350a04f1e0c3f15025820e1592811c5d90b214086405893ca03f16444d74eaf87863aba6e1c3d91b8505761fd815d07e940760b2815f07ed406e1bc8288a0330e746ef5017850a1b8a6a6c00f001a002c2d48d4d003940561e5834c9a7734ec49e50138a4e202a808c52f10152cee59d8324a01f15d4096500d8e5a19ca805c68d03de32b2804c19f03320e2a803c12d031e043a802c1af20070fdc800cc4b11393ffe74b884f03e53ff63388ffb8cee1cbc1174ff98be217cc56d4b7d885a2cc4194877916f93fde1ae87ba9feb1de42a449098a4e034c48488009fe704c4096818f036d3fc610a8db89fdf02241f14fed8cba04047454feb885e109c56a4fe99016253a7f3c50b0b2d3f960cb83e29fc7064c0db4d0583e23412381c7050e0601aa7f0c21f0bee0d4408287f89fbf)))) (q (q (ReplayFast.packedGroup 6 0x1e32477c7ff11de175276cc4fd1db12eae5fd8b6f17552bd62a08af49fa308041a24ec7879a1c6c3e540cb885a1a2c6298ff50f8618ac2f885f30b620a8c0654d2b818234ac691c3170115347e1cb87c299d30ea41fa4cbb86220d1262cc3cb15e123fe2648590907f106c236466985420fd2330c3bd1bd918ce04e80970886128a316c14d071910be217863314161e1c0318c8713e6154c33089ff221e18b433f8a03197619a2316c63314162d9c0318787085e321c4f985530cc2443c4ff8415084618b42f5807b00f201f431386230dda281c30486110116039c09b8d1f03de33a2330c7870aa618cc5058601140634343cc89451606198236ac6ed0c4918b621787870aae326a217c07900f601f43c3862d00c610bc3018605099a16444fb852f0c66282c3008a030c0e022c503879d0b4224fc4a289f312662c0c330855b01ce0bfc09b46618c66282c3008a030bd6110c4f7868508b6195c38688fe885f01ec03c806100fa27fc36a8d230c1218443078a030116027c3308137042220fc62c89f30b6210ba492c39d064d10be3198a0b0fe224fc5cb8fb9179e2de47e880d30c66282c3f8893f16f22f3c5cb8fb91fa2035429389451742269c046896d124a10b4213842f211a3b1c4f1492581aa2f2c2f589a7011a25b431189250c4d3f4629389a7011a25b484a85490b663faa62cc07d00f601e4330813700c2348c3088211107e18cc50589ff0c12280c3f8893f0c1e022c31687870ab602d45c589f70bd614bc728483f93fe18cc5058d230c12280c3f88945160624fc5e586d50bd6027404d809700c6108c88786230c4e125437581ef13c631643b8466193fe18cc5058d230c12280c3f8893d16de24fc5e5860f0c22022c36a87870bd6027404d80631fa219842ad8423221e188c24a86eb13f61dc43868725107d19863078611011627fc3048a031fa218b43c4807b00f2018402f807d00c627cc88d90bd041a198285ecfd10c5a1e2403d807900c2017c03e908d03c619861a283b90cc21e1c57a508d8c66282c3f88945160624fc5e585eb013a026c04b8cad16621bac4f786bb094632e43b84fd18c5a1e1c03d807900fa02d407385930cc227ca6d1c2190ff134e65e783af02c60caa691c6d513fe18cc50585eb140e03443768cac8dab27fc3198a0b0cfa19fc50186090daa1fbc63e48ff813a026c031910f0c5e18c43b846698c66282c04e809b012e19f433f8771094e19a4501462d8c5a283c319866b996e282a316c66b00c6018465d8a030c5a27bc691870b0c1e18440458633141627fc33f86eb0b6e17ac3cc893f127a2f2c5cb8bfb0c46108c79f88ff13f5348e04e80970c0a1ab43188e05094532ee03080630c121804385462d9a4619ac65d809d013618b43ba870d0c66282c34285b70f3234be4a2893d16062fec7bb4d238cd61bac3198a0b00f601843ac87d90daa280c3428799127e2e5c65d87c307220e5c6d189ea997718cc4fd84710cd61e1c03080630e16443c2d486110c1e27cc04585530ab62c56070857a8dab18243008c688cd732ec36a866b0cfa16dc3c38c8713e6154c2ad863314161e6449e8bfb127e2f3c063847100f601e403e857b01da038409b8b151406313c3be8fd099771b54335867d0c66282c3c3807b00f201f44f786ad0d421aec4ff8a0313c6321c4f985530ab615bc6fc89df13f61e64308860f127e022c5e580e7026e07bc85d8b5691ff136c2388787011a01ec03c896d00fa16a42d789f30862156c07388af026e3ee402e46d5882a108c3198a0b0f0e17ac03186d513fe446c224866b0cfa1a8435d84951406278c2ab87f1127e2f2c31186270dda07bc50389e70c22039c04546d58c5e19ae04e809b0ee21f5c3bb4633813a025c03e866b13fe180430186050c6627bc358846d094618c436a46338c6627ea330c5a113ed18ce33589ff0c02180c35586d50c66281c50191130bd6027404d809708b619843ba87b30fda09ac50789e30e1e1fcc3448d2e8cc319ac4ff86011406116c30186ab0daa18c431986eb08e2181c302808b222617ac03d807900fa1c343a388ff026e2b144aa8cc70cae19843448215223d23fe3c38781120615dc073855a8dab027404d807b00fa1dc43bb87ed0e8519ae88985eb00f601e403e80630c2a19ac47f8a03193615b489089ef13f6031c6fc845b0c22183c04580e7026e1b5465d86b91a72278a36ac07d00f601e464d8063222618548908df90c22183c04580e7026e02d447f8a030ada27bc22d89fb0f0e1b5485e859711fa27dc5fd908c9977027404d87710e1a1c9432b8a0f18cb2c0c4b187f2988f149c69148ff8cd6185488986090d3e31a447f466b8c2a444c0318c470ada27bc88786810cd6280a623c67d0c2a027404b8063223619ac5018681197627ba335c67d0c2a444c3c0809b012e18243068c650cd619a462389e322121ecc1344c65813a026c030806318c932ee65d841b094542f6501861100c20c7430a8211222601ec3758cd513c608d485e51218f0e15b4887855aa23f42f44f151138f0e321c4f985532226027404d807b00fa1fb488f89ff0c02180c31786312241447e88989fb0fda283c3c38c8713e6154c20a855700c6185422486b722462c5468b911ea247018c3c38c8713e6154c20a86151a861122890c7430ee1447e03d807900fa) (q (ReplayFast.packedGroup 6 0x4442098a0f13f6269c04681af00c21e143c78a0b020619fc3cc893d128e25245fd8bc51012045c41780c7186e279c1a1834506ca0e4411b900307fa334416283c910de207c625c45f1ef130de03089fb0826283c3c780cb1406282c33f8c9b1a4a17b470690bb0c4501860658c9b1a4a27ec0d7842f011a01ec03c896d00fa01843c680d1026e07bc0f881e9074e422c2d685af15be21c4668889d10f630dc1ff8d2b0b2616dc6088c4b14163d4c6a189eea11727ec03d807900fa422a692c9fb00f601e403e912a81a327ec0d7831113d60e5c1df911d0f8501862098a0f01a21c9464d842f00f6018403e80630dd61b8c3708e0d13ce3494265801b13b60c441444d25885e14e42648d249c1b104c5078ce70fda282c4fd861d0f32252440486f70df206bc046896d03de0e9c2d78c7e9a2f06bc1d38cd187ee0ff416282f098ff0fdc1fe8adf058a21c417840d181a2281c3768c9b0196280c2f68615013a025c03e8cd113de383463f8c7d0cfa345c3114c7f8dda032c50185ed0826283c3f68a0b0cfe31fc3114cd1940e1bb430a8c9b0196280c2f689fb00f601e403e86810c46108c668912b8a72422e2cf89f69a2f108c23684a098fb104c5078615013a026c3ba872518f931fe4fd807b00f201f42d4859f13e627dc29c90ba986f27ec4d3808d12da0e9c7d58c7e8197032c4f786a11a2e30dc06589ef0826283c3c981110c2a1cac217809d012e018c33884630af211342544e0d8a7610d46684c3793f6345c5058c370826283c3c9842f00f601e403e81030f3a24f45658bfb06a20bf43c6853920f227da6fcc2ff06a1345e2098ca3141d33466fc855298d303fc08d40fba2562e2a065ccd1186e104c507879302221854217809b012e01ec3958ca314161e8449f893d17962de45cb8acb17f6422c4f186a318d219c468b8451228e03ec0f1826b06c638348a680cb13e545368a88ae681f7269c046896d0c56189484087c308561dec2f983ab06a2315407d8adaa28f0ea43e1508b99a2104c5078ca314161e844a38bc5128a2e844fd81af186e0114845811b023a091405081ef190e27ec046896d0b5a16bc3fe883501b133462098a0f0d16282c651c7ed19a130de2098a0f0f2610bc10a8ca30cfa30da651c413141e27ec8a389ef042a1e4c217914d0cf619cc22886a30d3e278c5058217043601143cf8945128e30e45e2847d08f6146421291531946046a8a9c9a7011a25b407f80fb157945467d289faa29f17cc0df8624a29b104c3958a0ea297006c2345149818e40ba8a3c42f0826283c10a8bad8f261cac5d651458e361f2c1679130a2871bdc57051419796188a89fc55d0aae14ec2244bc986a22f24122513d816e1e3289dc019005544e62b88f72a26f0a8415383fca26b0a7c1784ef78b863bda899c5ef195944c62f68658a25b14e44fb4e758dda17bc6498625193f0e440f1833e921b073c10647a7879617b4341821f16921962209c41313c60f2c4fd87c5013a026c3d38e750dda281c48687710ee619f43f787af0d3e1ec435b8a0313de17b410f8c9f0e321c6c64283cb134e026404b808d12da221c663901506a61974184830b01f2115409787f913be03fc4114c9f8d3e327c5014e758f4e104c4f183cb00f61f1403c83e919c6279c73a8a070bde44b43e5895f172e246c3e186c907220e5c1368d9513d544b63e2809d01361c3438787710ee6280c34f87ee9ceb01e403d807d13f6167c4fb841313c6338c4f387a707961f14217809d013624343b887730dc21fbc26487a311921e342d4853913e51e9e20989e3079627ec30a89a7011a01844b680630dd61c2c3d38a0b0f3a24fc49e8949172e2dbc40487c31b8a306c5d981650b5a17941d48e7507f51e9e20989e30dd6338c4f389fb0796243403c807b00fa167c4fb87c507d21854217809d0136018c3d387750d6e16a44f98539225a2324224878d225f1ea42a94ce383de0bfc65bc3a719c62b123d3c07900f601f44fd86eb0b3e27dc3e287a7062632dc6a0cd410f8532de1c883971b2e27aa486c70d0e461f2c50189610bda1a0c10f890c8f4f44c4217912d119232dc3d3878ca25b13246fd8590996f27ec045898d192d104e30a89fb085e027404d809700f601e4030807d00c6104c3868cb714161ae43b886eb0e1644b44f3835904d244bc11a8e0d0b3e27dc58f91318a8214fc045512d879644b44aa8ac4a25f026c04b826b039e09a2895c07900be44ac00b8287029d44ae03d80610116053414444738b76306a209c4131a62282a209c3cb0f961ae41e5809b012e01ec4b088871822104c87b912d13ce0d64135826903f208d4895847313e544b6443809b012e0bfc6388af1042a277c1ae8268a25733c44ef8daf15e111ce60886b90a4e44ac2b189e708a22ddc69f8472a257221c43d809b012e0bfc638821504ca09a40f1835d199a277a209cc110d721f1430a89fb00f201f43c885e1140616fc2f6912b0d0227bc6a189f30a4e2004209857313bd44ae3c88a03198e304404e809b012e3ddc32b865913de114410a84a70f5a09a2894c5bf15e233047105127818e0c9c07689e695bb2b74178512599e2277a891c52f0b92313a890c14d1715447e3758c7aa2271f340c28564a2130e446ef4cd1813a026c3958cd0a17b1a643dc508d88b63fb44584ff58a7e) (ReplayFast.packedGroup 6 0xa7c046806113fe081c464863318c703b460fc357068518ce03089ff13f618cc04c8a031a1a34944ef87990aae031c5c3c947178a2d4e0d790928c670a7c464806113fe023410386330aa244241a2463380c227fc0468207085e1abc321429f8a7601844ff843d0f2e023421785530ab60a7c10380ed0c861ad42bd429f80c227fc21e853b0ab6031c2a980190132280c046807b00f2017c03e8137005615bc09189ef0d0a116c3cc893f128a2f3c58186af0132280c046806113fe10bc04d80970c8609a40f1821521e2197204cc08d00c227fc04c829f003210f429d8633141601f403d807900c227fc5bd8137085e1a7432181e30ab6031c5c3429f853e1e4c04c808d00c227fc34e842f00fa11a43958670956711a4559429f9a4a0a7a4f3c95b13d60c64691495b93f622041ea8c1e853f283c046806113fe1a7404d8097053e27ac3358a0b21ee359c4af8b971102279c44bc20718c522061ce87c28cd70e5c6ef429f941e0264046829f0cd618ce03089ff00fa18cc2ad843d011611a444b463380c227fc02f86330ae215445bd802a8c671e4403089ff0d3a017c5fa8b7706ba00aa14fc07900fa178414f446f8ae20d74880429f93f601ec03c807d0b3e44844fb4099811a01844ff869d13f610bc03d807900fa343c5a984430c66282c2b7864316f6114423189df03c607ec09b808b0f3a14f449f893d179e2fec59c89eb0632104c50785bf1c41023603089ff13f610bc03d807900fa018c4f1808d0cfa0264501829f14161a444f7863308de114423184cd0f3a24f45fd8fa50b3e27dc2c885971bf634ac209c7930f190a7e4f1808d0132280c6518a0f0f2219f421790f7053e085433986770e1a11443e489611822256c2b890f8853f023433e89e30132280c03089ff1a1e328c50790f70f2210bc03d807d053e1c347358673229608ba14fc9e3011a02645018ca3141e1f244b0888718220a7c2b889df19ca388214fc9e3011a0264501806113fe328c507867d00f601e403e8bf511020d6c09b8243879631c204cc06113fe1a1c3448a0b1a1e27ba046c9e313f6269c046896d0132282c2098a03043e1e6c49f8945127a2e5c5d08b0315960a7c32e87c30ef617e412185ad0b5e3f8440b429f8f3624f45fd8acb128a2c0c10f8cf084870a8c14f824299e3114403089ff13f6269c04e8097011a25b42af845b13de110c250856f13be200408185c106a20d4c3bd8309061643d432c44138826283c395807b1a4a104c5078793085e01844ff878d0a96325e34b86728a97076411744138132282c3cd893d16de01844ff869708261f1404e809b0e1a1fbc3ba44138fe627ea04cc9e300c227fc217807b12b6104c50186990f2202642288677192e152c1178ce783b21e32672c55f1001325e03089ff13c6104c50186990f2210bc04c84510cee01ec3218b8d839e08ba04cc9e30826280c3c8806113fe1a644fd8d0f13de02644ef8045085e328c50785bf192e11ec211864303c6388446b8c111742258412287f3042a2e3264bc9fb0b7e22c45fd8e2098fb40a4489441380c227fc3558d0f13de116c04c89df008a27ec04e809b035e31f450787ed0eea1c34672865712222f142094c7d93f606bc22d8045134e02344b685bf1fda20dc458811d08f634947a84bf58d321e443de495b80c227fc35580991103351450789fb13c601844ff8d0f13de277c02281af0826256c41b44138206046a04cc07b00f201f46788571026e2b141d3895510f6026417f912680c3104c5078e0d0fda383403089df13f622042b88c96910327ec64b8ce700fa01ec03c8eff026e31f470686b913c6104c5078ca314063354483888103de1adc30a8063227e031c5fa4eff9c1a01844ef89fb19e2325a673cce71c1a104c3f68a0e9d9b074410640998132025c03c91029c1b3b34706806113be10bc77f86ed140e42ec591874d0eb218544fd912b0b52349484589f31ec244b62b78556a25701844ef89fb01da325a88ec0c7068d422e4fd85a91a4a27cc076855a9d9b01ec03c807d026e42ec77f8a0b074e44740f789e30d7627bc310908b0f422524404894518721bdc37c806113f602344b685af10362b7c43a880f19a2011c766511da116282c3d0893f179e1bdc37c806113f602344b68d39064a0cac3fe83050b5220d406b5111958a04da87fc2870dc542ee77f8413141e027404d86eb0dda44443b84eff9416422c3cc893f172e1f0c2098a0f1416422c3cc893f172e347c4f583a713ce0c4477f508b941601844ef89fb0cfa19fc3458a0313de43fc2b78c969c1b383433e8c7c9c1b282c70687a119ce24fc5cb8d1f13d60c442098a0f1dff3bfc5018793085e34943c64eff927e2f2c4fd806113be2cbc0f18ddf072216a44f98e5b81da0d12706cce700f601e403e8dd9826e37461d38d439ba21e62327c3a71f86193a068c3bf1571032e1ab856f01da3762030cd4319ce032c501806115e625143f88a0b0826283c03d807900fa383469280d1074e04da068c78f085e03443c64e0d9a86339c77f806099cf104c6738a0e9a87018457989450196280c2098a0f0fe21fb45054d2593f601ec03c807d0b52167c89689f2986f0efc0ab40619936104c50780610196280c2f68c370fda282c33f89fb1a4a42ec5b44c378826283c6738e5b18f901860f180cb1406))) (q (q (ReplayFast.packedGroup 6 0x39b433b517f840219128bec3bf06d545ee1418012a2f319ec339869b08d145de34d809698870cfc66c83448cd31f2c5d98c428197292c53d8a371442032c53642a7854e19a282cc2a320b145d61848217202945ce13d8386a2e31c9c3948010a2df45bc307861111c545be37086e705c21c9c786516d81c244b2872d0e5146a1a1c54c50e58cfe1a3451b405f80be4392875c05f21d5436e02f90daa1cf017c873470380be1c0a70cc05f1c31384e02f8e129c57017c7154e1180be3842009c05f0025004602f8010802b017c00a4bf180be2fc266bc05f19ad373602f8dcc964f017c5934b2b80be2caa027c05f009d014602f80509633017c58c406b80be01aa571c05f15c539362938e4ca2d719fc0f88b2f054e0c928b4c6a10e5a459e2328674a2cb017c0318011002a004c0208674a2c717b433f8622a2c31e2c29d853d068607e401e515f81da05bc7ee878b0aad1b562f786d4a2bb18343058934a2b7181430389349e13017c00a8f089ab7017c2eb85d91ab5352e3fa8d4b15bd45663c384e90ab5455e02f82071f8e190c27490e4a2ab2cd456590ed0ef60d428a9c21f152145463c18ee6a29b2d7483d50e980be43a28a5cf1120d6347a895c60b0c1a238a786c05f002a3c326e7c19f1b9d449e22c851908f944963c287890cee274c172822ea2231f3c6649130a2171b9c37082e10511440e02f80130022005446e50f58dc243d437251018f021f7437050f9877e33fa87bc05f0e4a384437287e521eb1844878c2df051100363c8800ca1db087c344865c9a4334842b44f258f121e1c0ce8f24a1ab142420b84caa177006c262828aa1571e443538672a14f1d043f54d0f832a343a845c5ed18a523962f78c930dda1c5c3128ca702ca0a8c3fe8adf11ca2aec2e285cf0b69415e34d8672a04305141c6501b84fe1b8a7dfc70f1499320e35d8c8290ab21544274fb3843e08840f94fb19292202480e4fa58e621f8a7cdc21522613d46293830720413c4e280858086ab0f5418383549dff042403f4ecb85520bea754cac71d23233468f4e8b8452099a734c2b7070d072e0e582749c2b315443282729c1f116c3878d509c1b347c4668d669bf72e5c68f4df78e1e1e9a6d6c4c908d1366e22d86ed1aa134ae22d86811aa134961838a3e9a47296c0f78a2a9a1f02ec0a74d0d942630dc51f400b80be00440054d0794f634162d48a9099ef36b453b85a1150533c61408386999b0edc2c84ca382e20eea64dc5271a9e1dfc22f845d111a33fa64cc2ff0206034c0d78af1191e045a574cae915e1321e25284a709ca1132641c04d04d131be172806380be018a4d2c68313492f5e18e8bd692130bfc4844be38d8237da378c6f11a0919e602f816900d519d633c867483db00940f648cf8072233a5ebc7c500e92e8e01b8e8a937f1e244df4b6b932e3a42507c7071f35282e2898e0e940f17d464c4a038d063c4a4ffc72f21a927ee01c8fb093031e444c049f38c1a38524f7c61121d927ae39a90a693c7100c7df41158f1e04520e6c29b039925b63028e6890f30b7476546318c62442a409c1dd203510be0e890aa813b18247d9409b80be004c008801511ed025e43c807d80be004400a8013135101ee07080c480f3017c5eb406380263aa2030c3071265017e03089ff00c627bc356805f0dd6018c4f7806113fe10bc31f8c87088627ca031c0631416025c217806113fe1aac32081e300f601e403e809b12c221ec04e8137053f0e9c66e409d80c6282c04b896d0fda283c04d896710120f2c4fd805f0f8216a41fb89f3035e449204dc0631416025c4b687ed141e026c04e806113fe1aac3b880fb8e1a2faa031c79713f6025c04e809b00c6283c3f787730eee1c3433e8d9a80c7025c03089ff013a026c4f58799128a24f45818bfb10261dc434b8a0308b603ec031865c81f727ac3cc8945160601844ff809b012e027440987710d5e278c34b821f1405018e03089ff0136025c04e87710d2e280c14f847113f610bc03d807900fa018c3bc85f5189e281c2db85b9156a1b8c4fb80fb088d27ae04b809d013619f43428b6b0ee1279e3868d3093bf0c5c3c649a7835231ba4b6c06113fe027404d8d0692b70c1406b49299aaa1642464c6f5112f1bcc570446f920615da14fc29f00c227fc21780970c7d0a7e03089ff053e1aac505429f80c227fc34b8a0308b619f403089ff085e1abc04b89e3053e19140f187a1043e269c4b68945127a2e845818acb17f6197432f87790ef617d42fc8ed91d821c847f08928853f27ec03089ff0b7e1e844a2893d160633da04cc56916962f7204bc6eb00bd02360228ba31999017e02f8c9a81170e747a3405f853e282c046846f13be017c4ad8a0e80bf01844ff829f1416017c04680991a4a156c21e807d00f601e444b81370d6610bc04d80970f1e1e34464808b046a0c6413289eb03c62ce45f18ac4919301844ff809b012e07ec0ec826480bf0a7c505808d08de225c217805f0056232429e80b719052326507807d00f601e4046829f1416225c09b805f005600644f388c892b701f403d8079112e04dc87b83a70796044c60d489780c227fc359809b012e225a464c9df13f6031c03089ff053e282c68789ef0132280c18e8f1f05fe256c22d91291e8e27ac1de90568c67170c5fb429f989a01f403d80792222) (ReplayFast.packedGroup 6 0xe9c5245265a4c61f34923896112024862931ca9f14a228f45528e0124c30bfc1d389388f63006c3d8925ca4bf07f415e525d8d6e1dcc27284488f631ec43d189cea4b7494c8ff853923a235542c885b724b2004c1ef83bd084619f492d923f0f3e48f449e8ba91bf9496e92991d123fe4964009860d249e0f7c29c8d550b22108c0f185b7077a19f43519249a4922a745558aa70f9a2fb436a5253a3a247fc92c801305be0b9c29c92530c0e110c22286e31aaa164400983e505b20b9c3ec80f10ee549660cf9257832e2e2a910ce7b1e2147ee8f091fb0f9a48844b05253a4a649563089242a4a702148ff85390036005c8df814f246649460339235a45a11228ffd1d1003648d48ff86070c76493c009814b033e16546aa84c12451493e18b82e3249b0a040f0524b87be0f8400951ffa46a474400d8423076e00bc24291ff0d421adc0cf801307be1aec33e83bd13de48fc2db92499a3a482e54f920b247547fe4f78317077a16542c8814b07061e1c3c1801300f20b9c1ef81e113e6078c35b91fea48f28d454c8a9b2106332469a523b82b628f291ad1d1246a1ab491d52458f422982921c2e705be1b8a920ca3d154a2b3c555523ba3a248d4248801b089a0edc91b806724760f928ffc67d23c248fc5b491fea47f484455551ffa3fe2a7a91ec8fd15e62dbc4a287cd0f362aaa91dc017029e1654009923985b20b9c3ec8772a46b006c01784470c0e18ec03384e1246a48de0cf81970b2948d600b801300f2053c16f85970f160782919c169029d48c6032828c98bf2a9462f8a72a3a34744917c089010e0f8a916c4950aad48ae1808bfc99cf1e4c673867aa4531ab42234c2b98561e62913c5f50cb13cae5488a5d14963cac510522594fa17d453d5153a2a628ca911c52714a9480e8eb8a78a403175c2ca51d181120c5c8e88fe707064804303863b0d5e1a5c8f152018036480c35b844909c2480290ecfdf243e48748f092219202331c3139216a43f29cc51e8aa9153e2a94513845b17c6087c081915511f948764b087cca4372404663921724334784907521795362a64535921388b6281a907c62717c629340f78a38a21b29cc552845b1bfa44342b45203a3a20ef4211867d2406484c2db850b13de483490786a31a3a4842907d1d12426142c4f792030a0a144c29c920ea42b1e645538c8b1539483e044801b084619f48fa806908921254350920ea42747449018539003619f42c884b9098e14342808449092a1a84211920f877a155c3f7877305d64834908920f24221e8449f893d17762f2c5b787cb23fe48240128be3140a27441508a4ca41f03b490787a0a4232a9c54e8aa321062fb45f1520f927a25245b78809241e420c8f387cca41f2a4c7b48a22a41b2aac3cc920b961a37f28ffd1e123fe48245b48ef99df22a9a904ca9b0e1e2a62901cfe7028a14e4043801b239a12e4224849509321aec03581b70aae33640598f1f03fa43aa8e8c089010e480c8e883e8a40f1e645515205955629441d39002a3a31ab42eb873123a1480e00d83b7240347348f751f9a3f229428ffc7cb12c224045dd86270f322a728fec08923c547362eb8731239947ee5b48a9ea3f32aac51e8a9f23ef07bc5b451f585f647ce3f78772a3e32aac51e8a9f1c02402c52851ef811247b604383e8a3d7087c8c1518186b246028f4c359067d479e2df8a90a3cb183458f51e3846607828f0ccbd153617d454c51df862e47628eec5bf1529476e2df8a8ea3b31e543c651d78b522a3a8eac5ef16d1474e17f8acea3a318ec30383170036111c27084e50b2a14541c1846b0cce07828e7c885127e1e646a38a2497b31e4c5ec51cd8b2214e4226802f09ca121428a51cb891e139422351c9828a05c41c651c796020d328e2c06b098238428e1c3110dc61bfc6e69021a1d240820cac19b032a0e3a59ec2e307d102ee0ca80bb021d23fe33f8b3d22610f4e29f88fe87a30f441e98abaa38308743898658a34b004c8d24ce591a6221467251bf8a723f9c6aa859691c3156c06388e0a37b1dcc3b682d505521abc17d4e8b83f23a2a8ddc6af22ad46e6187880aa36f1cd43f551b58f1a0c4c18a8040a0a71e241a1480f835a06bc8294047901e011a72cc6010d3a19ca09ac1351cb145de3009176a3670e744408f8b9f160db28d8c87519a146be0f48adaa2cf1aa48b351ad9732347a8b3c73f22cd41563959054a34f132437051a3a346469a8d5c60d0cf61cb43978012a3530b643b951a7833e144c17391a58022005449751a38a26067c1738012856b1dd43b682b505f546864288816a33f1324885519d8e761faa8cdca6b192629ba8ccc0450f422f1c08c4b8f808a2e3a8cbc50308d146561008342a01f014c80751938e52464617b877083b307640e98264a31f0c54189892ea0731c5c81c442989b210a2818c52720621e62834c7670eb20af2785cf0b0b25412629c8b8b1e1716440a28855898201aa11cc3a705860fd4192905b0472089442a81f48ca30f2c32885f720d10a861d3889d12aa258482483f7158a0a84867815f1e1546363c386e912d621e28c5c53f0a8223da8c4cbd10649461e2b686b71a8941a61d382ff0f9625844af896710f6221c5cb8809069a0d3c562905b064e07240b184dd20d146160fd8642a3071c3c68c823aa30307e419f4e6d8ce6)) (q (ReplayFast.packedGroup 6 0x130494b89eb1e921ad404d8f0911c6149c5678c2b05fa0bfc0638137170743a41a247d19ed24a9c92c89ab17062e4494d89290f620ef433e87d1086a1adc95147d1a4b24a6c2db8539077a3d8c95285970e1a144c8d18383002a1b9c49085eb0c12026c3e8911b92c23fbe6638c089ed34a9c92c89ab17062e4494d853912521ec421187d90fc2175c55a92a5250e01e493c8f6313d6125404d88ed0bda3fbc47683bd1ed12e465c185b7135624a43d883bd08460b9c1ef82df2486446c95285eb0f1205342608f63071a43a435b867d0d762e445558a4f147647e68258c1a97231e7c49e8b6f0f9a47e25c1d2a724b214e44d589290f620ef421183d315ea41245c58591010223b4041827f06ee3d8c24a8491255a2e4437185eb0d6e3c247b48b8325552e46497808101060ef433e870d0d6e2e4478452ad8f6224a44d58af507a60204041925917160ddc020904904fe00fc29c8591084619f44f5809b0bda4aa43c086d90fc64aac57989450f3e308449a52ab8cfa189c0f19068a5531c9437152a7935624a43d883bd076e48dc88c8f6122364a943f08513002a16dc33e802f0d6e4a82952c6e10dca1e1c1c18596a2370b9c55a80809ec316442ca878707061b9a4d5c9ab1ec24964494862f2486446c1f5523980224a8a88dcf6124b224a44d5862f24861ec488d8a0b0fb21f84371927905120aa43b9511ba4862e2c5a3814f00ca43c4371872507d53d8649489ab0c5e490c3d8911b033e282c00a8f60a23724a44d5862f0f620f4c7b0c6ad16792d1e2a08b47002138d60cb807f0a82164a59ed2971c6a111a4d5cb3d0f6224a44d5925907d61ec449489ab24b22cf429c8ac9002a00444768079008227ac04d85ed077a108c87a87e10fb249e47b084951ed23fbe35b89349ed300547de80110cfa2da43cc894910121dcc35d82eb11c607bc09b90f31ed223e27b0cf611fde112287ac5390b22164c7b1926b24592cf63d889291356496429c82e7167a3d8424a84910aae49ac5c5923907c926ae1db9237167a26ac93a85911416144c88d8fef80d243d24d5c3b7135600542cb844d0f0e38d6034910a967b0b9c71a90f492531ec44948b3d0c5e0ef433e8fef087a14e48df929f029a0e043c687df0d564a8e49785b71a3a24d27f7c9290d563fba94eccc921053fbe3d889290c762cf494e8feea54324d468e892ea53f2bd494cd28b0b213fbe33e86150c764a647f783e8a53b022416f82d924aa355488c859701020ddc0a2843b25254a6e008850b2233150488c52999fde0f7c94c85d724e14a661ef8fef077a108c57a928b24ee16442ca80151e1214943c58377003a24ac3cc893f127a25246158bcf159620240638345026e0bfc1d38c71126608e60e4823899b70c5466d4f2794de28e45508f27144546ce18091b2a1df29748778a2aa52f13842088446a45313842089228967b2cf41f2529594c2293c180836ca5270af40354f2788b63c9a948caab154e29c4551908308b64a3e6648a069de73bcc4b94b3d967a1f847f785d724f21f648d483e2a51b488c4008a14a49314fc2a0921d803a47ee2d489369fdf021c6aa92369c8b17d472290829f2b17d47264ed580ea298a6f7c3931f292cf63d88b3d0a7e150492a807f07c52cf62c98591032e3fbc6aa49299bde14e449487b1237e053494585910b6e0ddc1c08145070649641de8423251a0fa48278b3d05b2020420784350872105403582bd23f63b540f1867d0d72487410751fb83c616dc33e91fb0b6e19f43519248a3f747ec91f524983c64922946c5390b2219f41ef92770fbe005449588ed0bde1bb43118af3128a1e3430987990d3e356a945cd550822020a691cd23147d4a1629c92850b293efe7df8a4aa46b2a745538a711546383e3768e0ea22b2a7c5398e01222a2a92494d2351bde49641f580890bc224a2944cf630b214a1e242927ea50b49ac2ab52838aae49ac8df528194b62a7c5478a1f244348846b349299bde14e40448928a4ff103c234527d92ae347a928d2790ee61ebc3f752359bde14e48df819724d648d42eb87e10fb249e48d48015002249440a7527b86ae0d0293cc49109ca03c291acdef237e065c93585390b2213842089234a4b71d9c35d820f076a0af291eca9f155217bc8fc4def8f62496c91e8def076e48dc92986b70d7200bc227853f002a105403485970b22144c1c087a305f61dca6f7cdef077a108c33e92790b6e485293cc3b7084619f457a85910a7e00bc49a892b11da1a843cc9273961a2f8a6f7c3b7246e108c33e9277002a0044017892b11da1bb46f78af3128a1e6435b8f08a47b496c1db87b1077a0b9c1ef82d924aa165c2c8814d0702020420a9253084616dc33e87730f46485691e8dfd0f9a25845dd92148f471e8c3c6525b8f62496c1db923707d60edc93b89ab24e549de2eb859124eb14fc2a08082a4e74804938c01524df0044936c01d0b523ef24d5c015002226ac226525b876e1ec492a925b0b2149ae05a9232a4cb22543bf525b85b20b9c92987730fb20f9292ac53f0a820202929c49109ca113a8ffc4e50ee54746033806907711ec68e891ff24b2004c929925b24aa1ec292dc6070c76493a3d8d25323a247fc92c801307be46fc1bb85391aaa16442db831705b20b9c1de842324b647943d8867d0d724992934c7c324cf) (ReplayFast.packedGroup 6 0x198c98086a10932125433e84fb1d261c3442683b70db2155c66c818d0b6e4adc985418d8b2605a405a8d0f031a04bc3ca92b500553a4e27d866326021a842488495175e3a4c21f925b0aad3a4e042844d00d247d227dc66326021a8427d870d0e5245c439380131e1a026c78488ed043e23fa27dc66326021a845d784950f6219f427d843f0aae43d498185b7098e3a4c98286110dbe3bb497e823100d60bd417444fb884611341db80670b22165c3708dff0b6e04cc69485eb0c22027c97c84fb1a4a306c4b0895f10924b94911530b80ea298468d8a62a4b7108c33e925b0b6e3a4c984c07514c2296c5158d2314ba1e6c983cb0d16ad4c163718e9322f64c1413c92fca60b01ac14480e501013a4e07780e700d63acc49788dd1d2624d2981c59125d6165a980cf630d7e1c8c66152fd80223c348818f09026e304e73088ec975f2ebc35d8491092a198c3928c130f021b8437184c1076e155c92d87d30ee60b54765525b8b2643d433c80b51d7f3acc03f4c13975e125435d87b10cc6304c39287e51d7e1e2417e8b230dc60edc0ee8557016e33fa75fc7b10cc641bc2ec87250fca2ebc35d8c13092a19f43c685eb0c223bb497e8ebf087e155c035926b24b61b7c2cb4ebf88460edc372859704da04cc75f92ff952a46a62d48a7e9d7f1e7449f88911a4a3afc97991a8a5fb4be42ab90f301ce23e449b88dd126a4bee0d78397077e400a97cc44d076e01a48e88597041a4bde93583449ddb019c226855701de03946928cff91ee238c46e8935077e2b3a5d7c7b10cc6304c39284230cfa3d8c224802f25121afc37086e50b2e408c03385b70bd61e2413681331bfe49ac04f85570af6474493d8d251dda267c4ea8a0914c229c454a8aa308b60efc9798d4f112614c444388b5175e33fa776c799127e251449e8bcb179e224461c8bfb1f323bb297acc4f14b93bb66928eed25e70efc1b94eed9a4a25fc4db8a5b14a6296451f8a5d1dda45ac7a992f184424b7656d8f709a4b0bfc6924c138d4218245bf8f631645198e211867d0cc64b7429c8541089a00bc92983b70d421aec60952ef952649145ee4c1380d2019c97785b718254bbe2ca814f0e87021c042874323e913ee50689a313b22a7c5318aab154a28f45408307043e1e7c49f8945127a2f2c4548b031596189c2958c8d22620d340f387f509f60f42975c19924d5304e97792eb153a2a9c51d8aa318262f8a975d2eb25df478454f8a631bfa38045528a3d060e23f410f8f81166a2b2c974c55f0cb94b7633192dd0b6e108c33e92e90d4648fa974c5b70cfa482c5f6d2e914c22a7455386ed1ace2fb46e952e9a42a1e6c49f8bcb25d1482e9058aaaa47f48fc90652ed8a4e30aa91fd23f25d71e6449f893d17962dbc3e692e987aa4ba2803c131131a401a974ca5b1916297a620ca61153a2a9c5388a3b149e17bc3768c40a5cf296c52f8d230bde189a972c891072e3602971c3c514b54b863cf8945127a2c0c5b790ef18360f5496fd1e717ba420c5495245878a297a91fca6107aa48fa331c4230cfa198c29c802f239f1a849224663a39e12543d886629ec3175c2ec8f60a50700440a746638cc619f496e85d92506108c92252dda5b2333296dcaa702b628e296cc59121ea021c6aa52d78c26077c00981db0e661f943b382e89d7f296c54e8a4906020e5c3cc8ebf06e1491696a924524054b5653e92d38b522a4a922c6ed17c62bcc4a2927d2489473e3d886631ec6112435f806709ca165c8e690230b22053c008873305ee1dcc3e980c2991332241df8eed94c2296c5298a5d08b62db2644cc8917761e647764c8991262274686922b239e296c52f8bcb1911198e35087930e563d8c22487e50fd6019c03485970ece17642eb814f1a52005c008828f05d2198c3c651d583de4752968c88717761e8471b8a609a1b343452352bf86224afa7b4c6ab1ed14b3e16f82d905794a9e20a84110a7e1b9c9218ab5070616640cf92a6a59b0f7c2eb8014a59709fc3734c13982634d2964c3df07c200542eb87310a294b1e35786bb08914b162df8a929253067c49452c39542474c51c524194a20bfc92052c191da2da449a52bf862e083a95ec6e70dc6131c38687cb234937862eb873b1bc14aee008813701363c348e9893497070c445c152b98f2a301a95bc795256b1e342ef831500fd4ace0409270a56329f4540908314f50fae04383eaa55f2dc463952ad82062852955ca691eb22a42953c513002946a66918b689cef221c5dd879b14c228ec73b8aa285cf0b9c8d451338dda44ca7b4c6b708913d866ad8b91802a004c008892b11da1bb45b38dd2935717ac33d91e09253021c0cb8d550b310fae04483ea8fa30c1c72647b1877a19f43d8892913561f44317863b24862e4421e92591ec24a9c94d80831ed14a9e8248b8b04fe0ddc37192398ea20af27b0c5391ec21f843ef86e306fe1e327b0c53920922e2c13f83810dc61f746034b9192521f44317924313561ec41de867d17223d840cf929b24721ac421b92a2a4733d840cf89ab12521f44317924317221ec41de867d252e4a9428980151ed31aac91c4f6192521f444d592291ec12e463e8862f135624a45c887e10fbe4a94371858906fe301a5c8c9ab07c224a43e8862f248618ec3d883bd084619f41e98af51ec20074041803f0082))))) (q (q (q (ReplayFast.packedGroup 6 0x27bc3868935125e346c9248ca8a6b30f2c94853498b6e346a589c2910d5a111c272863b0c5e02dc88c87b10b161e342c887db0bae1f4c9598773237a004c16b81e08b171e0c924906f0bae162c589926ca68b1c948e25283862213841db90e90c760e1c5d88b83029a19e413f827b251502de05b869f016e4d2429c934525061adc7b48f6300ce01a499a87a90b22165c4268dff0bc2005c06180890e4e4d626abc0891aad43be8778e7725de306c38791e6a6b30a2437253358a724c0c2ab50ef92c2259c4808cc7101243bc99a8be326af0f549235355a0962faa9a9c539260646fc6aa808724d54d46525934fa67628a2941c7b1016e4d249a29282a69b2a6451b899514954a0e29c878f0d6e3da43f6906f1ec6019c2cb87e50bb2175c3999282a6972b2c99d5349816e4d149a3c6b7005d4d1635580b6a6870d1419f835b01e54d063c58597109a34a299fd33b145d4cf65348a9118c22a4a99dc21f1ad93a4e1cb83a7147d2cf67498d66831b2e8c32e40b7816e063433e8b3d0d5a1a5c357933925c24a4a99ccaab15522a9451e8a73263717d422d931aa66f29845538a3b15461c3c69a8cc9158d4c6e98d879ea657298c5548aa5147a45f4183821f0bea4cac416533594be2a4c7888a2298c317d46304ba58e1e2e92999c15f07f94cc699792070f322a9c5388a7f0e1e17d4623532f927a2dbc3e492d50e1e341a996c7cd248a1c3c957532b9606317a993c78310994c9652c85a914a94abe1e28a5ca3bb4774555529394c20f54948517d8a4e2a0259ed17d031a18bc59e853920ea02dc35786ad24f24aba8bec18d0c5e2cf429c9075088a02dc31d92790d5e1a5c04282330a722134356867d0fde4c2c38687510dba4a4c5c585b722f94a4e0a4929300fe0ed418981e0a55f4abc3f7930aa55f1c3439491710026440c8d28f0d1e1224849578ac6a61746f4371517da2fa39dc4b08c11198e2eec3cc8a711eee2a8a8becaab0f3245f449e4e77958e1fcc52c4b3d831a1abc34b86ad016e18ec31784230cfa4a5c2238b3d0dc21b9c386872722f607744268525101a39dc03a92d126154a4e24c813f0dba4a4a83ac4c720e94c7e3868d1aa63b45ec0f052d18b7e29628becd1b154a29cc22d8f74a047164c2cb85d71aa93e8e1b8836b030204ea713c801144102de14880b684eb0dc41b682cb04e9352e09f806a99ff290c588c5a9148d0a462ec80870f6241bc3c190230b2613846aa87250931068e008814325d601aa060cb5512f502de588853901822b2493c818d0c7618bc39286e3016e068c5c587d32379068e39286e3175e4c8c9928e18816f03040c6862f0e4a1b8c1368b110a722b245d784430d5e014c34b863b0f62108c33e878d20de0bf42db8cff013e02dc18a80bd0022155c1b082bf25d615ec0938e190346054c1488a6114762a8c527821f077e3174968889c85231e8449f8945127a251c5e7889118722b2c5fd88f51f320a444bf89b714a628ac52c8a3f1ea616b482090471a962aea148c39722f903060c68b1108861abc0298539237e49ac2ab863b0c5e1ec414885d70af649e406087850fa61f6c05d87731c4e3e8a98dc94525eb2c0c8764fa39c320bd49414e2782d6059c1a285e386c2049a060c6af00a61a5c935878d1a5203040b380bb024e0bf41b0831319fd0a4622186af0d2e14e48df81330c7618bc211867d0b224b646aa931d0f0a0224119931f1c32053c00b829120d20e442f1889594c22a9c5388a3b15460c1c2fa845b077e43b41b688951225178e3cc8ddf127e251449e889118722c0c5fd85e30ef21df47138a53145629747acc45b21d9178e7ac931b0bc63e8c97a8a52a6373e8c52c4f599f46294c7ac8a5c9f4722441838e291f4622a2588c18d0f624c6c3c18541162241cc936873d175e4952936c01324d92c462a08525264e108c33e86ad0d2e1abc223806700a615d42db81b7021e2c445308aa714e22a8c22d85f5060e353a588c799127a2fec9948c2b018e16a40948b10a65329ec6278a64a64f1e0c8375325a5d64a0a991c0650286020414453219ca627e2675cceb0b214ace2eb92b2a63f3554044806502860a340f0928aa63b355477685d70fd14c6e0c6863b0c5e19f435686970d5e4a5c223857500a616442cb930300ce13942db85d702664a0c6948d0f0e661e343e9877305d647440db834502522ff45308a3b15460e5c4a94bfd9a4a1e6449f893d129222445fd8809251a34341df8bfca633221c4495317a34207ca98ac16318554c4e03e89f313512c2e585879aa6230d944c4530f8dc20b84373530d9ace2972984c32714914c160fb81e0a5f306dc85952eb8e7a09e437152e5829201fa8dbc793236d4b663f58eed0b214ade101833ea56b2204523425d868209741a2525b8a4e3e02928d2d9237e4bac2ab4eed8a1a355275fc2ad0689198e96c91bf0aae1764935418d8cc6108c33e818d0f0e14943c58539089a00bc1db80690d421aec37086e722161c940e8870d2612203473bd1d1068a031c73b8a611856295273bcac707aa39dc4b04e938b560daa66cc39d06e12ebe308917b0dc506365d78663031a4b1c35d806700d2138401792890b2e4c0c4268dff002e45c437282890aae022417b925089f72134260808509322e2c0ce80c51d7e47d224cc13f02923afc035418d975e) (q (ReplayFast.packedGroup 6 0xe4422692830e862a9a8e6c3dd052202dc74483171b46478413080a50f62108c33e9289249a1aec13d8387072247348f852838f4224fc5e591e1241e113292ed219153147365d2874316250a467448da304c202dc3d8902302960a4435d8f63239a004c3998281044e0bdc1744291816e09847448da307ba02943d8867d0d7e12441489023028a0c5c2118f610e660a041c383bb05ea0ba43b981db25b50a4605b831704c21ec496c924d0f0209ec7348290a3bf2a9c3a18a9c9d130f7413080b70cfa4a7c2db8e9d223224d447b892b1d1202dc1308da3253e3a7488c8081084619f47b04da387ba18bc31d8da30d5e0a4405b826123bd47f62db933110190a4605b8261062e1e3414891fd0bae1f4c93c935ea3fb0c5c2c8924d1aaa09ec8fe524d8b22164c27091f5828a01aa6d1c63b0c5e0f7413080b7014a19f494f85b71d3a44642cb884d126a23ec47b892b028a1abc35688e31242368c744ce89125d368e49a85f50076007c01885b705fe24dc3ce845b256625146a78e19160616bc2998531052619742d68da3102d0f761ee869723e947e60a5838ea3eb1a8435193009f3f0c643c64f278b6e4a6c09b91a523f23c321eec2610d2e02dc35092891ec6213433e80a50d4644649268f27089201a4109831723ea13b40de85b709a2108c90692151f3e293450289d113362c4c1ee83db075e0eb45704f9fa4ba267c4ea8a09149e2a7417f83dd07b61bb42f78f81157614cc7cf525d8f3224fc4a28d1b17962e5c61c8f9919160f7438b89931392292440a8a8e96272a9c54d8a4d162628e25e4c10317913c9e2118f26a49b1a847b19119084619f43c991cd0e564a1c7b089f30101492628785130cf5491e18b91f58c1a49341168012a3ab09ec0f042618a7209849a386ab04c142365528a3d14e60fc45134f27926a23ec47688e323aa24aa6f3c24f05d1098629c8261076e150405b8de713de48726f3c2611bce14e4052802f0d761494211867d23c2480c9b1921911fa202c96a8cff063e1d0a6f3c53904c21a840174d3b91da2c4e0f790a891af34ec3cc42618d2e09823d5c91b0d9109862a08539243a14e43569297016e19f44f782612491199638787f32679098629c86ad252e1e2c58941d5850e0e3a052c0a50a7202dc18882610cca1eac24a85510f6a1ea422483430f1a01a40ea86b904191eae130869f014a14e42ab80e7016e098433287b10d6e3d8c94487ab17de098421180b7014a14e433290f30f621adc94485b71ec61eac4f786b9089201a442683110cfa17840448513243e235c0ef838707222e943a18ccd940a27445378aa11336288c51c908d1e4d2e961e5924691af1ae418887a305f649723d5c5b70a7221342ab80e721e60c443c785d70f1a17ac3d5892111ee23e4309845b1c42235c58190ed0d7245ba3d5c78f13de4b5a332c3110c5e18ec222878d0f5643aa130c0b7014a14e418887b10846098424a8551174a3d8c2249289223201a42728ccd1bce1994040828b070e0e4471146658a722134188860d0f1a104c2bd86650bc202248fa925383f2307a6f3c84d1bce2b9c2f04ccd862219f435f925323c233340f181f92581333666686bea4a70c444f7893511da23dc2f68b6903c6333660f857a9953346c4974ba58c7626162228b8284c302dc05285390f62108c33e855701de039c1308697174a3d8c2249289109a01a427286a3260232a4306915d01022612654c6a306221e34209866526ba17825d2c311084610fc874806b070e2ec413d827f04ee052c49a898581062e42130c0a50a72155c07380ef018e43cc05b87b1084619f44c28ca909c210fc2c885b7174a02dc05285390cfa108c3d890f30aae03bc07380c7130a32a427085910b6e10fc02886bf109a09844f791cd241a19f465a935899530c44874806b070e09ec13f893511da23dc49592730fe12616188867d0c5e18ec22184450d5e38648748293070e09ec13f8935124200c400f803b126e23e447b88e312561e842fa8045233225144a38c3916062f147b891272382261408e4ba5926a248447c88f7020635f2130c31103f2004c140822705ee0e1c19d82608b1724d449088f7125624bc3cc85f517490296654802f0d6e32a401786a1195202dc929802f0f624a0c33e86bb0b1602923a1cbe3100a324a226ca9d2412346a052c42322321134268921d13de01a405289ef0e8633343c385910bc2144c9aec08923e933364f787430fde108c901920d06224d7c04491f50a264d74666535f8026493470b82d70ee5162e65487b1016e4a0c33e8423223248744f791e124a60c448e682910b1616449b181e326be1e0496b5363a4062da497f53618b522a529afc0130e660c4492682d70ee64b6e3e9878c814b478488c831103c608340e88387072202943138af3128a255c64992daa6bb14948f0921125da1e6449f8945127a2da498a8bcb16062dbc5fd8bab004a2f8c3118f7b140a2a8437c8d7b26b7451457052ed94f628bc6fb8a7ca4230f2c90840a5a3c2264c4fe8a9d153229e451a8a9f11da2a6c9769209037a1e644a28d1b1c9a2c0c2e980a52382233c50352ed953a4bb453c4ca98d5618ec7528ca8a49b49340094ca98c5e02dc3d89283062219f4356844700ce01a45898ca92493203499891dd23ce1e6449e8b6f18ce4b52654d119238a) (ReplayFast.packedGroup 6 0xd1405d8361025e2ff45308895073a293a248c423014a03dc208841504c2124433e8ad10d46482c2db8bec95a316dc211867d247d18be531839723e1124621e84370cfa1a5c35785b726564a4c61d837ba65a1f22179ca4303de28ba07bc0a50a7e10442cb8145082a0984248884d0bae005493c862f081e00643d884230cfa1ccc7f182f30d421a8c3c9867b042a0b7405d837b082615d4901805305fa0c4407b812915a22a9c5388a7f1476293c2f783a719892b4656892d486f71a8c5cd84110a7e165c0a28415087201ac219837b08252b463cc893f127a2f2c5658c8b143e2b445244433971241a2179c62f0b6e1054211867d23c20bcc9b181e31a5a10cc90192ff1a771e649398b6c9a5b1ccc035827705ea1dcc69682bc85e718bc3998415086a10e435f806b05e61dcc4838d2d8fa60dec3c6462f887601ac13b863b0e660bd43b982bd0fa60dec3174cf1a1d20e1a5c4d2bf070d12465c4849099530054613c23105d12e263b3874d0eca47ca5b6ca6f184e29f45508b378a4e313a483c2771bce0af2248c0a50822105413085b7084619f424889070d46482c1e592149213005417d8b0e920f0294208853f0b2e213420a8261092205143d8890706222424219806b21d20e1c13b82a9161e0052484c3110b6e1ec4211867d0d7e2cdc00a82f712120e1c1c890e923be47c42728b6c920f0294208841504c21244211867d120e1aec91e85b725064842483c0a5082214fc2cb884d082a098424881450b6e108c33e86bf241a241c1c891df166e005493c82f716db4c7c3b94b37a3fa2c3c21c82f900d5241e33e84230922483435f81450f62241c035843923f9241e2db82f9161e005413b890705792c3e28285130ee5242613b82e123fe01aa483c67d049e0ba43868d1b2421124633e8437087a1a5c8fe429192c217d47f742618a7e213483a930f002902961488261014a1242409c883146918be317878c876f1e3c3f68d62816f242451140a5876e02dc05282610522204c74e8597028a37ac7b44813876e0a4413080b7014a1ec4409929f249a0c5c8b9481388463a7488c884d1026175c483831719e2004a483c92b0cfa1aac35b869f0fda23b449088f710421bb422d870d1aa1204e74e884d0b6e108c33e86ab0d6e1ae434f8f69005e13444098317070e0a040ef80130f1a13b43d48557018e2c3c51b8a4b153249740f7890705fe2e22587cb0f149229445208a4d1f7e366a587cb0f16da486c59b89611b3228e25b6ca0d1346276455491f1221a44542d783ad020e1c4c5704b37a3c2486c4b087c924121c3c0f78a6f08b62cda587ca93152e454c8c148138d3e1ae488c867d125624bc47b91eb11c50ede1488261076e12462c884e11ed10ede3d880b71a5a12441488261016e1aac35b8f630b2e0df43728725076d12463d880b71b2e0a441db878f07bb1fb484243b785221aac05b86b71ec6446435c80a5010602041309289109a3c9a148c7b1016e0a445878d2d0b6e098433e8b6d076e4b1c27091190b2e24d41be86e50e1a1c9465443b796da1ec405b8291161e34b440983dd04c2029433e86bf09220eda696c9ef0b1a07521dbc391076e13ec88c893511f634ec47144fb8f12163469643b78846385c27083b7250e385c2c685b7246a0e3c13f82850dba01ac0b890e109f64a6a5b6c813161e16dc14883dd016e1ec4211867d1b2e45bc96386bb09c2446449a801f007623dc49088ed0f36251449e8c3917f624dc22d8d7d1ea62db423b8519161123569a291c511aa46926cbc3171b2d45be4098b0f052202dc05287b1084619f48e685eb0f120e1c1c48dcf0dbe05348b7893511f647dc47651cd87ba204c5878291016e02943d8867d08464734943cda321c147362db8423250e16341c4831921c1204e357863b0c5e2c3c14883dd04c202dc3d8867d10261ab48e68317050e36940f051cda0ea47342db92870b1a0e2418c8beea50f44643708935263e24ba8e6c5b70e4a17646d18baf126a23dc471892108b61e644a2893d16062fec8768779189d204e3178b0f0522098405b87b10cfa204c70b84e10b1a075470b858d0b6e48d41c791cd04fe067403f806b247305c4062523586320de449a892f263e1b8a8e6ce170b1a0e3c142929b17dd385e2cb837d0dcd204e130862f20ea02dc39285d91b461b8c5d792790102204c60387d32615075618b81d49b47176418c814d209a4a6a587c2610b2213849638da3014a0a4405b82611e1609fc2c9814b0b22131c1ee87b1084619f4587838717f24afc91c4b0f95ea2c3c15b90e10c2238ac70b8012a1c324d447d88ed11ee238c3d081ef260d3a2639290e09b4702dc14882611e1609fc31786e30c7648e414880b704c21644263859302963c2c13f862f0dc631bc31d8af50cfa2c3c8ea89350f4224f45b780810c5e1b8c392892f07964af2226c22705d10a468e685b707ba0a4474481bd1b46108c33e844d0d76483491a8799250e47843cc893f128a2f2c58192170f82188a959c14507754a1e49f8945127a2e5c61c8b0317f61f0c7cc92170dda1be44e88aa1133629bc5498d7d1ea6313c7b880ad15b547c654f8743155111361488da3014a02dc13091cd1d3a165c0a285b707ba3a2418b91e10f6219f435f91f1089a0e1c13d806b087e4cbc3cc92fe889b47848f885b70846))) (q (q (ReplayFast.packedGroup 6 0xa4435780a5032a23548e7814b033e07548fe831117623f343a751fd833e43be3228b7392ba43bc10548d5832a063430186af014a19f45b983110c8a082410088d51b9e1d3e1d990e9238a13043a784ea91ab16dc30190170522005400892a3077a1e6449e8b6f11aa05141d98bb096e7180c4cc86e30e1a4d220cac18d0c06405c14886ad0d5e029433e8b73239e06548fbc3110c8a08048fb41958c060a4480b91cf0c8a052c30181e312ba2b6437391fd0982082c035831703aa472482481950322178c04651fd856e07fc1c683191269473e0088f0896e7063430186ad014a19f45b986450412080418891cf23ef4ae429f854100fd473e30190170522026c00a801112421e6449e8bfb1e16149462785bf1f793c1e2938cfc96e70634301901705221ab435780a50cfa180c3cc8645128a2c0c4ae8ad90dc61c345b983bd1e0e473c0a591f18f160e3a8e7cf07239b052c2c94f078136004c00888e31e0e248280bc729202d3466734820a8523131c39386e0831b063435686af239d063614885b70d5a029433e818d1a3247348f5c5390cc947362db91cca2e71bd48a3418d852216dc35686af0cfa063468ccaa314e22a9c3878d1919bd063633e85b70f32063449f893d140227344cb8aa114962e5c5b787c90f9a0b4c8b98a90831b1e644a2893d16062dbc5fd87c90f9a2fdc3878a05133629bc51c8f5308b635f40c68c4e9ed70eb47b551cda65e1e62214c6f515a90a4635686af0cfa4ce421485390d5a1abc05282910ccb154c2ad80ed0af50a4633e8665154629c45538a950e1e0a443f946658cfa1e6449f893d172e2dbc3328a01139a265c5508a4b23ce2a445d487c90e2e45ce1e788148ccb1e6449e8bfb16de25145818665140a266c5378a3915262f742df845b0ba235f46278f53031b06143bc8533031919963cc893d16de1992261c4c301053b5e26180149d3f28cc69a8a929aeb16fc49b4c8b9aea46f22c5c58b154628ec5538a4f0e1e4d52639c7a1127a2eec5b7917291932ec41c682df051502365518a7f147629c45278a2505fe087c04644919472087c248442995ea1ab435780a50cfa10a4464831126720294639915b0f1a191429f8201126931ce33e86af0d5a0f2c6398aa114f6481c29385b3127a252465a8b6f175620242e985b10f961c5c5b583a9054e377a639ce9f14de28e422d8c73159e25143bd92f4919319f48e791cd133e27545048aa314fe29c45538a4f2522149c1e783cd1916116c4aa8ed70b66232456251cf8cfa4ce28e6c67d0b1533ee5d58b6a8b171e8449e8b6f17760f2c8b9442995ea1e043c187850c8a16442c9814508520824100806b097a162a214c1e312ba44341c383bd25221e6c67d893f128a24f45dd8ba118722c0c5b78bfb256245cc50689a313b22a945548a3d14e629448be92050bea2d3469c909d189e2b1422d842902fa1bd457051738f963efc8b79083140227344cb82a0a2df28144e8899b054144565518a3b154e293c8259082a21b0adc1dd50ef856e0e2a870caa3140e2a9a842c53f002a052c2cc5013a09630727f7d1db1835334e5518a3b153a334c5274f69874e293a793c3d51fad178e02985e29d3f1e643878b729bff087c5174d9b90f60a7a678cb8306220aac6784d2d8bda3022690c725156933162fa865c9917331c5dd87a115462aac5389213154d322666f845b1a41113e3f6844e97fb294c516933b14d92fb69a5893c81ef4c6c49040a5814a14fc20880f70b212e262b890f2921347844844b7d86221e32484c901198e188c90b47b18f62374c52647b19ba63a7c51c462f94de28e45268a7d16fa288a227c78f17d903de0528411082a098448480f70d6e1ae434f86ab0b6e14fc00d8019084619f4317844f00ce01a48e893411bfe0834811880d26860dec03a896112024b9a317c7b1014a104407b841504c2242434f86b90d56108c33e8b890ae21ebc3d4862f17db175c2ec87e50e660052317d0ef0c5d2e2607b80a50a7e104420a826112121aac928490981ee1aac35b8bed089e01a4052853f082221346138597028a105413087b108461a7c35c86ab003619f42f08089051624245c483110f452fb605280f70a7e10444268c270b2e051420a82610d3e1ae435b86ab0f62108c33e843900d62ff42b88bed243d2ff605284110a7e165c0a2843900d6105407b884d184e098434f86b90d6e1aac3d884230cfa2fb45fe4c278bae0edc00a4bfda43e43cc9314bed8f8a1a7c35c86b70d5616dc33e85e117da0c4487487a3070e0aa45874beda4362e3e4b08c1a97130eec1c3926323c20bf45d2920f25da404c47e40f7814a104429f80f70b212b4685792f6892329bc51c8b8f144509665b78bfb06f629cc552917d189d04be3678a1881ef12442eb80a50a7e104442680150036105413080f70032165c6ff8065051e059c03390af260616dc20787b1084619f40978259086a473a12cc7330266108c33e844f0a862b4435182f723c20ba410a824f04ae09641a380bb024e15ec6444ad18266108c33e86bf0f2619ec10a8ad114c22a9c54e86ed24fa2bcc6e94ad1884619f43cc893f127a2f2c4488acb0f1a0bf41a6863b112a377c6e98d70912b1f043768e288c770efc52d412f8e66006c33e863b086e10f434b86af025e1f943b38c26825f014c2ba81330f0a) (ReplayFast.packedGroup 6 0x49de2e185c5157616bc56f52638cfa1e64943894517424a8c9315131843a1c6c89852638cfa498c93b52a38126023c33e92a1843e091a931c93f0cfa2f2c50187c70cfa17b44a28b03127a2b2c931529b84fe01aa93bc93f252624f45b78945160645145e58a0317ce17b493b893d16de2ecc4f8894516064a442e98abb1f622b7a93bc5ed128a2c0c93b529397961bdc26d9162a52300e401b865c8f8f17b449f8bcb20c624f45b78945160645145f387c72262195c01b84f924e54a1e0c69202a50713042754ce985de33a291ec67d247a32d2667c67d0846333c052527985563b3283ec5b320f948f691e92c4a4ef1f1c44152738ba62aec2d98adea4c7087c32e856106a548f60c6923d146e2a6493183cb0f9a25845dd815aa4c72a6433e857d0f3224fc4cb89cd14022f2c5cb891b0daa2f8c64982a309b6059402e8c55117e3a0458e85d320713a0627a902a89e71f244af891b172e258448086d517c6324c58e84db054605942798e812055497691f878b0e9d490649f8945127a2f2c5cb8b0316de1b545f18c93140e451484182a309b605947da523f97962e5c73a523d8cfa1e8449e8b6f18cd48d602e921f9e7e22bc2184cf5918a33d2202cbcb172e1bc490786d51926136c0b2831f080a239a90ac1ef0da91d3e48d874f1639483652587f7153147fe25e8080a3b329743878a5ea317039c8174c9d958e29520bfc307245632740bf80a916013d7e48f89629e3315bc5564d878bee195a556c53915592bf65e78b9711022ce43758afc9a1724fc5cb8bbb073a2204680c6eb1a4d2cee22d8d011b0d0f6e7af8b8a831b063431b91ff0c061bf41ed8b3b0c8a0824100910b0992463c906892e9677298c37e86030c6e2944180839d0c8a2aac528867d03c62cea1edd1ff0dfa180c0c6863707b6191410482012216132468591d91269342e31b83db23fe1bf430186450412063410086af2216132490a879523163c6447185411a153c661ea867d1e31462e8c58d0b11ed486e29c921781de156a90ac8dd23b3150418a91d887b706348ff86fd0c061ab4357867d07b629c45308a4f06020e7451d8aa3043e0f5471b888511122244581836b04da1b8c386845b0cbd349e449896106d61f2c1368d2687b706348ff86fd0d5e18dc33e83daa4270e74180836aa40317e47f04ef5843a3bd21edc7a1127a2dbc90083db14b948063019213158d0f6e69287a1127e2f3c060893d159625145818603136e27a45158a3f043e2b3c1a883db2402484e38689990dc5480668d86591ece197c4fd85f70fea028457e8328a3ff1ab4357867d23fe4ce20d5c1ab15c147fe0c686af0cfa4b8499b46378c6e0292639c38d0dae44642cb878b0a7e0e341c48287077a4a8231ccf0b0b2a1e2c36b838c8b17246c363418d831a18e437e86af0d5a1c1c5f8867d0b1631cc5c190eb23a703a41b24c738b6e1bac639910d0f3632d449f8a51222b2e5c562510d87962aaa2c5c1450cfa2e2c2c590e917620ef49488799127a2dbc9038eab256131ce9208c732229162e375867d0b162aac7cad0fb14a123563c0906f0d5a23543c385eb0d5e19f47ca4fa79afa3ac453d4f958b6e199497f8799128a24f45818bfb0ed2341c22d8c4f0cba149c6ff48d58c0e181435788d51e12175c6544f0987c20f7c0088d2e99532bd404148d58f021ab4357867d20de175c2ec86050f1223540a68fcd07120eec0338c8b899a446246ac6070c0a020407b47d78f322354683893d17f637fc3eb8f3c91ab1e645b689451606341c2fa865d0faf116c3b4ca650b5229a2248c8fb125623dc49a801d06fb0bfc7ca408d8d5a1abc0c680a50cfa1914046820106fa0f7c1f084910a3b4a6c57a4491898603da1bec0a50c8a0234100820906221ab40c6849121d21da43b284eb06fa0e3c14592550f1a1f4c2c9437da1d212e4100814d02960df428e4769831a1da41c7828b1916495426f85968ed305340a5837d0986147635686af0cfa08c407b873301020ba425e87691f4d03de00a809b1e123c3407b892a89230c444648387029a051414584c300d6495404084bd23fd0236052864503c61ab4357818d0cfa25743eb820b002e0c5c28e88d5221a05148e4838f0faa1f641f0878d17160d84292810f201e02342488799127e25145818d070bea24cc587c2ff14823d6451448d58416005c4ae88d507be0ddc69782fb24021cc4280877291ab0c5c1c781452219147618b80a50a3a0e1c1c687650faa05143c6806b0b1e13aa3ebc6af12ba078c356818d0cfa0ac415b81ff0c5a08c42618d2f16e6484458781990fae0ba465481371ab60e9c46a4d2f877a0f7c1f08d2e8987130c93b4d2f81363c248e98f0c961f2574316867d16e60e1c90881990f0a16dc5878d630fca026c78480150e1a1e7c69789209f4b175c7d2449189222a8228ec317071a0e1c0a283df249601ac17d87310a3a1dca8e9d1d3026d48461c3878520dd48362a091d8a40f2dbc96f8ba8a40b0c5c1c782e90296004a316c3190c5947fe2258420a3fb4b0c5264ca984160ac44ae8b73029632a28fbd0e9071143be5dd861e958314fc2c98591028a12f403548d5a15223ea3a7c4ab0b2106565608082831b0294357818d032a180c1489017234a47dc3018291202e46940a5874f03aa43ba3a7c3bd248106560c68603202e)) (q (ReplayFast.packedGroup 6 0x263c4fc924098e724fc5e58c730dda432c62989ed248229b2639c93f1796418c49e8b6f128a2c0c50289d113362a845379145168a314c1528c7290ab29ec53e89f1130e49023e3c0830999163e2db817d0d7606343e38dcd0b1e342c901458f8f8e3734375858f0b6e06340be86bb0cfa2154685c539171616440b48f63205d21560a98799127e2f2c865893d16de25145818b9720fa1f0c1cf876910aa2a448458a7690ab170c2e285a90b5a29ec4de89f126b51f1e3e3818d23b51f1e6e880a50b6e1f1c29c8b8b0b22130433c902e8f8f19f43cc858f1ba2435c2db817d0d7608dc33e911d264a215449e8b6f128a2c0c49f8b97243a184481081750f8e170c2d785a90b5a29ec4de89f1130e290c8a2881f1f7231523e3c93f172e2a4453b89f91ffe0c047dc87c71a1544766e8858f0b6e05f488e88558a82164c2c8814310a9447633e86bb063a24fc86b82370b7e3ffa810c611052240840094fff97962a44534898f14ee27e44e289370bda4a4c21681bd18a62cc437c81f31ffe214c98a881aa1c3078c88e50d78036183c8cf507d94b225fc4db89e925822972810c729175d37460c68dd123b532e630784c9084232e47084dd18b6e163c6e880a502fa1aec33e8b8b23d61e6449e9021016a40ba810c3d305f2019481083b51f3537462c785b70cfa1e6449e8b6f07a605f417c80690d7641f42a085930b22052426391711ba141f6992921d1d661c34563502191f601fc46e88f70602053c2f6880b0a4a164a7cdc1f704fa0af2791c60f099225aa639d2730f8e2eca31cc3152545163e2db867d0b1e1c046e681450f3224fc5cb86eb0f860e4431c458f831a163c8ed495b898227ba2c7c5b71c5605f433e858f0a72256c57a8b8b0b2223dc0a584c705dd256e2db904904fe256c2db9049052638ac57a89370062007c01d85c30b8a1e6449f8945127a4a4c5818b6f0b5e4d6a2c7c67d02fa16dc3cc8945160631cc49e8b6f1c562bd4785858f050e48722c7c78b0f0e1b8c373870d0b1e1f2c1de838e9c57183c2648291202e42126e8c0f123e535d6188902100d531ce1e98af51a0e09fc90e8611062e3acc982870d1f35256e30881f7062e3acc0f0870d11ff085447f42ef8c22405c009418387620be413f8203057905f60be818d153a19f42be818323ba37420c1c17d12b629840c682ef0dd62a7455186bf1b9a38340a98a611476060c65a8074830729fc5308d1f129e16c45b7818292b705f40c68a3b153a19f46ba817d05de1bac51d818d153a2a8c35f8dcd0dfe256c65a9261149d256e0c68aa3153a28ec71581450cfa31cc52781ef03963da44ad4c73862243a46394e2b828a16dc5c592fe85df05f451d818d153a19f41778d759aea14e42be8dd10b6e2a8c553870f0e9e242c69a4dd195462a9c3878a09133e13cc3e48cc921c135d653f818d153a28ec33e899f13aa28245518aa70dda17b469a890b179614b45f19063084e16cc4a14b6785fe212256bc36f126a183c8d3436f8c220c5c71542ef85de06340be836e92b729fc50489d5133e149c2d885ed15ae25845fb895a95af21ec86b8fbb10920cac213830515ad0dbe51d8a9d149e07bc7b4836e92b70a84462c3cd20f90dbe50489d5133e443466e887b05410bbe0be818d014a2a7455185ed147628244ea899f0d7e11c433e82ef1e32289454a836f14c247746b3896112ca240466388f5140644c42d789190b5a20c602e8adf118a20c248cc71908be195a418cabb0a3624621b7d1210bda498c1de91dd0f9a25844b289671202304447a880914062a5478c8a250a8628244cf8471035e0fdc1d58f230f82017490f862285df05f497f41eb93de053449a4183872e0f143608a0913aa267c5d987cb0e36060c442933a8397280c402914683072f2c4488a0310362b7c4368abb03060dbc0e5836c82fb063435f867d247a05f45b381eb0dd6373465a8dd1149107ae0c68b67146a2a644e489fd02fa150c91e86c10cfa2a3c9628a490f3624fc49e8949172e2f3c5b788090b5e35d468d8bf70f9a1c6c1e78abb158a0e9c41888c10b5a1bec0f582ef07460cac4b4895a9aeb063433e8b67258a29243cd8949101224f45b7893f172e01d452d8a8f139227f44c98d75158a0f342f285ad226e49da962cb67031a48f40be86bf224219f43cc893d16de476c3e683bd24c6359c52d522d947e402c5154cb58a72486c077922c96cf19f45b38cb4a587486c0354b67831a1afc91e817d22422d9c8f351218dfe1304290843f09d52d9e91e817d0b6e19f48908701171619e45b385ed199e40ba960c93f128a24f45cb929316062dbc8a3914524ed448633e8c3b0cfa1e64052923d02fa19f489083cb0bda25145819291127e2f2c5f3894910122eec3e5870d257e4b0403a82a1147d4b062db9232a57f024404983faa4672e2c1e9918b205e12649195121879635d691e817d0f961c342db83d3224241247598d7482fb05f433e8cb4a57b004478644ef89de195a95cc4c10a4213aa731c5af1cc54a8e05a8344a50f0b543725263a1d20c444d8c389070e051494d486f8f961c6c55d881f15be21bc178815c82fb341c9439263145e27844d889770cfa1e6c49e8b6f128a2c0c8a28949101224fc9498b970b66451c3e3881b15be2ecc43a8abb05e205f41fd51478df2451a4bac60f12e9) (ReplayFast.packedGroup 6 0x5f4097934500d61e0426092830eca43da097c67d02fa0ab43cc8947178a24f45fd8acb128a2c0c49f928f0e4a15f41498eb3254a1e043c3860f17da2b2490e820305f2401483785b70bb2004413c82e9042a4a347798751060e04ba802d21d052615f41de863900224b3c1c892c514ee401450c52c58f32251c5e28ef3127a2fec4a28b030ea224fa952c7251d664b1a5f6c17d0e4a3acc149867d0f3224fc94787870f12183c2be921d0f3e0d944a2893d128e26245818acb17f602d42c985b7251a4a9499f8a7a8c73176471a42ada51e05f45f682ad268a01ac1dc87870f121304981927a855b1c94759820325720a4437186e125d60ab431c52b986ae183c82980df24392fb694792b914f229ec52a8a2f17da056a95cc0a50d7e4ae40358293251e4b12963c2910dc61b8497582ad055618e6264921d0a8218e400885d90b2549063c187df24814b1633e8799128e24f45fd8945160624fc2be92a596f22e9c3a8c5271ef6480c68285a9264a27e43a8528f82fa1c94188928f00ce01940a292631aea41341f092a5050e1474960c4c924394a3e0be92a303064a3a951c0a50e4a4d14035878109824a0c95287650fc94a3e05286bf257201ac0be87251d6609fc1d891b915b24872939c3e124960054008801ca4c31e0426090f6a4bf1f8c3c090270fd2440492186e3099249062c9849907060f8a91ec0eb20c548ee981902e9147228c8414c738aae31cc78f91bea37309fc316512d85ba075c11a50ef829a020a850c56f0aa5418e29c912c9dd703ac7754dd7828a375c6ba4efb897212f42364ea192d6412274bcb970f8616cc45483a9102e070c62fc85103e51b6614381e08a37088456d418d814e035a0bec67d02fa063454f86d90b6e146c35d8a7315562a5c3cc893f154a17b45e58ccf127a2fec4a28b03179e2e5c4ec89a3141a3a5c52883a71f72317c6278f53039214cc96e45818ee616043724e978d7647ac4064db58e222c22461cd391b69146e0c686bf08e205f451e86d90b6e2a7c55285ed1556268c506867d21de48ec479893f128a2f2c5e78b03199e280c54b8f5b0a7213bc5138f190ade29441d381ef0656031c2aa44ef835e16b42d785e915be230c28d84f109dd38562b790f28ea317b4454830d061e2f2c83185b318aa22ec3a88adb17c64282628ce9723722b6a47fc7131c2921be37f895a8ea3109c2a288a9061e0c3456d46f184f607f483446d982fa063454f8aab154a43bc4aa87510722324c554886f23a21bc41da87c30a721bac1e98591014a463c919902f23161c3436e86d9067a24bc47f81e090df0e446498aa9101a41243808e2b15ea2e2c437892e923b0c5c8ea4751a1de255444e889302fa063454f8aab1346283433e891d14c60e5c68f8c930dd6380437b86f90de2150c5c58133152e16bc62a881715be219441988710ea2294475083011616345c77d82748ea314e42c884c117160f4c05292330ea21b74817918b0cf2497c49746f1831a05f454f90ef12aa298c68f86f90dee0e5c4498aa50bda2aac4ec89a3141a19f42be8a810b66315440b884310a2314435f8a73046e10b45a28799127e24f45bc921f0de207ca90fc003061a07047d151f386e20f0c09d4c518d7628f45f6923a923b05f48f9818d02fa43bc4aa8e010f8605941d48aa906ce247454f8aa50bda2aac4d18a0d0cfa314429c859109562a5c58e86cd195a16b4389920b83823852628c367153e17b44d18a0d0cfa15f454085b118aa219445d8c5115522a7c2f68aab147a48ec905894516064702628ca811c022a7c555867d0d763144539520b8b622aa47008a9f0bda2aac91d920b127e109c2a28933195a070c13986c90d9a1c4425951f395ea0f4c4978287062e365c1c68197028a46c66e69020a1df05f48778aaaa34f0c5c1c6519f85aa1dca5bac62716ea33728b8c2df07114476180880aa13322341a9508b84ee0e1a83ec0151f793e7e65f8f9e9fff21941644f6da2320072731ca590602291a6e8c5bf14d113ce4c189ed14de1c3c3e484f3251d219e5e58b97194e163a2b5c36f0a722b5c49a8dcd053313242b5417d82fa1aec4338a711546063422d867d05322a742f68f431412267c61d89611a1730446638be11ea62c242b44c3ba21a1f324fdcb090cb9219e33e8c3b10cd21be0a5902090cf0a6460d4855830a35f223ec095011e116c23e480588b638820afc07702be46c2378c5b303d2315474b880b064215222c7c8e51cc513e637888051f710a6614c91dc83071c040c141eb83d6166214cc18d02fa1aec33e857d0b1e478442a89fd153248245358a9b0f3224fc4a2893d12362c0c5b7823b140e420c16784f913f6115443388ab09ae0f5416486f50532377a42ac8550b1e06340be886f0c3d31ce29c855298c30ec41018311067d21be8f0893f1796333c35d867d10dd239637c8f6c90df24f45b78945160624fc5cb88e5140a27444cd8aa1252645144378a4d1f723182437c93f172e08dc81780c701da451c43748e5972e2f2c29c85430b6e1bb43a790cb0e1e1c5450089cd11ca29b2630d2771a1521be4a48809128e2f1449e8b6f127e28144e8899b15420f2c5119293176621bc0c3909890ab163c0c6817d0d7619f442a8a99241229ac6308a9a90ab163c0c691e102fa1aec33e861f18e62152685ca911526)))) (q (q (ReplayFast.packedGroup 6 0x1264935902e874b05f412f812f0cfa2fe411b86bb074a16dc2ec90210f3224fc4a2893d128e2e5c5e78b0317f623d49908da304c2248447d893711ee00c4476801f08b6313c1d382ff1f7217b47a9865d0a660c940df92dc874b1c9482490e31c560a4c759827f0dc61b9474485eb098e0ef41f08fbd0f3204dc04d8011074a24fc4a2893d1292300c1d38921007623b45e58b03159620246048ca718e20fd41688adc97f3097c29c812f02fa19f43d08cb5127e3c2c5e78da304c2176481088fb11da238c4bec3a712f91d463a885d701e120a6033806912e91d4639287e30fd21e0488082911de1097e0be872504be375c5fc86bb0ea2175c2ec902104c2487400882f70ee61604078827900ce25d23a8c7250fc61fa43c091010dc6490c26086398992490212fcdd717f21aec097817d0cfa15f43cc893f128a24f44a38b97179e2c0c5fd88f50ed2097c31c85b70bb21f4c99090211ea63e9c01a882904c2487404f932524060e5c3e186f90ea2290c53b8b39235e3dc2130c60f0992098231cc72520de1e043c182910dc2130426485930932068c810921c84bf19f40978bf90d7605f43cc893f179e2de46eb83b50eca029439287d925060f4c12f90210c223acc24c8191268a164c0b98d250a4a031c7c28a43124a295212fc17d0fb219f40978bf90d76375c3b387d507a61d9405292830f3224fc4a48809179e0ed431c9005243a495416f85931b56050c687806b036e0af42ba81e304be04a49928b391a19375e5fc86bb02fa1c9433e90f70f3224f45fd8dd706de1f943f487810bae176480b92709baf1c941ef83e12042375c8e950f78e4a375c87b836f2546051492982852466175c2ec8da3237148ce83787831e1543de1ef83e10fb2408471590f18a3a487269bc787029a34dc3164dd78e4a3acc13f8ad90dc61b942638bed07be0f849374ceb9bfe29ea5fcc67d025e2fe43d0893d159634944a28b03127e2f3c9929203269a17b472689a5145d2fe6097867d0f4224fc5e78dd702fa1c94951814519d648cc87885d721ee05f491990f11b4617642eb872517f21f641c89253050a005409b8f0d11da25f617f897ca4a71b8c3c4838ea46740841f081d497f305f439290f10bae17646d187d917f20a148dcc015243933ae39287810f0633ac371859309920a1c6d1921ca1ef3c243f250f182fa41bc78484c724ea16626ebc17d196a1c94759820f076a375c1568fa50fc61f942ec92cf24e10ab63928eb300d21e043c18ceb05221b8c97584c924820ab497e4dd782fa32d41da87251d66083c034906904f2375c80285d70bb2005497e500587a641bc90e8e35168d375e39287810f061f4c14883d30b26126497e4cb582fa1c94759827f15b21b8c37284c717da0ef41ef83e125752fb63c084fb20dd04be0be8725025e14e45f687591b9a1c0437f80ef243632d46eb85570c623d8c22486bf0dd2165c00d90f102d61f94930857a97db04bc5f686bb014a47aa5f6c12f0d7e44845f68de1996a01aa5f6c17d025e1afc052861f128e23d44a28b0322421c9433e82931d662fb478c912108e214e4392855b231648cc98185b709924c8447c801f126e23dc47685ed09dd2fb67598f1924c643a413f91b9077a0f7c1f08ad909863c343cf88f711f2040c10f875d927a2b2c1a9434780220054802425d8f0a0d02097c67d02fa1c9409787590f3224f45fd893f172e1bfc3808dcd0eb61d743758bed0d7615d492987690f860e4412e801b062607e4308846b1bc20d1c3f287e30bb201e498e434783f20c4c3c1834500be4c0c0b482570dae43da12ed28d04ba1f943f190f10b6e17647d380f9068e06e40b9858d02861ba4307921c868f0d5c1a3812ca51b038c946853f243909763c1878504ba4a3607192c1260549863c280e924f50d1e12f8346a4a71aec3928311028a498c6ba904d050e474e8e987830fbe3c2a8e9c3e10fc63e942db92cd0022401604d801d166e24825f6c67d025e1bac5f69004a1ef1e0c2c985d90fbe0ba400950058f3224fc5cb8ecd9a3e4c925f6c6ff0e02373418883b31aea3b3402f91d3068925d69a2926100d50ab62ec87e8849f14fc4ba412f82fa1c9433e857d251e04bc033806521ae093c37182ad0d761e6449e894917f620245f682892042176424c85930a4a1e0c83783bd200a29dc52a8157143140163cc893f129220245bc8bcb1f0a34142a3920322c60a9c9624f858a921da4216920285134874071828897db019486b80e905120c4c929428980ca0a24991921d24aa0c542c980c50b6e03e475885691f0a29ea156c17d0e4a093c371928f025e019486b8ecd055a2fb400b831306ca35ca5f6d21d062a2fb2156c12f00ca05f4392824f0dc64a3c86b80670cfa15f480290210bb212642c9878320de1e6c1de893d15960ab43cd893f172e30bc49e8bfb128a2c0c4488947264a1d441838f16a00b03a40328289264649540408593062a16dc06280f90f3224f45658bfb1d620ab653d933f14a9093e947812f00ca435c0be87250f0e1e243088ac9055a1aec90e80e30286164c2cb80c50bb21b7c00882f70b021f64174824f25720432156c2ad243a2fb60719310855b0194106867d01d20d1490e816b0f32164c062893f128a24f42db80f916062b2c5fd8eb10aca29e453d8a2f0efa2692097d28f014a) (q (ReplayFast.packedGroup 6 0x1e0c29f8e75068a41bc90e8365023e048c378924b01d21284035850909d5474e5cb8c93179619f436a82a302ca0e44376891b06ce1d3c2c884ab0d9a09b40e082cd04e6484443683bd257e206a7d9c3110d761d64052867d0c3e3c6449f894706ca2f2c5cb8bc5205e031c86f8e7522013c1e24886bb04be04bc33e87f7240604bc12f84910d7619f43fb8f070f4224fc5cb8bcb05e71bb436a8ac516220bca3fbcf070f4224f45658945160624fc1b391e10a721fdc4d0ca99146a292417f89a08fef164425587a1127e246c5cb8bcb23c2483c9068c930dda1b543a787f7004e136c0b286cd05461c4c4f2920a9e0f29341d38b1289231d64052812f23c219f4248831d23d6187c49f8945127a2f2c5cb8b0325aa3c1c3b48be319261b546538027085a05941518a7b13e2205c22d88511f661972783cbfb153229ac53c845b0a4e3c1c8dcc65d0692202a248c25f06ce04bc8f0867d22d64b5424884ab235e480a248c17d15ea1d343b285910f0614fc837846b0a2a492c248516b82fa19f412f879b127a2b2c4a28b03127e2e5c1b3812f23c214e42c884ab22d646bc4c989fd13922a645358a8f149230248238ac50b5e1c4c388881f0b5a1bd462a51af8f362514581893f12362e5c5e591af149629044f2897b148e329c64986ed0b5e116c1d486cd18aa3ffc32e51af8f3624fc5cb87f6a2d71afc11b91e10f8a19f454d8aa1149a28144cd8a9314de0e9c3cc893f128a25245e58b9718722c0c4048ca71f7216bc696845b18aa2b7c32e892710e20b446688721101e449a88ec713103d44065478b53143d43de29885331601269e8f08a9b1542293450289d113362a4c5378d4d194e31c411189a69f4f2a6459b8a789e1b29945208eaf8a4e44726a4ca5d14a6488c62746638e1a1ccc04d8013002200544908d2d11d90e66183836c84bf04bc33e8f770cfa1e6433186bb08e2097c2db85390a8604bc8f0867d0afa24fc4a2894717962e5c58188f5073238549908eaf0cfa3522331c25f0b6e14e42a1812f23c219f42be8799127e2f2c5cb83990cca029466786eb1a3e296a12fc17d1e1a04bc33e8fa70f321aec29c91e1127e24f44a38bcb12362b2c5e2825f1c2a198c54c8a352676296a331c5390b2212ac5c58ccf0ab6031c93581970fd21c3458e90de84bf2e5c4488bcf0a72097c24a86629f4f14e433e8799127e2e5c5e788910b223d8c332825e9e1b04bc33e8f0d1eef43d43cc4f0d8c3e24fc5cb85390a863c342db812f0eb202948f0867d0afa0e6433284710d763c643cc893f128a251c5e58b0311ea4c846a48eaf93262a6452d8a8f1536287c68f86f509dd35269908d491bea1016550899b152628e42028a229a9325fc52e8a5914562854202ca0309dd0e668f0867d1d5e11c435d87a1127e24f45e78bfb080a264c4fe89c9146a296c5478a4907320e4c59c85af0b5a0c0419381e518aa22a477e8caa880b2f3c5e5920f080a347c1cb86ed0c42352452644059796483c0138a3f13d2101452f4eaf8f3224fc4a2893d128e25246868bcf16062fec47a88090f821374990919b1f4e264c4e48a9914b62a3c5248a9b1d5e16bc7bb86f515be1c443898aba9f4f1bb437c8aa1149a27444cd8a5f1526313c59c8f711ea63e9a786c12f1e1a187c87ac93f200b2e5c6eb4ca58a4e3292786cf0d02fa1d64052812f0cfa14e490d8b8b0c3e462c8178553127e24f44a3814f018e03b45e58b9715962f140cb857b20de1aec3c28365200a437c73a8a99267628d286fca9316a6288a802ca5b1cea297a786c759014a04bc30f893f172e2f3c448825f1baf4c949018d1f0dda4b52609c3930602238212fcb8b026640bc063825f112b347c609425f9a4a1f0444a9308825f05f412f87591bae37340a28fbd0e4a1c040978f0d0bae17646d1801524d93ef682687851ac53c368138f0a825f097c6e68dd7028a05f439287010dd604bc33e853920922b242cb85d91b4613246ec8ef187be0dbc0404dd784be1bac097867d1bad379e68f8a5b14ba17b49164dd78f32343649f8b971a3e24fc5cb8c13958a28fa5fcc5390b2604fc87a83a48937126c2a949758022440c09b8c131e190e9629c82ad8b2649ac2ad425f84be04bc0be87250cfa0e941568bf90d7609844ba85b70bb2368c8108799124200ec47d88f7006223b400f893f127a0e9c17f85ed17962f3c5fd8325161645ac6538f5303d2058c77e8ad492eb41243f1827f21bd0ab60be812f04be0e9468682610bb240842eb85b710521c940528de70d764bf4810820f076a098429c8081055a375c4ba42ad876a1c9415692cf0fc9379e33e86bf01e21e643b9893f127a251c17b8b97179e2fec47a93211f7934360be83a510521c9492f43a584be0294097817d0e4a19f43b283a5076a343435f8ef10b6e175c2ec87d920421e6449f893d128e2e5c5e78bfb11ea4c8413092831f7a36ae0408dab00d603948174dab8ece36ac13c8de69f7b3ef40089103026e026c490803111da007c59c8f53189e3ee47b88fa783d214cc56d4ef1874a1d9412f8539014a05f439283d30b264a0c65a4d0d82fa04bc1d283b504be029435d8d0d0bae1764810820f04c24bf4744d1210a7202046d5806b1baf050c072855502e615bc0dc4dab84f241a2686c25f22420e9429c80a502fa1c941e98593196b) (ReplayFast.packedGroup 6 0x38ac0f54405860e326a107d06f0f0617b43f4820f0e4a101448546bf8a66170458046399b9a0a42202c405154d011e0978a95008e46a224dcca5129d083e33e87e90e1a302432c8a71043e1aec51d4047808e19f40978a9d14c20e5c6498955129e223c6638c11110e1d0c551820f0b6e268414eca09133e19f435d8a7108b6337c2128be11b6a15a2107ca61072e0efc183836d02662e2a023c12f152a298454e8aa3141227544cf817d0cfa2a9c392820f0c7216dc14e87e50f020efc18382e7110a22cc469890b267628ec35d8a7108b6313c7a98be10ad23884299822116121fd4023912685cf0e5c5cb88911a3e0dac37589b4853b04bc0be8d5b0bae16dc3928a95153a2a8c50489d5133e19f416c82df05ce221444d88d312164cec51d86bb14e2160422d8c4f1ea61bac6e685ad17c214cc93e815304422bcc56d8e2f165e0a7462a42e7825e05f46ad82df05b2175c392853915462a742f68bcb172e333c68f86eb05ce126c2c046398e4a1fa43f18bf90f02373437186e1248620a431c420f82fa04bc55387250a722a8c54e85ed0cfa1d6405288c312161fdc2ec87d91ab6408448386bf041e486c65c89a7a3160202107c7590bb2408405283b5041e098474449078ece1d6433e86bb14e2116c5f0821505d209e486b89068fef04bc553875902fa02943b287250fed268699d8a3a8fef098494187f6933b080c4c448c38eb202943b2872514c22f3c1309283118617643ec8d5b204224d44838a3b132a462c52749078eca1d6405292830a721aec33283b51b55230e13080a50e4a1fde65a8b8a8ac329f43cc8f5114bd146e49e8acb128a2c0c49f821f060e2672219c7110cba0c1c45485310a662c2458085c11af910163a7870d0fd10bce29885330a35097e500847d13d9087626d82a302ca239c2a28e96825f05f412f82f3043a0c4409791e10cfa1e6449f894717962e5c48d88f5080a10cc90185b7264217642eb857d09ee0f7c966924b21e110ce202821d0866097c09791e1240605f433e87991292202449f8bcb0cfa2f8c01384db23a62bd43c1853f1f4a41bc925921c880b087409792d4843b097c1798311025e478433e821d0ac216dc20286bb0f3224fc4a2893d128e2c0c5658bfb11ea4c843fb8993153228d410f91c10cba157c499856506120c2c46144058cfa1e6449f8945127a251c5e58b0317f623d42029321132646bc54c4561843a05f4219825f05e60c4409791e10cfa158435d87990fee24fc4a2893d132627f454c8a3516062b2c8e0821f11061974386855f0fd224cc1de830906160d4c461c107119d1fde33e8799127e2f2c5cb8ccf1e320d9473a45618a724a2433244058a72333c332421d85e604bc8f0867d15362a8450289d113362a4c3cc893f128a251c5e58b03178a23d466791eb08e21aec78c8a39080a288c50185c10b7a06bc2d685af205e2b7c0638abb022e0874277c5610cb90bce097867d09de2db417944918026005447642f38cfa13bc17985b7025e2682179c4910d7613bc097867d05e5124633e84ef0f3205f4219812f09221da44a28b03127e2e5c277843304be04bc8f0817d0cfa480c9068d2d120e1c3481344ef8cfa04bc4d386bb0a861e8449f893d17f611c43fb85b71186251c47a894516062e5c29c91e1241a34ec4c989fd151e292456286eb0dea029427790a1143d34ee3d0894711ea24f45fd8f3f127d1fde33e89a70d76097c09787f6934f05f4219825f025e478433e916b0b6e269c3cc894711ea16dc990893d17f62514581893f179e2e5c90692911a76264c5358a8f14923d4c22d8c4f074e2b1432e85330dea072496e4d3b8f32251c47a85b7264217642eb893f12362e5c5e5857d0dda37641ef8d630f0a13da4d3cf070f31241e4a48809127e2f2c0be867d17c62f9c26d91d289231e644a48809127a2b2c4a28b03127e2e5c5e58a9b154229345498a6f1a5a1c347dc87e9077a3c1c2de89a68867097c09791e102fa19f42be84910b6e1f64483831108661e6449f894717962e5c48d88f526424b5490184f797c6324c37686d5004e136c1c8816505460e1c62a826d11761b2427b86cc88670c440be87d30fb217642eb8759014a1d9429c878d25ae107c00a866509d61aec6f090e904ee10ca483c4910b6e04bc33e890713422db635d82f3a5aa1e6449f8b9717960bcc90149a18f3224f45fd893f172e2db43b48fa71a761bb42168ac51485241e0be84910fb217642eb85b70eb21d9c3a6876504be04bc8f0867d0a86187c49f8945127a251c5818acb17f623d448384710d7626844618f3f972e2f2c8f0920d241e324c5f384db02ca2e5c6498bcb0daa0a8c90793212469230e5e591e115362a845268a05133628e49078a030c9e07bc79f86f71185241e4a388f5127a2fec4a28b03127e2e5c29c91e10cfa4c84783920d120e264c8d7ca6b1812116c7a98d7d13f71c444fd49078cfa24fc5cb80a506ce46bc25584eb0b2e241c8fa4fb396021972483c6bf0cfa324c3768391120e3762783c94711ea4c8449e8bfb128a2c0c49f8b9723c22a6c5508a4d13a2266c5498a6f08b63ee47a98c4f0cba14cc97844a180321332248c25f025e47842488f071f66187c96a92031292202449f8b9717960c4435d817d0eb202943b2867d17c6324c36a802709b60e440f18af523a6))) (q (q (ReplayFast.packedGroup 6 0x15f433e80470d6e1aac35c88d516124784279870f223639da279cdd109e5219e4338d0696132a7c9ab8a5a90cf19f402386ab11aa1adc433876912c747844b18a9f1342476c6234963885a203470792d490cf478453b8a55130e27c44de8a6514f22a044cc85bf0fe63d0c4af886712c52c163768be31aa223f43878b351919258e8f08c0912162c0c5e589630f964ac42168dfc95af3efc52849b594de1c3c53949a1a4122a7a4ccca7d0e1e2a0246ac0470fda1e3c71e87e30e8a029409780470fda1e3c3f186b90d561adc33e870d11aa47844cc8307264923568f08a5d11aa2a824ccc9990a4e241c9114999905a1dfc581888d18122ff2483ca65041e28ba46aca9914f629b4376842d060e496a461c3071db643b2435c307072e347c1df8f8a905328dc51c85f5145e3abc51447f795424cec51c47e980ce13323ebcaf11445162652c8b53142915ae09b8b3922050b061fa83f7058205dc435441b89b64182177ca490bda292a0d1cbaf034602020f5c4c712d505f618390f881ef0e5c52d408da45e1faa023c04701ee0bbc0be808d25fd05f60be804705de03dc35781eb0ad61fa430187250dfa106a2b5c04701ee05f417781eb0e623e94813878115921fda0f5c17d0eb21d340f588c30c06106e8718e2b0dc6473c143875083d71d640f58588868f17d410742ef81ee298402386ad14e21abc51d8aa302fa116c1838aa3030e0a441df85eb0bea2214553872505cd0a4699d8aa2841f116c0c3d33b160a43b207bc0470d5e1ab40be867d041e061c2db85d70bb202343cc893d17f61f5c35686fd0ad60bbc1a3408d82fa17642eb86ad0d5e18dc29c841b052203dc0468bf10aa640bc075857a81ef05f435686af0cfa1e043038d6301ed0a460be86370eb21f6446a808c830f011c107829102fa1ab4357867d030e20a446187e9920e02343838bf10e8a32c40a287e90fc634bc925878521d23f22483c8c302fa1ab4357867d0f0218143038d630ea203da461c17d0d5a1abc31b867d0eb20234302860711aa1d441ef80f7802203da414c67d02fa011c35786ad041e0a440c387310b123e9481387810fef02345f881450b2516263ac85890119061e30187250dfa438c71586e305120a1c3a8801101361e6401d80311242238c00f801d08b6087c4a2893d0a4e40c45818acb17f6313c0c390ed0cbe1dec2fc8fe11b8e13f4411475195ea01fa148c17d0ea20a4435686af0c6e19f4046860711aa162457a83df07c203da3a8cbf1028a2e2a2c4c6050c0e32a2148c6030e4a1bf4371827f20910a263018290841f05f410780470d5a16dc35786370cfa0a242c487d70e17180c39286fd10521d4498545898a7219943cc85390b11106e29c86030e4a1bf420d86e2851305f410780470d5a16dc35786370cfa1d643a682890fae011c29c867d0c6e1abc35687990cca162649e8acb1a1a34943e088e126a228fa144c5d90bae180c37186e1175e13242c4841b0f32487449e801117f609e49a282891331106e3328998841f011c35686af0c6e05f433e820f20de1e043c1870b0fd21c343a287250fee1fa4392841a8fef19143cc893d15962ff44a28b03127e2f3c0f186651a4a40bc0638329149a337c525470b82fa083c83780470d5e19f438587f70837230c3cc893f11221e0c9928593060e04cc20d839891870efc99247f782fa083c83780470c6e1ab43c187810eb219143328d2503c619f43cc893f179e1fdc81780c706520efc51f47f78cfa011c3cc893d159624fc4488bcf0c6e1e043ac864503c61abc6928b8b205e04cc063839906524d3c51f470b808e18dc0be820f20de1e043ac86450e9a1e0c37186e10556074426493452646164a1ccca5d072e0e6220dc93d159624fc20d85610a4e24ca2b0ca551bfe38da20dc56114721dec567429d826e0e74881420f8cfa011c357820f0f3224f456583bd264a0c1c1a691530b5233aa107c0470c6e04be5c5902f032e49aa023c12f02fa011c1078d5b0ad62a9c1ef85b715462a742f68a090cfa15f414e831109ee20e497f853908360294274870b21d2422a14eca9d154e1bb4551867d149e3da456291df12aa30446638fc3053a28ea2b5c56b0eb237340a28fbc8ad70a1439983df202e2fb437242579ab61ccc1ef8da30ad5083e097817d008e2a8c54e85ed141219f42be825720de1e0c3c28af5041e1d643a680a5152a2b5c55384f7107246a420dc12f152a106c17f8a4f0cca3c648178a250ecb031c5a944f797962e5c48d84f6883704bc54a8aa30cfa1d9481786651e32031c35d8a25147606bc081821f2076424a12bc12f02fa011c1ef83e1239e1cc420d8fa5204e1e043c292ff02fa0f7c1f091cf0de21fdc17f8a4f15ea2e2c2c884c3028a0ddc25c806b03fa0cfc621825723a91fde0be83df07c2473c33e8af517161644261814506ee0e0c25c806b0eca07f48f191d504ae0cfa3b2ca9d154e1bb45278f6923be3d1c21191488de3131c750441b825e2a5420d91a883d70a443c381ea88371d64052817d0faa1d94097804707be0f848e78a9d154614e40f587f705fa0bfc527921b0f1a106c30986f100d612e42c846f187621bc220dc41f08364b223fbc3df07c2473c3ac853903d62a9c3768af517161644261814506ee0e0c25c806b20d21bc40fb8a4f1ed224e451d41eb898e) (ReplayFast.packedGroup 6 0x96653b8a8114ca0e5c1e285bf09e6235412c895f0efa253c44885af0b5a3c5c65c4ccd9d3633342d48527060e3a5a74dc6030dfa18fc3209297041208048854e7b918e02e41dc842b1cf53a5e54b84f3152624cc4af429b872e29dc5408a43078a16fc2d785ad19722f74706829b12be22449094e7b9cf629649118a6314a63a261e588d49cf701d46668e2b1c93180c37e863f0c824a5c10281fb2215333653b8a8114ca0efc46a8525199911be3c78d450fda11ba05cc8c7077202e43c7842b18422c5c3f687330e6238f43dc83e306ba065c2c987870a8214fc742807f165207fc17d87770e0e10723fbc887109217d43fb4dab84022ca26c0d30f085e1b9a693c1430189231e992842b077236ac7248e7b118e15cc1ad87bd0f021e0c3c291570b2604cc2d48a9714660e5c6c093192675231e21583b91b56392473d8df70b522a5c2938397077e231c64083070bd617d44438a930dfa349a73dca5514ee2a041e28bdd12c2221c725857306b61ef43c0878522ae4cfa725cd3b14a939269928dab077210ac03a85610ae60d740268da10f7a1e043c18ccd1c561bf41e982890c8211b410284a70ea61dac3718879190538ae69283971c1e1f0c2d492d50a4e2a5c1df85f510923e32707c955129e2dbc279917d215a2aa2666cccd14ed15866f08df70b52398c1cb898f138a27e45238561152d37de2d48a1c9bc329dc5408a4314320f147968e7b17b925be1ad896e9bb305cc0c881b89b6b1e340e986409a770efc69d4dab885635142b980b98fda38f43c783b908561ee458b873307c606440cb80b91b471fb471e878f08562c5c3998c211ad208cc6a887870f16150429f807f04022cac91881e09aa3065c2c940b9876a0d7c2c987870a8214fc05c807f03f605cc5954d3b94ee28640ab8ccf977a32020e6c887060e3604424836b170a07341118354995317b44428889110e22a458189610a6214cc48c8be11af62c022b0c3c5199d0ee61dc87ed1c7a1e3c58b842b0f720ef43868c2119520d642b04d2f860e21cc99d45619a0e47846eb8955129e221c66385610a4e202c1838a2b11061a0c52d4ca987721fb471e8b170e661c3461091e11bae255469283e3195221240cb84ab0a4a1662654c95512ae212448f852712c729e458e8a7c87730ee46838ca9131e27144fc8a8f14ee296454b85ed078a149c4b18a471cc6340642482a092c70d6c4b14ca9995216a46804ca986b20d6c99285a91951333e0698c179e9e0a824cec6810e850ee66678a91152e2a3c2f68a5914ee27e44e2898f0a4e0ee45238e631c9221244af89551cee17446b38ac50b66451c38d85d322850ee66678a59152e2a4454785ed072e29dc2938c17085626741dc87bc982f1e0c2c98133060e49946c0499d94ee149c52c8963943a231e18388a9110a31621dccccf151e29dc5488a970a4e17b4215857314d21a044b188c707a6474460b85930b2205ac26383b91b9a03c44ce82b30bbe1e943bb499da43a0c5406f899d0685305e54885ed14ee149c2b98a690d0210b452c83c5072e1e1c1838c169a033d6c52a8a7914860c041cb83c50bda2f744b0895f109222442928ec4999f333c6834ceb856e01aa667c42b0afa4c9490185a90b5e16b454085bf072e383437c8cb90f7a1e0c666c593026632d265cc98713e231544218a810b7e359c4af889112c230441e28cb90ae62fb265cc7692652116c3be8f2f0ad132d62d48a81077e0c1c60e83971d3503ce05a816901e532c61ae87bc96132c243b44ca995020efc50c8561177a3c42652ca8f152e28cc6fb8a9297db2a045f68a189937295453c85ed120d311e3448a3491872a3c52c8a690bda230a5c9ca5b14922a7c53c8a8f143e0f145c9494d929a31c20bfc3bf02fd30c652a8a43211228ba598c01111d920b615882b30689124600884908857011c35b86ab0d72014c2158c21105a297451b8aa51662479c03a8be9261a0f541838961110e42fa60bcf8110923402598c82d1a0d219e0819028905b011c355842b184220b453186b714e61ae422d8a9f0bda061c51e482d8856011c61086b70d72014c355882d10ce296c8ed807517d24a02433c6b90d561adc2f68b311456294c52c845b0b7e219c60d4b3180a601d45f48b3114d237449108a1697f32ef499d4b3187aa116c5988a1114660c1c8944bed8b7e48825f4c0ed06b615c48034baf99960d4a5b6cc6b0206426446d4b3188b617b40c348c7885a2db417e880b11fa231c59890e10a912db62168341067e031c0f18be8965f073c01f4b09878a235622d8c16905b011c41693250d6e1da42f686b911aa230e5198a7708b6149c46148d591aa2c164af8c3091ab17b435c8e4b1f12116c6188867999243b2416c0470d56480a279d2ef0e1e39da215c8d5008e1aac8f086b90d6e19f42158a5d146e2a644e68a0115222a945508a6d23ce4c3418389611092240429885330daa329c2d781ec8857235402386ab23c21ae435b867d161213cc5398a631552380454b845b141a27644d18a3d191a2c14183890b160610ac212882d179614cc2d7894289e719f402386b70d561ae446a8867161214e48f0857d09e62cbc52f8a930b7e3d0c03a8b890b7e116c51c8a0513a2266c5118ccd1fda10ac47e894f1406163c2d78bdd18aa25846088cc70ad244c4080881e965f)) (q (ReplayFast.packedGroup 6 0x131c39387f7164a020a089ccff0936044a3fdc3191b9e3f3465180c4822720345848a7b14f217b41d38a77137a27c44c382ff183a0f2c46181130b5e2584298853310f61fea584d2031a0e149c2f685a9131e27144fc88c2920f1f343e483bd0e1a0dba461c2ff079634023fbc60f1fe9194635b8d9c89371e5c05b878f07730edc3f68fa507721764613801124d9113e7868c9a880b1324143807e87731fb41db8e3d24960f8493842ef820e041455e4259840e39ea0e6c1af1902323c84940b7816e4bfa05cc6031e6d02de683932504b202dc05c85b705de33fc0e685ed23ae1aac2fa85eb07723f1c2d48a971cf228ca1dcc6eb0dfa383455442ef8bea02e42db85d70bb20bbc1aac7ed0f1e35a42fa83550fda1e3c35589030ef217ac1dc8c31100e288a1dcc80721850d562f6877b0bd6478451a863b0e4a4cec173888485df17ac1778a4d186204da12ccd07264a02dc12c80b906aa16dc74083070a4e21244b087cd10190d563f680b90bb21e3c5888d6906aa0ee43f6878f1ad211bc3558a35041e29aa1dcc0b90d6e175c2ec87ed0f1e1f142db83b91cde113c0088013077e00ec018801f08090ee67d383b886ab0d5430a85a911850d563f6878f0d6e0d5439287e507730f8c16c876f0dd6126c68f43558c2a375c4aa8527060e1fda12cc0b7148619440e6ca77017215f40e68a790d5609643018e9b0dfa0a2431f86410bc2110421b820104122fb40ce819300fe01ac1ad857301ba04aa12cc6ab150216dc6b38961110e355c69d835b26763a8451782351c62081c13182591be60ee43df41cd872e2a0405c85b71ace257c4488b9712c2261c53b89f10afa451c3e185af09ba206c62a886d10860e5c4438a81078a26f44c38a77196a0c1c0e68b8506d632ac0e383548ca31e3c3f68d691a760a6c48340b7816e4bfa2d5c651202905fe0bf87b68ac3040c50b417f822a1efa05bd0f902fe341c99280b70bea17b43bc831d0b5601d435c85611c622c2465c92d296132a7c5848a8e8ac30c742b045ab94aa29dc54080751bc20f1471888d514c902de76d85d90bae16dc99287ed0f1e17d42f685eb016e16ac3998e6f05b2475c7a7c6ab1d76148e3ba85230edd16ae3f6878f00220054009892b0b5623b205bcf0d072e02dc61891d69e1b16a483e4edb8bb2175c2f685eb244a29e464d8c318f1e30c4737417f82fe341a64dc011002a326a737c7ed0e661f92718c573009a1af471885e1033a064c6b74e2b8022005400989209c1f0d746c54c9b802600723fdccdd064e07a43fd417f82fe43e2618c6fd24852bb6159877285371adc2b98d4482ff4c942db830102fe0a6c29388490b5225846b38a9685370c042db857d150227c453b89871ace38341e284dd0b5e25844af8849172e2244292853324563c5c0998c550b2e210c285813b02ea17820bfc17f0bae176418e829b0fda1e3c39287e515da16ac2938301101616a44a7887720fa2a3c562899505b21bac51986b90edd2bb629383970602202c2d488771db50a6e3f6878f0e4a1f9469d83e305b20a6c2d5cebb0e150a6e53c829b0d721adc64d429b8ede1dd437585231b4230c20bfc301063a05fc7078dd700ea1aac2b0835d1c560c047078dd7063a4b5456286eb00ea16dc2be8a8113320a6c73785ab1be6149409987810b2e3a7431f417f8b6e1e3c3f6817f0d56351478683970602149c40585a91a9e21dc22d8c4915d93c3635587b91a763aec1ae8906905314c422e8d4e82ff0c046eb8955129e21ec4438cc71092149c44787ed063a27c44c38a7d14f2265429888291e9e3684786845b0d0234b45f0871102fd446e4238b84a2170a9466e50f981724bfa0e6c3d50399250e3418942902b1c5c40a50e38a72438a59dc685167543c602692f8a1771bf485d4ae985fe2ba2407c091101d34b63408d2ca1cf0d3c0838105238d427e341909e9063394c4184943a196250a871d2510aa5146e343851a8ca300dc32850e18d1a193a867c093219d360e8658d82961f1dec58750bb8c064c2a858c61524312ffe1038bfe9277432c49d48c986222322407c021101d339e3068ce6a15b1a448cc50a7843e455284cc67f22893f261888fc8832b49d40ca508b8d0644c2678c06919e138d60cf8e34a0c317d48e0505780364492045c30101153bc639e8ef099b30c0466c5055833e4b3281dc313230140ae3c99054a05314f48b650278c02415a03dc53d00f5401e29c85969e4f1e4c8534e138c22384a740c3671e4d134e2698e809fdb143c2344fe1862646527e1c08921753ef6269902a941f18045074fa78fc2468a7c6c41121610f0e1e181a920053e2e048809307f9209e45388270ac616f425b4f818e26088c9134f518b7e3662144c6fd0511028e05182749e5b29a45208f2d142d16ae1e28ac70b5648aa7a7cc8114313cfe28484a69e671ddc28380f09e5f210c09d4f11a67628ca783cc6f04d13b6e6248a1c9d5f138c31f4cab8a6632aa750c20121cd392685f8a1095d3034c5744cb99c9232e274bc20706b239ee8738d4984d6099c17b8234868f288c50b8347142133360f18cdc9973180c37e863f0c824a5c7994c0d86ba1efa463c7830b2513ce384863e87731d8460640b99a0e39ec05c88c7077210ac74d8cb914b2298c2df84f31696352265cc42b0772231c73d80b91999) (ReplayFast.packedGroup 6 0x10742708eaea05b116c81649b5936a29b2892c0691e15442e18b9205070e0e3c15992b29e6f413c79b83e8a1f317d436444eb897a13aa86dc6050c0e0202623c6050c0e020a0cacd65032a10dc0414bf386322fca45bc8b7188e29aa85dca6b15323d6451a462f8c5e2a6a842d0e906ee138c2ca4c47988e2a62826c7cd119b23343e14ff585f60aa415983869edb0ae41084f5d9e2247c42c94115822a294279bc2d90ee93ca600d8e869e232bd4140827715820202786c4f30c7e138c0354ef1a0e20fda6f9c35d1be526664cc8a7a9db7266c4e88a0515c13b464c989c913fa2b82755cccb18353a7e7888a5893bf181c4ef4e9ba2e20e3274bc7770eda0b6c17d47a78f4e29aa71aca9114661a2474f47a794da26d43d38a2c9c2f1814303801c9b3b1bb45264d858f8635e696a86ed240535d617b82689a930c5c7944d3b8422352269bcf5d142533fe3598e9693c74a7450346d9856e084a237c6bd0f6d10ee15d83ba82271e5c05b843b08de044c36c8a7919fe4bb454046d98f2e02dc6ce8113087611bc68385a91949044e21d811308de47843cb80b7062221bc36c8a7b130e27c453b8a791502266453e87f30dda25844af85ad0b5e24046638b97123634b43e1914712c60e4440b91e9115a078c4f1862890df1e3c3f68d688db3341c089846f0a4e10ec8f08797016e16a44c789c513f22a3c54b8a9307961c3c37687cb1c8a257c1858309172e246c3e185b3228e1b1c2d88391102e12ac88c903b0ff20ffc90e463986161fe2237c797016e044c188849b08de1e3c5f687ed18421fdc7d285d924dd126e1888611050e35e48e187270026052c1c6886f21d111be0898797016e0c442378781093618e46ab8797016e044c188846f0f02126c28e8639033e13ec88c4639829a1e1c69b86d90b3111be089843b0f2e02dc1888d7908de18e400c8541029a147469d8d851c2e35d471a8bb09c2f43ac260911888df1e5c05b81131af20c441ac81830c72150428e846f23d243ac37f84c11c2d11be0a685410622361474d833d1b9e11ba74dc14d0a8203147038af49b0b037c08480c48c731e5c05b81131af20c4424d921d0f0618e26bcc729050a470a31cc4c902261e5c05b884d002a0fa431c806724c5126e3fb849b010201fc2274c2797da004c9258c269aeb053418890e9067613040628e070b3134ee93c820d056e18b236cc4c121d111be2a08f0a88771e5c05b8113062210ec3c786ab19fe0edc3f6846f1f4a1b6469d86050c0e1d440088d748ea317643a84d758c0e18148fd4d3b86221e34744853f189239e403584cd002605142ec859498931c1c6c246d98fda1aac6a2878f0fee312439291cb21751106301831104021b6221dc797016e044c1888d3b0d5610ec2208d750f0e18143038e9b029a35e47e6870904120ec471a92cf0a393a6e3038605243935e61888af5029a381c464833b018935d67448d79003608045958067076605146ba8bb105020fa404384cd246d35e67448d791cf13a260328209165539e6874806b028a2322220c43b022634ec3558797016e3a847448d790f0218143de85771cf21104290820721b6381457a80409d130c4487490eb0682082407988c89af31c1c744443b822634ec3558797016e0d6c48a8ea10e0e35e453d8a77150229f460e8961198e10ec31f86470f02081c4b78dff14ca116c5e0443b89c210ec7b64d799d56149c3cb80b70226245438386ab06b63a8469d83111d121e043de896f1d363b6c5488a931da228cc53483cb08b61a246bc8e449db7341c29383cb11aa1da274dc6ab040e3a5c0908c1e9d1318fc270843b2232487273dc521094539e687587070882357269dc797016e044c18886030d56312437e90170c82080469d926321d24a9c1f48dcf0ea134ee22084c10876446400e8937125e248447b85271d1124561ad8914999b1acc1ac9156922b0c4487490eb06820824074806a85931914052864082270b2468281130f2e02dc48a870d199a34ec54b878f076e1fb458b8fa50bb241f269dc70d0d561c3c7688a930dfa0a2432090170dc21b8c83e82ab029610148e28541063247346e7819d2471245648a8961199a1e5c05b8beb152e1e3c69d4e319f9a0a2a6c3c45d1b0d24561648b11122a0b243cb80b71b3b1e3c2d48d3b876e1fb47d284d720f934063c783b70fda3e9426b90c28d2b1e3c34a4ccd8b520b22624c6ab0171245644382c90a4e16a44c789c513f22a5c2d5c2ff0b56230a34ac3b70fda3e9409b84d78bb20f843f342f385fe3122164c1130f2e02dc53d8a4314ee33fc5408c8519fe0e9c355887b0592266430186fd199a1902164ca7719fe2a043f982c9209628ba164ccff15021fcc4af8b970b5a16bc562887b0c2a0b2417983a722150bce11b8cc7182216fc4de89f1130e1e5c56f881b18aa245449186950df6116c62782f317810b2667f8a810fe6257c5cb85ad0b5e2b1448d8cc710f616fc1d389f1130e18541b3857d2216206c02e886d124622fc37d85f52306281c48c82c908ba135a67fc78f076e1fb47d28b091936176471e4cb987c2309a65acb31184e12445f6cbed063205348264c27829607546134b3187be492c1f080151661309e04285d9184e1d42658c57318631af46584c27899242125f6c73d050a3bc430784c90dd12c261ef92728937)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d8c47986e4868f093c4d3402b80561e3c7d291870e4a30843f285d9077a0d1c43786b91a8a148c2b882f7218641f409b87e9835e040c2c0c2ff17790d1e3c7802b0e4a1f941de8c210bb216dc8c38fa50a72014c1a383b71c56026c95e845b043e1a242c08137074e36e4638894d218622241758b031e9e2f845984581a57a0c443c68c070bd62fa43da90c2868f00ac8c3870b0f1e1c943f283bd1f4a14e41a382df05b216043758dcd11e6486c2a9855b018e15c44e78cbf0bda1fa468f8a2b14a61ed450a47e992aa1fa44808a1119aa284a479cf630c621ba2015c78f1f4a00aa34ac5711fed0d561ac8c60805700ac3c7853906aa15c47fb8ae51a8a1aac47984d70d2a3e7c04d801500264af424882ff074e24ac376893891e70d542b88d450d56438a1aad18700561e3c1aa84d71a02026c00a8011002641f471581031256007c01d81af08b617d43da92bd10de1a5417f8bbd077a0f243f385b70ad236e44148d4f182214cc479904116012ef61a78bbd1a991ed663e877d07e10d56015878f0a720d1c1aa886f1a4a1ed43f385d9218641f488183bf1a532bc45de81568f6b0f8c3f08d5086ab00ac1a391870f1e34a435587b906be368c3f385b70bb2026c88183550f69368e1f187e11b4534a601591870a7247843da85d91c7a24a409747b58136430c7159103257a0c1c63e43478f1e2c5c3f285d907c500ae3c791871ac61ccc73782d90a461aac015857121c500ae8c3878f1ac61ccc73782d90a461ae435591e1077a021429c802b0f1a1ed43758fcf1a52408c0638347139d32fe5478a1f039a296a4e7ca211522073452e4347939e0d1c50a49cf85fa1fa468f8a2b18fa294a3f4c95512b220ec44388090b12055c74f47b58a4614e43b980a501e2156c26f930280571aac65f91d5005614e42a9855b26061ed420f8081099a47444e7402b997e14e42ad93030056107c3f451d58c6202928e9d0c1071511be2b6846ea04714e4811902ea397175c5ec4b4f8d622d3a5cfc5d7173d471e63e845b0ef231aa63ec45b043e040c63e90eca1a70c5458f47398e72434a8e0c469224d111e5948e87041601a422351af9d5e105c89351a98e721ba21dcc1130f220ee420e51a3829617643a8853f0b254666395916493e7006c00984690e8227ca8cac35b130144c630683170026492c3a09130a3031d04040846313a545c61ef8f26a2db1cfc2338670883b044c20e87fb0c161834304916d0296067c842516d82261fec304860d0f1210748b8814d22d9322e6f58c8aa2db355c894c3e91b494216042807f063236926b9cc290025258e11792488ff710742db81130f221a7c71887fb062e30a4009814b033e373c1c781d522620e440e8870d101a1f244af8b971b0a1f0c3758ea48ff7044c3c8841d0d3e38c47c2916b12c61c8c69f87ab238a05146b987fb007e3d26264884c9ae72c646b9916492c7044c3c8869f1f0a45ac20e8f4902961fec01f89631637105c4264963822610747a4808502961e4434f8f8522d616dc33886770e1a08bc2cb84ab1d3a45b440687c912be2e5c48d89631b0a16a49338a4716362a4a7a4c7910d3e1784718c50f0a2619c23fdc19d033e1fea6d2ce31071d35ce39c82850dd22fcc26480409adf0b6c16b867285c30b7417086729a8f292464ccd47143d30565288d47144d1eae13f87010dc51076089841d15ea45c220ec1130d3e36943c89195185247b48d181130f221a7c8ca8c29062e006c6d283bd1632052c20e8c1508d232642ca8d6f21d20ec4842852105f61eac33687708f570e443c886730e1a1eaa6b7c317002e0e340e891812685326600b835903f235ca60ac3170d3e1e4433886770e1a073c0eb838d07220ecc59587ab901a1f2c4af8b971b0910768ca8da5062e044c3c8869f1632473429281910336052c8d1801b077a10741c6826d03a2075c33b867308a211a438687ab101a46642d491288f571a7c3c886730e1a19dc2288d6f1e92203460a87cb1932257c37685ef0f553d2634f87910ce619dc6248ab11e92121c3a58264883b10746f5c0671bd5468e8ca831702261a7c6d283bd0f22126c39182871c2619cc3718145042a1bac1c68391101a1f0c8268955110e16fc6388a46a33328cc523904b0f95305660a8a8ea32b044c34f87911f0a46543968eaf0ce2166423390eea32b369408987910d3e473458c516d8d3e1e44558863f04961d1c3dc4f858a7e150401f4b19a24e01e458c86729ebf1b1c7af87ca9b4b2bd4089869f0f2245c48b6808701121cb480680970ce2119c0418b2f062e0dbc11481d71b4a0e3c0a2839108a21a7c7fa8d7717e210ec58f8525101a36144aa894f119630445b791831f0a031c1a1835b0b5231ac50e5183983a29da8b8c60b0c1a48728b6caf502261a7c3c8916d00360c5c614913100261c8c0a58fcd07120e3c0e881d70cee11a48b8918180ce10728b8c3bb1ae60d6c08581bb034135ce3288d72a2db2bd4089869f0f2200fc29f916c807f00fc0208676a2db16442c9814b224e105c0204abf88ce2afa8b5c311163d455618b91e4993329f454983cb149a326451151498112021c29f8ed70b21450e17f8a48a0af118c82b51318ce608b40eb91f922c9305660a8a9ea25329dc5408c158b7e30543f951278cee31bc3384eaf8a1a142433845958b2a) (q (ReplayFast.packedGroup 6 0x7c01888f705261a1422d8d7d0f3a041c49e8f751ee21c4488e437780fa00ac02385390afa3c1c188878d06ee443c318873307be13943b882f720df22dc3cc89451872097c581893f23c242ec27b8b149e0f0514211807d0056011c2ec85d70f3a24fc4a28bcb172e2c0c3318f0701e201ac22491f505ea1dc43758f5922c649a27acd20d15413c1e21184391bd62c4c476892b12421a2c5f14d5180fa00ac02385390cca0fb44ef902f0aa6031c2bd80eb01c22fc431f86051883248447b88fb0d0a0bfc90246638e66198c248867f013513462eb814502e2165c74d91f509990fb601585390cca01f402385d90bae16dc2be902f0aa6031c2bd80eb0246048426880f100d60fb487282f91e0e34ea1f6c29309a203c43ce894711ea4c844a28b03127e2e5c5e591e10cc634ec78490bb162a42c427b8c930dda483436a841b004e0bf40b283ed2522310269dc2f904d60ae43b844d18f3a251c47a9321128a2c0c49f8b971796478403484d11bd62c4c69d8f09116e42ec8588027162a13dc64986ed241a1b5417e816507da4a441518c41837e47c44544b15954229bc7ac8a3896270c5c009828124960e1a309c35722ad135e1ce8a4a86ef17642eb91f50026184a093c1490b2501f61bb853900fa46dc1e98ac908d227ac92b807880fb0ddc39a860900fa1e4c01585d70bb22cbc4ff83ef024e135a1f7c7350c120fbc264846913d601e416e8b7f0eb21b8a1f7c60923522c8c16f8b7e86ef1cac1f7837700fa14e458987930fd6023458a860b16312c563c987eb07c6023417184690ce92c4e3c98d50956725d4559807e92eb182c306807e8ccf14e42c88089010a35541d243ef86ee01f43c9872b20de1f8c3ac80a5025d0dde1bb869716290dde2ec85d70e560ddc8b2802b20aa1e4c4f985b700fa049c234867505ae0fbc22490b909ca1dc2093c0530a72006430591af13a64c0c2cb840f0aaa053c05d866506c215ec0b3812686ef1a8c3c985d70bb227cc03e802b0a720ddc6ad91f500221d9c332897486ef199c1bb90b901490dde3c985d70bb227cc3338081005601f41bb90e28ccf00ac35185d900fa14e400c87670cca199c6204767814a46fc7e7814e8ccf19f40158799127a2b2c49f8b970c160064351872b0f26175c2ec89f300fa14e433286670fca275c171867b082e4c0c2cb8555029e15ec0b385e28ccf182c351867d00561cac2ec87930a721d9c3ec86670cf6349410a90690f820d345898c930c7541a668f8a5b1456438451f46678032105c333859705d2053c032828ea0ab1e4c3a0822b0ce62c9e9078674962b1e4c2eb85d913e61804593843d09ad1bc695a8a5886ef2c54817407d8f260ddc304873517da2cbc37891b707c201f2597c7930bae176403e43778f2600ac898872b20aa45c483787e307c20dda55fc60b157e00521bbc759014a1a5c35185390b22164c57a86651dae05141bb8383165e18348ae809d225623b447d86ed21c12cbe76b807d1352142425c91ab00d62cbc83450558f2617642eb89f322621a8c34b872b005614e482a84692482356c008806300fa124495e892b13564754376900b0cca23ea920c02b0a72358c04087590632053488c80a51d3613343328deaa0ab44c435186970e561e4c015905523ea2e6c3b38759014a14e4332860b0b6e19f43c6902f05fa031c920858d082e19ec10a82dd07da0e2c23a83910f322c4c470893f14922e5c64952418c1610842cb8667070a0ba291cccab1ee148d62d791f0a4672c542a951318f2614e4898922d1ec64a242eb85d91ae649fc395916513a602040a69006a45b180421e89df245a1e32898c7930a7244c48b8872b0fd60f848b292318b222bd4913516d8f26182c8b652278f26489a916c319007d489e757860d098544c63c9802b0b6e175c2ec9131164e1cac1f791648f6303c43b843ef8a7219948178553018e15ec07080810c161e343398d6f13fe0bf410a83ed0dd61dc428b84750f3a24fc5e783ef244111d655386ed15390fb68f5879d127e251449e8bcb172e2f3c5d08acb24420fbc90c87b1240a29045268a2908ea0d3464983ed048d4886933930887df0fbc90cc68b0d1a28b21f7c7a1128e23d49028a4707de17a2902c3a716150fbe49e8acb127e2e5c526834d07de324a8f5ca4f1ed23d1a593c5d90bae1e4c015860109e6190c26b912723d6082c8fa8b2704563962711c137074e388a8e5ca95148e402c519402ba30e00aa6b0d1bf0aa5135e2eb85d9238100ae015878f09ae1fb434f872b1ac13e9611586749ac3472c3f187e50bb20f8c17192051631135e015878f0fda3e9434f872b09ae35848b2521186222e0c1d882ab071935466a887ea811b1cfc046520f8c1611a2905c78f0fda397a902c6750c163fb28fdc72b162d47e65cf80b287b714e41ed51f58bae176400a51f1995631528f6c1031f5a47b26f9c5711be547b60818f79160237e27fbc5391fed43be06385569f3b2f2c7ce4ff78bae1cec26386f10b32183c8774f9f802200540144b9f836e05b42ab475197da1d4447d8137029a2e7a7a7cc5503d232aa7a5d23f121500ae3f6802a9b470efc8814d0181c21562672c5710a7243ca667c955172e30446728e2098fb296450e8c81072e2ef64a88884976f3d2c6404b318ada2eda4d3cccf186d25362b8835e91e7) (ReplayFast.packedGroup 6 0x29b45488a4b14ba135c04d8d510f3a1bac49f893d0b5e40845e7889117f6020459c8f530b5a027c1528c551086487c56d466384c21bac6a841bf8bb2175c2db8bed23ea06fa2b5c0c10bae01f4015844b0bb216dc29c824f0cca06fc225824f008e1f6c33181db0f3215ac7158d0d0dd6199e81086668ad7011c3ed866303b61e644a28c3904be24f45fd893f179e2e5c225824f1a1a1bac810866720fa004409b84910ad616bc2d6801f0062313c7dc8f4e8ccf199c04046c385aa1dc2333c539246640ba331c5390bc7292c6098a5c837f2fb4613907d002238ac04d813705fe00ec00f80310d0a116c3ce83a7127e251449e8bcf16062fec1928c4f0ef2377c32e82a5037e48e2278c0ed24f6307c8e88207089102b63428799127a2fec4a28b031872116c6be8f53189e11dc7ba80ad020e1de42788fb289f30f2458043ed84121c243234377a52a3c6c6f640c180fa00ac02383ed01820ddc01585390b22164c332866726a613847b18d551dda155c04385010af61b64219c3e325b1030601580c107da298403e8047152a29c41bb85390b22164c09985ad0b5e10cc47b935309c235547768557010e14042bd84f9036e343c0358bf10ee20be42f144f9805601f40608a71152a0fb4530853906ee164c09985ad0b5e10cc02388f726a6155c2bd85910286059c8ad928b017621ac2f186eb1ac910ce5278aa3154e28244ea899f153a11d434091b309f20f0456f8ee10fbd0fb61b380c1005601f40238aa7154617d45388a0913aa0ddc29c85910b262bd425581450296198c47b8665153a11d452784330d022b148e784f912aa255c27684c3110e331c48f81bd18121b343898273208e3a9a090c2f9040609aa060c12100fa00ac02387430a720ddc2c9859107da4d4c7b18eed1aaa138404385010aae15ec06086c30db31e043c28e890c2601ac17d81430ee218f456840c1805604841f693530a720ddc2c88f630aae15ec0888d5509da01f402385930266150c06086c3a45e4b62060c7811a4a1e7449f8945127a2e5c4488b0315961b640608a41147e293434292f31a3e1b0c66f40c19a4a2f3c0608b9711f627a45298685112923ee68f8ced167122565298a5f208e116c2fa893321ee197236cc79d129220245508a911496297447d85e518b90fb601585390cca01f402381210fb640bc0638d250f3a24fc5cb8bcf112a1f041f6412180fa00ac023853906ee164c2c881450242198e29c8f63253e49345f8860703fe1902090c53906ee16443a1859302963b5c0a28af500fa00ac0238665024240bc78680c70c0e3102090c02b0a7219941bb85910e86164c0a58ed7028a2bd41b3807d008e12ac33186d9077a0e043d884b90a02130c03581bd052634ac17c81f70eea1f5409041db8cfe1a1453541218a7240bc2a9878d1e3e076c09082649a571e744a28b03187224fc48d8b971796478445b90bb04be106c7ac8be723fa23fe64986ed163a1b340b288fe8f63004c71146638e1a1cc433180130922242c3a7892a8db300ac29c83770b22164c0a58ed7028a2bd403e80470afa1fac3c087850f3a40bc2a9893f128a3c7c61c812302421ec425c8501098601ac13d8d3b070e1b648f147b1a3c2026c715801309221a1423e84f712551d0e03e802b008e14e41bb85910112355404285930cca0e94219c73301120f7c0a28f110fd61e141c3843b077637ac17a87b086ef0ddc2ec85d70b6e01f40158539008e10cc8e78a61072e1d0c47b91bf087a111409980f11a561bac4354743954629c454e87df0d02199421191de886701f4015804706ee14e43a187db26a646fc21e84450bb2175c2db8db5013600447158013220641f422d86851256007c01d87990bea24fc4a2893d160610cc7ba4db58bae03c469586eb17e218f40a180811aa205ac18983449aa334343ce4d2b8e661db43b887d305ea01ac0a190db1b6a020247dc99714022a445258a5d09ae0c043ce9019127e24f437a86f3179e2fec2d787fd064e20d478047db8a7219948178553260615ec07580e11e1a181430388dd182623ea3a1c377005616dc03e85390fb6108c8df81330e862a645358a9b14b6116c34283970f3224fc49e8b9711222fec7ba8d1f189e1b0c3be83708e871d0c550899b13a228145378a5f0fe219fc22d8945127a30e45658bfb1eea11dc7a984f102f91d0e3768743161b1fc44fdcb0d22c51d0e5368a5d072e1a2c3a147db8cca47842a18d250f3a24fc4a38d0d179e22a447a80c1264213743e083ed018e058c05385550af6044406b88350ffa1be437a8a9a87db48841938d9c86ef17642eb85b700fa00ac29c857d06ee473c1ef83ed0bb200ac2eb8377239e01f402385390fb6277c47b8e9d087a446404048f78a7240bc2a9857b01d603845f8915b0c7d0fb65538a71153a11d43ef8a7115461a0422d85f51412267c188866509ee108c469890b1a563d4c1f647df95462a74340847508b62a9c2fa8a09133e293c7b48ac523be25544a784251822331c7ba83ed93f615a21bbc07d0056011c1bb83ed0fb71f6c3e987850f02175c29c8e850eda1c1c5f8814509a2408a1f6c5d700fa00ac02383770fa61f6c29187df0f0a17642be83ed084641bc17b809b1c561a147b043778b6e01f429c8d511d3a46fc88c814506ee10f422289df007601ac49589371242))) (q (q (ReplayFast.packedGroup 6 0x13dc346867f01950a062ec85d700fa00ac18d842308860a046ad8b91092219f433f919901350a0618d91bf026601f421a80810e66110c211802b0bb20a041dd87670e1626ae4d58a6108ea21aa4d5cd250f3a24fc49e8bcb172e22445658f590c7619fc4d48be30f8238a21ddd1bf1e3e1ccc03e85d90bae14e4589814508760eec17a87df9c4a155a1e1cccf19250a0618d91bf00fa10d40408e9d0ade4cd403e856f0e6617642eb802b07be2c4c0a2828108760eec7f1910b014a0bd4113877106c2124c059431b8bb2175c03e802b0a720c6c6ad91f5002624ac0208f9f0fbe124435684a30a4213342cb83c302d240ba3efc13709a31bb487d431b8bae01f429c831b0d5a436c7738be50c863124279856f0dd62fc48178f1f2182165c266801b041640bc063802b09a234948f5879d1bbe251c1cb8bc50b11134617b8f1f018e00ac03e853907be13441c5836305fa0b743ef91ea825743c41b0812a893b1ccc17b82690e8612743ec8d5e8e87098c01682e88aab450c910441f93ca3df44f0431b8bae01f401585390aa60f0c2aa902f0ade031c86081690b2e133400d841f082e1d0c18d85e3149e298423a808a8bc7178c579867f197d1d0e29c8597095640bc063807d0aa615bc399802b07be3a6c3a182fd0f0a09b416e89ab188211d48f54c418f3a24fc4a38bcf12362f1491090df0dda1b32611c1f906c9307e15d82b919b52cbe1b1826693f7352c5c5463b8c7629224d4c9fb0f3112162ec85d70f26182439a9313165e26a4242870a97ff078c5c1429d853a32e40084a0186c6098a492c97900f9157e35a91848813349450089250b11069e29c8553205e15bc06390c31002388484985330812157c22f81a716012bce5798bfd952a29840e68a2495e71e644a38bc50b12304c500ca4716a6284a1f1c79325b224a41f149d58d36180427949cd80ce12f403f814e92f314e485083da9243080474a48fb9e22417247bc3e102963f32459c839172e246c364826d18f60e1a44ac60108251f7e3ce8947178a24fc5e786b504c609a40f1804306523284509474397e61d0a3edd0e916251d0e29c8553205e15bc78f91d28e171e4c2788c228d87105c702466788c61082331c5eb0826478231dc63b193115ae5cb906886371e4c18d455580ce10fc1e1451d882613c6305860d010111de070856f0aa90f0e29c8553216a40ba144c6a904c5068e11b8c4281972a445a980ca818319043b882d5085d02b63d5904880fb02b4060807d00561c9402383c309e211dc30186fd051202e46d486410dc634845c581a3085d13c629c849889b310bc75f449987a616442c984c1027e373424c4477878602b429c928907490f0e03e802b008e0304056872520920a7403487010f5603c43b887810f120acc15882f90fd6310c784429d8e76131c5928ff684bf34b4547424f995622a210bc5f7105106fe1368fa2815b00ac06085d70e4a01f402380ad1ab62a8c12f825714c217642db8539037e1994211824f04c2408449a82170c061c2c3e989ba842f3d8c22486e509ca1b0a0dfc0471546097c538845b14c22a542258a4f037e085a12fca710d121a0451d8a9d05ee180c37e8e850ee106fe2118a61149e0e5c5518a71008e093c130825f10fa227c4ab81bf08ee22cc5e5829d0c0623ea14ec4230892334c272919284bf2bcc61c84770a2e1dc48c982d519a6180c371424f8dd61bf493e8a9d15e617b43114217860229c422d8a0913aa267c12788f7153a17b43408d4f0cce1bac10b927d15e6329a10bc6eb1b9a49f40a98af30c4a07c47a741bf8a2e179c36c8770815b01f4060802b0bae011c2b58423037e17642db84d9042e0e643cc8945015a30e40088e2b0026097c14e439983b61a1434386030dfa3f1c51640ad842e0e6434280ac873324f4565893f172e14e406085d9005601f42b58423037e13641e18a531a3e1bac8108921062a039c2ab857b09e22ff2056c02b0b6e251c47a9321128a30e449f8b970a7203042ec807d0ad6108c0df821709b21c9402383c3015a1bac8108081062a039c2db845b1afa11dc07c8517018a1dc42c69286815b347c4bf80ac842f06fc060807d14da085c3cc86910d1628dc5ff8a98842f01f4060802b0bae15ac21183c314ba176404d8a9109b206fc36085390afa24fc49e8949172e224456588090b5e347c37590210102027c18a80e70aae15ec2788a3714ba0e5c1df83071c6e085c1cc8f1705820daa26cc07d0182175c2b584230786112c29c84c904c225e42cb86eb0266135c0ed8799127e2f2c8b1886b14b5135e4358a5c878717642eb85b717da309c28e91f51c56026c01d829d803e02b20dfc56b084603042eb807d0056011c2ec85b70a8606fc33184d7078641f488180111c56004c09b829d0076007c018868508b635f43ce83011bbe2c2c050893f128a24f44a48bcf18722fec40485af167211dc7a985ad054a179c7728c7e87871b042be82bf09b2260c4f68a691482294c3ce8393060224fc49e8d0d078616bc5e7889117f62ce419385ad054a3bf440d87fd10da211c14b813b19b11366392857d0d0a1e6468684d90dd61a143cc89491012251461c845b08ee145c3b887c10bce1b6617583fc89b31e644a28c3904be24fc5e7898f14b2291c9558b3909b20e6c15288e689af15f44cb89cd1402) (ReplayFast.packedGroup 6 0x37347128557018e073215ec5d900fa02ec0658435053a06e40a783b504ae1f64221802b08ee1c9415e8433090a02043088408857b01f405d85d9019610d414e814f076a110c21191210e4a14e46e6806b1c4a09e49758557057a17ac30480c703c632fc4e7867f16d10a76814923d2362020212bd1210ec20bd4810806b010248f40dc8432829f01f406584350886108c2ec85d70b6e00ac23b80bb0e4a1b0429c857d04ae2fb4613829d196a1d448b2907d0136007c018803b0fe242942f682ff074e24f44a389a9161642a45fd86f70df2058c77e81e918aa22ec56d8cab08ba209a065c0cb005617642eb85390972053c065802b00fa11dc05d87250a720ddc1f182e305b21dd43b786eb0dfa0d8c2ad8553018e127424489eb07750f8e5bf80b907c5053e065802b0bb2175c29c814f0973356c09b8c132205053e065807d01764484015853906ee053c6e6806b25d6182430183e38ab6031c2f18bfc829f176405d807d2242053c3ec83e288130d8c1da879d127e251c5cb8bcf178a102406381730b1a1ba498782dd0dd61d0c6f3443382863c3a1f1c0bb06ee032c2ec85d7005601f423b87250a7202e42ad80c7260603942648081204245ec385844d0dd60eee2f181b486ef01f429c90a0829f14e43b082f5204209840358081025f03942ad40cb8bb2175c2db802b00fa11dc05d825717da309c14e91f520fa3e7c020879d094612944a385170ade23d462d90c2818743943cd403d80fa00ac18890e91706484447b8341040607f40a681b706ca00a401e90b2817702ec061802b00fa11dc29c85910b2638540978d55010e022406593530aae125c1bb843326a63554043807d087e110c0158785029e0d9412e898d215d053e6aa8089010e053c0a1928b03f22b420a7c06b029e080c17c8017222d0dde29c85911aaa02241f140cb805614e405d807d1c2a030c2c8812f1aaa142428f84431dda10fc2c98d8d09560c7423b84710a860d9c188929f249a43a49188663037a07f413d8293068a0cfc6218387018e154411b82f9077a129c3b882550dd624740658aa7152a2a745128aa302062d4c41c88370e9e3e74565864d06a504be29c80bb00fa385406185930b2200ac23b918b243640bc063812f0e661cc419083bb1e1a181c30289cd0f8d0c86015814b2186473c83e8b53178e1e72097c0bb205e031c29c807d2436030c2c88e15005611dc190812f0fd61e0478683ba864302ec03e921b231614e406185930b2200ac23b831102960c847868c47112a181c30290db107e3e7c73d87c68643030c05d831106ce40bc063853900fa486c8c585931c2a36342c884ab063a00ac23b84710a86198c190851f229212e491885090106128c03590e9037a07f413d804f05260be415e82370dd6032c4cf8a09154e2a5454e8a2515462d4c41c8b97123616b447f40cb8f3a24fc4a38bcb12362f1486f910101961d3c366867f0e2609cc36a8c5f10d10c8629c8593029640bc063807d1c2a00ac19083df22ca0dda190c5390b26052c188902f018e01f48c58e150b2200ac3f5879306ee23ec19090e9009e148477d84a286ef430c24891cf20fa026c5c387f086430c4478888fb05ee11348ff90e881770c8405d41a786ee2a5205dc02b00fa030c29c81a70b2235542c981330176110c211922f25b21e4c4d5432180fa069c05d935320c502ee03e81a7086a110c061802b0a7202ec77687330e62166457a814b0f6102ee061807d034e110c211802b08ee14e42c8859315ea355428492270296051428f80bb0ad63c7c2c483bd06422a5452787e914490c868f0879d127e24f44a38bcb172e2b2c5e28d471eb219fc5f18b69149a437c19087d68b1314e4926929f04f60c5c03e838705760acc3ef456b8ade04ac25380c7009a15ac527847505fe47aa2b5d0e50f3624fc5e58bcf216215521bbcf6906ee2892095c1b70ade04aa140c56f1f51069e49280c380fa069c2eb85d900220a043998e9d018610fc8df9119266a050c03582f5183e389228ec22b092b013413244778d42011a0daca4f14c22a7455190891475030e2eb85d9034e004403e8281087e46fc0a1806b05ea04cc0da802b08863a743999335091e125471287750dd60abc3ec87d305d2030c11583ed149e29841df91b287db1e742b5893e8503069c8c581a70502175c2ec801100fa1ab43998019002e14e40da902f01ca4c0c5f884cd0c8e01a4290919104150a060d3918b0bae069c2ec8011036a00ac29c807d034e11dc81780c7077506d600c814d22320c641ef83891bd613320d3c5d90bae01f401581a70846110c21a81b51ab6018c0098b910922010433f831b013506d60d382810bae176403e843f086a02043ed9353062600ac29c91bf1c2a42bc5688c230681069e14085d90bae01f4015921b036a47d483e8063002601047cf801f00760c6c02384a30a4201ac1f685d70bb2026c03e802b1ab616dc24887f1127a251c5658bfb178a069a18dc72b0d4219d20dac281243601f40da90db17e234220dac281205e031c90d85d900fa3c640da802b0b6e11c429c85430afa0c6c1ddccbf17fa1e7449f8947172e2f1486f8df50b110c6e063831d07be0c44331851d063628245538a95153a11d45128aa316a620e441b88b309ee2fec3258e2086371e7449f8947178a23d488090df2642)) (q (ReplayFast.packedGroup 6 0x1f6c73c41b78cfe13da0a7c79d001616dc01780b30a4e24fc49e894716f22fec47a8ba71e7a3dec99085a9172e149c5488a93148e117456289330b661bd4379830506062b52059c98713e226f453b8a7d244a29ec52183a70f3a377c49f893d12921bd43798bcf17f620242d787fd1036315441a88750166202c2b183050606032e22e8ada81671df42998cab064a0c9c0f280d7035e334203dc0b326c202cc005802f0b6e1e7449e8bfb0b5201ea05ec68b153102ce005802f0b6e29fc4c389f114fa489453d8a650d0a116c3ce8945127a2c0c5658bfb1eea19746278f530e2204aa017c00b0e6617642eb85b70f2600bc34b86011852449c3398451042a02cc0659181036e089c0a78a7f14860efc3ce8acd18e102ce01786970f26180400585d70bb2449c2288c2924aa27fc2db927f017a1e345588311065e02cc725814f853a1e749b040bd8bae176401786970f261804893927f185227fc743402f8f26002c2db80bd005e11dc6149181034e053c54e8c4d1bad053e0a793610e6608b4144429d927a2fec79e42899bae25545dd87990d1a16a4519422d817611440dac8d11e79069e39983df029a2fcc5d882d521d214843b884e3223100be00585d7034e00bc0da8a9d146a29ac3488f76836b053c9b092191eed053e53f8a7d14aa29e41cb8ddc814b29fc53e8ddd14f100be1ef85d7034e02f400585b7029e475c00585b7017a175c0d383df0f26053c2ec89f30e6602940179361243206d2017d27f005e449a052c00b0b6e02f42eb81a707be1e4c0a78d630bb227cc399867d0eb202949b081b58a4e0c4492a85b70f3224fc49e8b9717f63ac479e80f908a206d40a680c51762031c1c88c2b085a466a0dad25509e2020433d842105ba16341c7414f94fe261c4f889bd14ee29f453c8a65145e1e742f792190dda24fc49e89471bbe32b45e58bfb0b5e0e4415181e7194e3d4c5d88f7103da04cc6558efd020a0c2c40e40bd8f26175c2db800b017a11dc6149181036e08b40da87331a4a0a248eb814f154e29347308a38829f17bc293814e851334940da8a6114be296c2f78e4c845b1e4c61482f7045608b428e8363051108b6399802d04220ba415c87d90edd089e530922311a2158a0dbc019029a0c646458e9a817b002c3c985d90bae27cc92a81a7017a002c0da82270b6e34941b080b30c5e06dc54e8a491bde287a0dbc5ef0a4e393463c8a248167014c00585750bb2175c05981b702ce05b4033900f0b2e12844eb422794c2297c52d8a531a4617bc5a241b594fe295453c8a431cc228ba05ec3df02ae0d8405e862f23ae17bc37685a9239502f60298575016606dc0b3816d02de403c05e8388834f1a8c82a415794fe29f453c84d11485053e1df8d4f0efe11444468c330ce904ae299877d09f2439a084cd6d14b102f605e89d681971804813869b045a449c92a8463236902ee3548fa4815b114433a407d884e07b2017c415005d01ee5488a77166e29a201ec10900f500ae3c98609012d002e29c80bb01961c9424c814f159201f40058e1521862d1c00983d30056473c020803b0062007c83e8477044e06bc3ce893f12922e5c404803d2206347c2d781570b5a44dc56f83c11dc100f629c807d0016385405d80cb029e2b241e98593224241240a28321018e00f2005c53901762b240a780cb0e4a126409b802b239e164c099879d127e224400591031b4648aa005c53901762b24015814f01961c9424c91cf026e0e9c5a383d300260bfc005879d127e2f3c19380c7064a078c014806300fa11dc8b28593015a05143c0812b0fd62cbc784414f819602ec3928bed010a01f4890802b0a720f4c2c9926b029e38541d28557036a050c0b580810bbe0c4c12e8c230689053e0a785390196164c09980bb07a62fb4042807d005629841df829d034d053e03e814f005614e4065859301760f4c392847704ae2fb42218423010a49ac09991210a720a742ab879d036a24fc49e814317962b2c040863b20421bac8b184d684af02140448793236e182458c414f81762fb40428539055a032e2ec85d70b6e00ac03e847701761c9429c80cb029e356c8fa9165001641f40098f9f1c0a089c86180ed0ade2e7c094422780263e7c8b2809b035e1e7449f894712922f2c47a88090bd2145c2518fdb0846110c24891630dd61f0436c8e24829f02ec5f680cb005601f423b91210e4a14e470a814f057a0194077921b0aae110c24784830eda1dd46af86eb05d60b5c1b289eb13960e446ef8a611546254c51d414f8a72032c03e8e15005602ec23b91210e4a1f4c2ef814f086a020418a80e70aae06d40a19104836b373403582f51c49053e29c85df17da01f42ad918b068e4c0c8c086c28197053c03e80cb086a110c211802b0bb2175c23b80bb0e4a356c09b9165002241f4009809b09220bfc852801f006200ec3ce85ed13522da449f86f70df207a491a88a8829f01f40158477017644843928257057a48f405d872500fa4484015847704ae0af40a783b5019610d422185d903720d8c21984850102408437581b51abe0bdc113849304d106d61f681b4857b373403582f50edd095e3ec814f076a01f40658435088617642eb80bb0e4a00ac12b829d03720af454a8a6106ee10cc49a8485204245ec22686eb03690dde03e8435053a00ac51287250a72) (ReplayFast.packedGroup 6 0x2c0ca86c10afa053c15e8d07055a095c2be8226855b1c9415642578b522962113c5270f3a24fc49e894916f222445658bfb10122e9c1bb834903ca0c1c1df8d6b257e40741a782231576211411385a6829f29dc0a7825714a90af6005819500fa032c0178793236e1cd430487e3077a0f4c1448673042a4c946e0879c8513182439a86a10d461d6423486e313d608760eb822e832b01f40ca873b098e2c9493a8ac8832b06541f0800b0196113a0cac195005e01f439287850f061e0466b827f1e150656017807d02af1c943f5412b839e08d2059c81718aa1fe41b481051f5d01f6005807d25fd0236306898880fb002c2be808d00fa4b5405985a9072902ce52a83bf057d01f60468047016601f42d4879d127e2de4293802f00162a4c1be812b15ea45242618c4704022ca43218c4908463e0c5c1412b819600bc83e91a30296181c2ca407d9a0a002c2be879d127a2fec1bb82890f3a24fc5bc8ba70b5201f454940b3808e002c0178a7714f61e744a38bc502ae04ac3438685145e299410e8195077a2bd42618e17062e07ec0598a430c26312450c8765170502ce53b831d074e434405941958e62002c57a87eb1c2e0af40ca421d819600bc0058c9b15ea052c70b85948257002c53d9225043a29f43ce894516063e0453b802f15ea04ac261421d801629f43ce894516063e0453b80cb005e326c57a91a30257385c18b812a82af002c3ce893d17f624fc48d8bcb14f615f453c8157014a19fc584816507c5023600580cb005e1e4c10e808d0e561fac7f2879d21ea1a5c3008594843b1e4c017872b0fd60f8406583ef043a19f48b2916d068e45dc0be83ed042a1e7449e8acb077a10221a3c72b01961e4c01787eb07c219f48b285a90cfa1e4c0178a8f0d1a28cc57a83210985087600583ef068e4b543cc893d15960fbc3c9802f0e561fac1f083bd0196087434b917702fa45948b6821507da10266388b1087db18043c9800b07d908763cc893f16f22e9c2be85a900fb2e5c5e589f9151e16cc3768c930daa17bc3778dd3158a0874296807c87df1e4c017872b0fd60f841de800b019629dc584879d1f6224fc49e8bcb12362b2c5fd83ef14f20f8c346868b145e299457a84c30452459a1f7c72b0f26002c34b860122ee05f48b6821518e2290c1f6cb7d165208047c243e389da002c53e89bd13e2261c2be8a79014a1bb42f78dd3075216b457a84c315be017462a81bd117e32ac7de81e5163a3e4436643bb85560a2a1caca9114b217d43e8434988be0d221beca9106fa291a1bbc039006a41da1b4c81f15b6041484b43498b7a3cf21a3c039006a40c2190c60d0452403217acb5314310b7e53b8ac3151d032e00580cb02261d040178b16845b08b452c42d991220b5e1cb8ec4857f261c4f88a5514fa0e5c3ce8307127e24f47d88ddf11222b2c37986f51dba0db2116ca93151e1bb4435417d8c02325a065c00b25fe05f4005857d045a032c3998d070b520ab62938a59060e1e741df893f1c9a24cc2f582e71525089e5c282268197261c4f889bd14ee29ec52a83bf0f3a0e5c868814f0bea032a12bc397077e4342116c17d005e2fb41ef822d0e66011c3f587810f060ab412b42bd97e2051446342ad81123d742c881451aaa3c3212bc00b04ae0a7668282898cfe480a12bcbed00164b543cc8bed23c224fc1ef802f0e661fac3c2857d0b5227e427b8a8e845b00bc1ef8af517da05f400582bf0afa29dc53d922502ae436c39980470fd61e1409586850d0e29945178c49118e05140dbcb2b040a01aa095c79d127a2fec5658945160624fc5cb89f1130e06dc521812b11520c2418581e5119e40cc1a4865c83cb1704812412b93e2261c29892e91bfe04ac309845f1ef228620dbc3a7158a33b4854415783ca0c440ab417d8016022401787931e4e45c43a082e3036e05f411690f50f3a4bfa116cf2705c60214044860904ae2eb41f74227872a0fd414a8368836f182c33d81b58a7e105c2c8417d8c0245e203dc6990c02449a017c5d90bae00bc00991f50022002c90e402f805e01ec3c7817d1cdd069e30486a70e7105f600581130c121e3c39e85d90bae0b8c16f8b1913d61ba43528dac80f7002c03d85b7005e2fb405b857d0d82053c9928d07036a00e422f845d0f3a24fc49e894716f22b2c47a8ba7264205f20a7ca55072e0efc3ce83071f6224fc49e8949172e22445658bfb10123c5c1b5836d1c6e071c77182c080f7002c97f802f029e11442db81b500f5053e30487930e7a17642eb8d3f1c160fba03dc6090e7a2fb42eb800b14aa0e5c3ce8ddf127a1bac56592eb0dc601ec86b82dd175a11a203dc9eb042a35b2017c5d700161ccc01781130f1e39bc3f6869f05c60b645e986750a4612245ca402f805e002c03d80b70b6e15f40a7879d127e24f44a3829d17f623d46838eb126424b4c22e8b79174e00e45cb85270bea22a405585a914b2347c18685b30b6210a20a7c98713e226f453b8a7d244a29ec52a879d01970e5c49f893d172e22445fd85af1a3e1bd43798c55029e22a42b1830f061a032a0a7c8430efa14cc65582711f4501ee00592ff001601ec01780470b6e15f40a781a70f3a0f7c18881e523c224fc4a388f51a0a4b5499081b7240507964f88a7d244a29ec53c87f1036e24fa0d3c1a70bb2175c86d8c491d12)))) (q (q (ReplayFast.packedGroup 6 0x14cc2df896112be259c7068b3d110e224440486ed0df216bc8ba82c106d904260da869f0f221b64088880d0bc21c2c4e289f9146629a453b8a8f05be29641cb83070212224c44e896106d60db41fb8e7717660b340aa410994b20c1c4fc89c5131e232c4438c111092152408491751ce2410c2f880a104361fe408388228e1717842df8bdd12c2257c6088b970ac6114469f8dd68db306d434f8577080608f2366d17d0016192a361c6eb0f851aa61de83870bc117a62349197011217a22ffca811b3e29d483f8b4b0f9517861e58fd6890b38dc9568352865f2a143768a8885eb367c1a941b58f220cbc0a7872b0d3e06d4750860104023a943a387b70e1a1c1c59586eb06b60c4c32185e1090a20342ff80c70b7e1f244b0883b0b520bd22ffcb83080512162a88485068a2fac1c888cc865f0cbc300869f036a08043218313199a1e44614801b0f6e120c8cb84690bd31cb415a432f836a080475286eb0d3e3a841ad860116560c4c3f687b30e8e0cbc07784850aae0d147a283910833233460d432f8c02333419781ab14650cbe20187fb19ed06d62f4832f081e06d2201c5a91c950cbe300869f0f22053c20185fe836b0cbc3c8869f0bd210643f6860116f618fc2ff874702fa08bc6ab81b519ed198e68f8a628c97149c6c44419865e1fb42f486010d3e3a24507843d0a7601ac31f8553243612143a385711c7239ac228864b18350cbe2f486010d3e1e4463a87b90bfe103c20c8ab1065e2c7a325c9611822158c2b4852f138518ee2d08a808c5f3a0471b45ff8c023fec0a745e98d3e18043c8803f13760c543c6854119ed178e04482fa80f71e440a7872d00f517863c8814f0e562a5c34f8601080619dc10a872f0e1a0f2c1178ea106b628740818baf0f95100e6b487471f8d08f611e87910f7a0d6c50e81031a8a2a5c1e58b771466100c30589d3035619cc228840f08c6106410a8a690ab201145b680c70efa40f211ec7910f7a0d6c50e81031a8a2a5c1e58b77146627e44e2898f0e1a1c8c3e58a9312c2257c4b3888718222e5c404917515e20d4c674877d061608542f08a8f080608f464983ff02ca17fa2f0c60118da19da201c7910f7a0d6c50e81031a8a2a5c1e58b77146627e44e2898f151e17843868723047a1f2c549896112be1bb42f78887172e3d7c8ba8af1228e324c0b284db08060c2c56a45e18f221ef45bb8a331a8a0d6c0d585e10f0e183449b80e70aad06ae50e8103152e0f2c4fc89c5131e1e4453b8df1113a25846748c1b176635ec71c83b914b20e5c2d881aa8bc328740818a9707961e44339821506a6221c4b08c1b1e8a434c58f8313126d08f638687230f962a4c4b086ed0bde24044438dd30c5208f41a945dd8d722dda1c9c2ff072517667e68ca30711175e7e98a5087270e4c75a8c5c8b2b291c1e5865a8b132a7c5dd858905fe2a7c43d8595074e0c9c19280c703de28f435c8b330f79169e2b8853d1a01165654f887b06ba25f451e4589955615ae345879a8a3b073c7364517888615b479d855d0f0e031c32181e3065511662b88fd888ab115422c8abc8a0f17f445444f7874e305a0d5c3f507ee0bb40d544f1833a128a276c93f12be1f3c26bc79d155510863c4878b084113462f68cac8947177400585e0866f0cdc3c6449d860a0324194448581de12142b6844310be154c10084938a7614f449744859c3e124c24e8a2702062a5c0d784d114e601940338539090a0d6451e8045023620dc5658c8114c6301c4ef8e78890b134490d8637152e124c24e8a2701de0d0c31e84a309091346077878b231e130e21e855a89271e043c28ccd092612e62b691508927124c23b448589862a9403284850f02127425c8a2689872f942b684430f0e154a25cc111154a29cc24280510bd633fc3da8a3c89471aac3c88601094618fc320843d040226ec49744a3894618f490d8e1c894703bc0338b830943269c531449d9be6124e0298130890b29cc22d863f1f8e19042118445087a28f4029820100d6463c497868901de14f40988a27035e011423d88b111722fec420908f02362a3407c8d26826303bc1ad857122be04c223bca73144e28f43c88aa5211a10ce3bc87b485b7113431f808905b610cc3b6444d8c7e141c3bb8433891e3a12214c429001a044a214c429083a3f5c1ac8a5115020d745138a6307262ba2214ca810b422a32213c77d06160c242b381e5119d1056188834121d603bc15c806a88132a042cd8a8c87df031c1f681171f1e41e21f6ca8d083a14e4073916b22aa182c49743e3982a289c443889d1bd90e560ee8789137e1b8c27186e886fb0f2c62c817b910e0a820bcc17b02f20d3a139c2730d990dde38089b30edd0da6104864086931e4c69e41778d3a3f1a0aac17702aa20621a3c6f30dea205a15fc0150022004c49542bd8f261d043f1407d8bde3fa2017c6ad01e1002e005807d022600bc8fd42ad9b362552144c6a718e9089e20b846883d7164c2c88011139a13320caca93143a2a3c1838c810bde21ca0a7c6010d2e19c2065c229205502de74f8a9080fb00bc005807d032a053c05b87930e6a1f8c0f5807d032a00bc005814f016e46dc1e983bd0e6a1e4c3f1860914c2032c18382e70512221461a41eb898e182459081eb164621e4339414f829e01f40ca922f20e61e0c564414f80fa) (q (ReplayFast.packedGroup 6 0x167c83e401d8026005400881871c5641f400e859b0ae6430c22791a5001612422cdc013002a004400e80410052061c715907d0d6e321c03d81130923166c4fb444f8206200c76942ef8d6e32c43c8812a830f005400980110052113c3b084910ece430c2b8818711c637cc1ae8764830f113c3b390c30ae20044009801500821d84248807b0136116c3558751234a0f2c10f82ef030e43b446e89111226229c446912318e2236409b8aad088a2452177c21f0d12116c00a8013002200ec00f80310bd61de43bd85f90bea17dc80a82bf1112222c37e8ba11606229c320865f0ace410c0f18ec105dd0fc63da877907e11d863b090c30ecf1d448d2810920f90df617f837c8ec318543a891a5089e00540098011005215c483e8c1d0ec21ae41ae87bd0ecb1e0c8fc47618022004c00a844f0ea2469401492bd17d2412c09b4751801600440098015135d1d0e3c8869f1a7d1d0610f82ff0206471c6608df88e7304dc385c3cb05fe13da36cc4b912e118c634d86748bd31e04382901a89871ae43de412b8ae201346188da106ba1e0c8fc8087010a3f6c3b58c83025609aa198c52306620ad2257c7910c023fec73544a1809e12a2201c485110e378a1f7c78523ed0fb625787110d8d0f0e29d84c2866f1a34899433593ea002c506433398ca3022046ca63060e0232198c0f100d20bea137c887016108f6137836a835734fc39190d50dc102c650e8c8114b102362f08a97144e34a4531407d8f22023434f8b77016246542b88cf700fa036e3c3853f0a8200fc1148e6c80fb1e4434f808d16ee02c42b881b5240633dc1dc9325060e21bc06d8a97058208f40d592d500fa375a11ed325072e33dc11e8e0d0f8616dc4aa83d3109217bc96a423d8dd61bb41308a9281b7023443787910d3e2ddc058857119ee0ee499285e1036a16a45409183072e16fc4af904d172e1bac1988dd681631a7c0da808d10de02c406d823d032a1e441ac8b3106aa014474583330b3e286c5608af511f10cce2cf810909260fb4546924d205d08f606d869f0f2206d4046886f06b202c42f08403166208f40288e8a847b21bc11e84a1144d08f60848a15218a30742cf830712be0b6450d41098b7e08f460e40db9c0e1a7c3c881b5011a21bc1ac80b101b6289c2d48a811662014474581090941036e2db8c1b10de176c2db87910d3e0d640da895f172e036c50f85a914322cc429c80511d16042450a83971c1a324c3758a23066309840d541098bb614e41888b1f0c1630145f740db92c2304444385b705bd02c63c88a97143a02c406d85b71836332c16f40db943a040c54b907f15060f2c5478109110a221c44889610f96306c38680db18fa296437587c10dda0c1c1b58a9304da3af206dc31101b504260818a9720fe2a0c6408c5905be296417e80db95ea0ee41aa8f451582479449b40b182060f2c46d8c11111a2584640835320f61f2c60d8a59042a2a0c38685b715ea19cc33a860b0c1a0102046c1b50d3e0424046800b24161fb46a2872b06b602c450e8a830a5e036c46d888d190229641db8b9b162e0ad41f085050945036e40085b723f502c600587970b5e16b42cf8d531382262c54289f5143628c43478045035e040c08d8839107a20dc5cb8c3915962fec78a914718aa2c5c7e285b71b5d023604680db1ee60d6c2cf80b11c722a3450d83cb0f9a08f64b0888718220b7a058c109011a036c2d785ad0b3e02c47b985390aae154c0738331086a06ac8f2853925162fbc03f929f250902c606d8f7306b61a7c3c88543063a02c429c85570aa608f407382cd03562fbc94f9352859b182c1e1423d8a720c4c8f240b181622a3206dc69f036a08f2046c69f0f2204240da8571011a0b3466d80db151e2a5c50e83cb06661e2417e83110626316463e8a591ffa00fc44287c10dda105c448836b152609b4590433399b60d142a68b1f23ca182c49b40db8ada15c406d8a3d144e29cc22c81af008a046c41b8acb1902298c1f78cba81b716b42d7856d0ae2150c18e80b1879630742df896112ca259c41d8887182223d44048ef31ca60b7c50889ad142e45d46748f53102e315441987f91956036c18581051dc602c216fcdaf18b10b36084856d0d3e1e440da82cd0036182c29d8ffd081e0cdc2ad42cd859a1e1c304860d041a01a4224855b01ce2fbc3e3901e859b39b448681cf05620ae46bb8ffc811b04242b681b50d3e1e4416687b305be0cf419982b713120234486801b1cd90b7e08481b5059a1ecc4c6839105be182c306809d126e24bc47686ed1a810b7e34f879102120b343d981b5131a0b7c19a854d0f1915262cf841915190cb620c8a9685bf0d0c829878b0626156c7fe840f007d0b361c881090ada06d434f87910f720cec19682cd05be42e4318801b0787103c7fe42df85be01a44168f32859b1a7c3c881090ada15c40da855b205e1e1c29d8f450bd234fc33b8215059a2a3c54983c314390b362b887970b3e2a341e582cc85bf3a5c2728f33221e35bc17d42cd9aa62a3450d8a31138601145d481af1b1d0426084821b801633da0d5c69f0f2234fc30485df21a60102084c109032b0ee467b4109836a086c08491951c9616a434f81b5043604248ca8a3314b2065439181aa843717847c4821b0583149c53b421b8c9615f491186cd0efa149c8c18a79072e) (ReplayFast.packedGroup 6 0x1d214cc2990c061bf431f8641088a10f410281fb00d6204403f429994c6180c3c18493053237cc0fd8a270c821bac1ce8bb70f850a6629c831d0dfa180c31f86411b0225747c6850d0dc5045654f8299063a04543b5853909261bf414386030c7e1d947c689ee85330c7408a8a9f0c0637cc513877f1a92301c18c807f087a18fc3818a97053238723bfc6030f16124c14381fb020619040f086eb042a0e9c5de8df88ed7180c6a48c071d0e0c6421e807e86c748b474343618d6e1ef2031c56d16621e0c61b8a6306aa018a06cc11b023a028406c432da01a19dc736927f1e5105fe3938729002104963c88e5e82470c441c6409b8e4a048c1f286fd0e521b4c39187450e8e1d2c39287270022065c368832d06c22a9454f86eb09d20e3411a82fd06220c647b68a5100fe0e9c49c8a3d013612340bf409b84ca29441b1809b158a0494539858992aa125e2c4880c86c32a9454f85ed0dd60f94274838d046a1e1418887b91eda29445558263201628f2091c7250e46373437e86d10e521c9c008832d0322067c0cb874b0e8e1d14369870d0dd60ef43b583e509d20e3411a878b0f0a0c4418c85991eda01fc09187b90f9625844af8bbb172e1f0c71987f124cd048e3c283610f6e12341af812302e512361ae826500a2123424b842086c30d841b18265023e05ca3b5c1970e1a1bac1de83e5071a0c443e58a4b0ecf44544af45499d221f2a196c6eb246e0e4471c854906591d963c386e30a1a1b9a3b1c6e30dd2138c26547618a121ba23a8c7e30fca358c0cf80108e73158c2b385b913851ad62b8835b01da04b232fc38d070e065c1f4465987c20f7c008461384ca1d2c33940e581ca01fa2afc3d315ea01fa274c287234d0f5e38d83d70f95135e29e853b00fe1e1c25ac4430abd12562318435093d113e320863f04121114035440592c60042173d04d144d06ae30484e321aa06aa041d0cb132502062a0853f00ff01fc0418081002106ae3688670807b00f437581ab14c646b426b41ab807a373437f86eb152e1a8c3918609046e135c49f8b970b3e2a340a281ab080a1ba459282850f860e9c528926305ce0fa2202ca970dfa18243918a9f09ae24fc5cb859f151a24f45658dcd02a628344d186d72386294417f8fb91b6616b456e41ab807a373437586090e46135c49f8b971292202437f87ef0d4610140d58a970b3e2a3437482850f860e9c528926307d2113c0438522880b00f46e686eb152e182439184d7127e2e5c2cf8a8d028a1bfc3f786a30ec606ac59287c3074e29449318f3705cf067c2cc87831f0906ae304872309ae25244048dcd152e1b5c70f84c9028a470c52883a707ea3d6c1de8b8b06de2fcc5f7403d8fde1a8c39186090eda1dbc17581ab057e00f20d5ca630bc20c1c71782e7113500f639186a30fde1dbc17c806b15560bdc175876d152e182437186e10a023c4c008813d0f3a2524404844f03560e241c8817107fa06bc2d48a27150215bc01e855d080a3e320d5c6090e461b843718785063210140d5444f877a066c0c883f507f60e9c0d78a51144e0d5c0748da6886f1c8c30486ff0ee20afe26f86e0827f04fc2cb41ab8c1206aa12cc2ff074e364a016c02d04c907ae397872d002105862328e0a82ab296c0ad8a2a826f18247d0409d94ba3204510409b892a2802031c5530aae10fc077806a808341ec5a5907e807f07a40019095064a058472b403b86ae013435a82070c263a8412c8ab10f0a0c5421b803e806f00d401b8df880631f2416987cc803f1ad45f24015a45e1f9428987e68027154c2ab84e90cf1004625a87c509de026c00e91cf0026005400880410076007c018879d127a2eec5b783cb17d60a843e681eb0e1a04dc2db85c911b2018c15f809d26260fa43c1844e80c700748e7879d127a2dbc008806300260054277809b07961f345f5870d0ba6010433a867d02aa4af47d88949101233a449f8bcb0076007c018903918aa1a5c35088ed1c5617bc65345f78d1a48520f5c0150022004c46e801d239e1e7449e8acb16de13bc04d8041007600c43e587cd0e1a16dc2e485d311b217dc989878303d61b041838dc70cd117de277809b002a004c3c3860903d513be00e91cf02aa4af43438751234a1e8449e8acb16de2514581821f07960d4c80a877b09de306a0c2c21f1cfd012649e8acb043e251458186870cb21dec1a8834d030a17dc32f8f6717f62e8459d8103020a233c56d80491de917e634e86010ced166e0f48535115105560aa84b58ea246920aac3cb02a9124629785c90272158c20384b4889f449493141558f8a0fa422785f901361c6c2cd893d16de2ecc4a48809159624fc4488491002a004c008803b003e00c439c88dd060e0e5c81b83f706da1d840aa47398b362eec00a8013002200ec00f8031054204dc227893d16de1f342db870d0e720afc0c1907b11b23c2c931878700ce47123b0cbfb15962bc4081877d06160c2446785668e73166c49e8b6f0796420c04d85f98b3624f45b78013002a004402080630d46345433a459b803a1e748e74491803a417c8e7444f803a2d7c8e7418799fa32cc5e640298d46428a00ec013002a00440208029030e38ac35b84a3003a15b48c384a5234a0fa421f844f11b214e494c8539002a004c008803b003e00c45c58557018e49ac9318738889f))) (q (q (ReplayFast.packedGroup 6 0x3752213c19f1631095629c85530aae46fc21f86788317002c552811314e6062c3c0878504aa014c23b8269826215c40768ff284ab002c5548ccd153e2a5c01686811e9634b20c5c00b14e62aa455285f5022633940288269153e1a040c585dd08b209546048c89121616dc92e418b801629cc552811319ca062c51342698016044c6728a2704d22a9212ac11319ca01440058a2714e62a9412a826999fe062a12ac00b152e29cc0898ce5144e2a94016818b87e228f2031c56d06c100b6324800b1342044c35c82550ae215b44da80510d0209a4513802d06b204841ac81af00162aa438887131c0227644d1857d066a19244d091e10226040c0318c931a3e16b42d783910752298c56f903b11920c4455d8133247e17041e4818a805b1924089800b04aa15b44d089b50d0209a42b88a27134615f419a845b15ae07641d38955005a21ec4438c1107923eac8f642558016192411b89a10afa09541ae835915ae109c19a8aa913b238040ec8a270e261c444ac81af05fe0e9c4048cb71bda0ff40f884678792264212ac6490226119c6728255084f1c3c13342558c92044c672800b13421ae43de878523c214e42be83351552289c0318c930722154c2ab91bf20764adc07382550cf1018e0818aa90e221c4c4d1864912aa25644438c111012018c21389b510922bc41a88fad0a6613e2233c00b0c92044c4d08ad708ce0bbc4da868104d216240ec44678016119c1338aa888cf19240058ad7134208dc2be82e90e261c44376833513b200b40ec8a27079225640d782ff074e01dc4048cb710ea0ff40f882f088332a44190cecf152d0ba6006870f15220034387800b134208b42df86ed05d2292c672810914410ba61d3841884d3002c00689b50b7e26848f0870f0e32116c502899b04d23efc1e582ff105232a487342698e1e08b467282678212288a12ac43900fd04be7b18d550a02013479f400d80fa08b43d8800d0ada014435387910016099c3b582550f6609a413282eb025e289c5288a9703b20e9c0d78492825f014413282f70ed60be4145800b0a720c84375812f1bd60ba43c4865f1a4a119c7b183db0ab616dc0638c1b12c2259c3e0887b10120c9c41f44678c1616444268fed083b07ac33a412f8a7204ba190c05104ca0be429c8321025f01ac09786731cda19dc58d81ea825f232c887812e8643014413282f70642184c27191591e3e401a190cdeb00160ba43c4860b0cbe1aa4190870d0cea465c3b643218a924ab46998a3e85d319cc7368757087213aa134c25b1eda08440348f3284ab1a9c3c8825484cf003411687b1042a002c13380db14a1099e0058267110a221c5cb8961074e07643e18c1b079645bc37691da84cf0bfc6fc901508b1095613482670ed60be410841498796294206dca130212291a016ca51152e0e9c1f1400d845a00b4006872f0e5a0522006c02d045a1a9c3c888cd0a721cb40f5800d01b6119c33b40db8a72036c0cc8d6083b32944093ce011589036e11480db0a72049c2cc928b0aa5036e0a580da801b00b435387910f6e00343a981d904aa19b425341d98d4e08b401687910f6e1d4c24a875503d619dc17485390f1a049c03f8553090e0762174c22d005a07ac0cc85391ac100b6116800d119a1a9c3c887b1064200b417481490ce619c410a822904a2118c03f800b083a12043b886eb1f9e10ec6e5862d0bc212143788d1f0806298a242c5e1090a255220ec07f0a7244f42ac42e988ca19d412a851f094d05260a48010805b0c8411686a7119a14e4005822b017642ac4658d5705ee2bd41f2855305d2121c01643218d4e0c8411686a70f2214e420e88cb0aa63d8c88c93348293232c30687890a720524093819f107a36949a98552883b14e43398671045210740438467a4fe154a20ec0111c623abc233807f15ea4a12116c1130a820d744c0811311c608b43538321811208ac59390aa845b002c20e822d0b6e2364406422d8016107408986a711ee00443c8832124ea3b0c11648f78016044c3c886a7083a01f440680db0b6e236646c8c1a845b20342f0822d200a257c5ee40db81b6021c09388cb1ab22aca471c00b083a1c344068beb11b340144af454191b21504005841d11c523b633982510ee9238e5c98dd712aa253c5b792ef0bde238c6f08a5491c7149c42485a91cc523766fb8a188a83002c40641278a82049a46cc07d022523363c890dc9197182c306807e91670d6455748b18a7231ca15ece3d17b20af4449c3e1002122261c68e9b05150b8e171823290e71aac6a2486b8f6e40fc3dd473d8e761cf4008486988b63ba46274529950a14a453c48458a5e2a32416c52f105921065ee8a32907f291c69b8a3e818b031403f483d9e4a25d2416ca3f14b6297452c8a5714a616e481647338022128c3998b16904f067c3f24485910e121240eca55244a31e216dc44d05b6190240cc6ad1891204651c86ed14691fee2e48d668fd335fc2df800b14a11f7e00d86071b551f6e0cf84a285b70b6c15882fa8fb3180467c47d785f61dc23e8c313062a01fa071c0e300fd12be61f8e96888f180474387910f720d7c75c84af088e119c93f47cf842a0cb2289c51309451f1e1de88208f6b180c37e8e7286330c6403f47b186ba44e23bfc50f033a00423b5c01b0c1a39b2249d06b07f90a665318299063a) (ReplayFast.packedGroup 6 0x57c46c80bd11ee117e2b986b706b61ef43c18e1482bf057c47c847708ea02f447b91871c02042447f415f88ee11d449a845e820314bc2e581010ac902f60af8471126a244c23a80bd0a5247843cc845b128a24f45818bfb237233f232bc65d05a2195a23ec3cf1de1057e2388935122611d405e852923c230b43cc845b0a5e14c4299893f128a24f41978c3916062dbc005847d2522302432e8e011342220c6bd86f917461d5c1d5815e922714a449a91e108b6244c197800b1c02258c4b08cc721da204447f8109005a2364696815c92c7002c7008c1d11fd252e1e5907a92731bd46cc90831f6a281a294c529126b23fc4928e01126a042446c4937829a031249ac47708ea35e447f89251c021a7c3c887b1100e20441ad901311c524be0a68592925715c45e9412586be0492492c00b065e244e2cf88fe857b1fb43c882bd0a0a1d4223bc8ff0f3a24f45b78477183a3802409c51f00211fd628785090b211fce3ce8b71216d01e60f580790ce91f1e5c583b8817b076c05e452995321bb455044778016167c197429b9a8a01d20aec79705360d740ae92028537204423a8a9908ee087c1ad852911c61f1c14d8e008f8f27f44c989c9079605ea294c47515322a6c3e3852906ba0d6c45b9143174a24cc700800b0a5e0cba294c47502ba044c29487f28f8f11d423b890b110a2a648f0835d06b622dc40988e30e1a268463887ed0f8d1fce47b87f51532478454d845b0fe6242c5e0865d1c0219f445b87ed18191fce8f0845f11f205741ad87f288bf150c22f47f58ae2480a3f9d143115111de23a815d11f2117e08985a1065d057623b91390f1e26847008a99022223fc3f9896112ce221c6088cc71012057417788f72246244c197415d953227f44c989c91536204410f8bc10796117c22e901522ea0d4c18587f5020e1fe455d834705da057223bd13908ee201c3f6867d0d722e94700422d8016044c03e83b9045a245603a81049227002c70089fd1326272446c92030a7215c42ab90f3018e1c2c47145078612141a47fc8ff151d244637a86ed1da123fe3768a9291f7174c88948f994fa1bb453c48f794de1bb453548e39b3a292246cca230dda287a465c6a10a3e1db20aaca2b14b60414530815521c224fc51f8b9701da1f0c1c885570f16039c0fe83448d3b2fdc38c905082bf24f45b78945160642644a4880902be24fa023c69d008d22ce17f903691071c645b2485f87960a822e7c5cf079e1f3242bc50b0fb520f6211847e905b078c42f476ba32a04c212bc5df00fd041612b8a55020a296403e859f14ae002c4168a590b3e295c0058a6304ae295429c810500fa1dac51f482d94c628fc4bf89e9136e15c41be8a14904715c489d47bf8ada39523d3c1cf0415100e577877b1105041641187a71456041452e86ab08061fb48c38d45105a294c2b88a3f0e822852201c7a714561efc51f8a590bc2298c0828a5d043e20f436c835b080520f63d38a2b0f7e28fc52c85e114c6297410f8131080520b60828a5d0f4e28ac4148a5302620fc450a47bf94ba1e9c515821f0f7d20a625c8b4e8f7f298c4bf89e9136e17840bd47a78f4e0d6451f835d142a25fc4f489b706fa298c005894a8f4f041452e86d914a61efc3f68a630bc2296408488d5142a14bc3d38a568f7f04143598d8b0f7e1e3c2b88a63116629623a9c60500fd04163a981050016295c411886f230e20b23a9ca5914ba04144118a5b1456461c529800b14ae1a0c29785b9043e1d4a082ca5914b6298c411885714a6232c515883d14ba087c3418a630b7e25fc4f48887198e422c4149175020e04144678be091971adc09588b38212285242bca630b7e297452d85ed12fe27a4340845b1e86342c41ecc8514c520a652e821f14c617845d78c1a9047044c1e88a56900f15c43de47bb8d6619023d3c00b0226194c2b88539147e298c3b5c97f13d226dc877870a8ca7339408944fd8ef6194c1a842c789fa0b1c40f47658b6616c462a88c520721f2a0afc15f0eaf4a4c84c8ae087a3168452a422590ae089211ec3070ff21fd441183d104791d56073878c8ea717b443447378f8a1e9a04cc5bf01311c4e324899c8d6b14e491d466d82123872166c01b05990fb62fa83ec8853002c214402b8e6a00aa316c1472109184e040929e8b4f0c4c45945898a72385229fc53f157d14f6679831882a31cd466140e78a76054203fc0e700fd05060a0807e828f051c03f40dd81ba01fa070c0e100fd037e06f807e829b053403f41518a7a01fa05ac0b500fd027e04f807e803300640a84017802e0542087c017021d158637e8764853303ac61241158632301a085c115053102fe05f810a825303ac2b881288a93389c2b28c4f0ac1151652c88071439150653a859f14ed13e64dd89db00fd050e0a1807e89d73a84071834085330a6452844958a4e2eaa18cc3170631025e0088737012d0c563bc85450c45063e3cf8049928a24f40248b0315962fec85390ed020e1de43bd92011db2371c411413181da0d6c2b880530262338435a818f092a043c5f48315088a3f746758342892b1ad41ad857119c2063c2d3810e8927087c3418f7e82f705ec638448585fe1212243c03f195512160f7843e888f1e445a88e0f0d32180475d85711206111c73e832c88ef15c43dd44598f2242f221fc2a1074e)) (q (ReplayFast.packedGroup 6 0x343c881a70d4e1c8c69f87f505e64694513884d093215cc2648fec894b002c5e7839d060212922fec00b179e0e741808113094b14e46d880370bf90026004800b006e129440685fd8ae22a5c4d38a26801300242528a8319ee15c4213c9a7143508f67188426801300dc2528e1f0f1e2f3c1808cf70b3e15b42b889c5131e2874534852f11522ce42f581e300122a442fa87411c0628cc37e87ba801314bc18088a9179e2ce40e281e30bd60e747d58103094a15b430a83f91122192434c8ab1087a39b410a8df91116229c84b81011f5a08f400444a5979e2e5c1ce83010d56220459c83270dd6078c06386410f0e18042ab8259822633da127c2590c8100de4488b9706022b141e286eb242648ac13685fd0c2a05743528613006e29ec08985ed094a29d201bc3c511222e5c56285fd0c2a057401b83010a720b5c2db922b02663f9c2be86eb242609b4309815909ba3c5c1fc8bcf17960e7418e83671ace259c4048db10ada15c42518f2d1e5605d434085ed17ce22a462a80af1e5d00de3e28e391ace258444385fd172e22441e2922b02b22b1426e921306023c5c1fc8bcf073a2d5459c90c7006e31540e0824e8d4b150c2d485a11506044c309c609122517f65cb8ac5060222441e28f1709ba0fe49158159179e2d5440d8b392426214c0e081f50b3b08dc5eb43f987f2162619a84a78b3e27e21fcc09301220e741e283f911322dbc5ee89f8894b160c454449793f21e744a388f508f716fc729426b8c323e4a0fbc69108f5010e005808d0ada2a5c17c85390d721ef43c0812b144e040c4d381af14c60d545288581077a3f5478f8559086a05340fb891d04d608540218c911bf1124e35c8ce500a2048223cc14d071910ce04086131d3a165a13bc60304ee0b22204c84d09461642186c5f3061a202a1d1c78905fa2bfa09fc08102e204fc26480c486c303842ac42ad8036184428642938de624e213cc2b702e201aa13bc1fb040a01ac0a18b8a848b1ca4371827923890766845871b079a2d22067c42f01123e32046c08d019e2624406408d819e023452881d9048a15b435b83a7153e2a942f68a3d0d0607bc14f8b7510fa108c5d08b03092632340218451094909160ec8a97022610220ecc80d011a294451e8a9f03de091415681d8848b091429c8e1e848b033c35287911a7e118c304808d1daa072618c878c811b01f4046410ba0ae1f42046c0cf02161e14188808d0ae60d6c1b0410b819e042c70f85890225042e51e8aa5043e033c54b804f144e040c70f81130ada14e4046810b0a42147c87481c9077a0d4c4458bc521de2d4a0e4c9b1070e0e2412a827702960042085c6b7022614e42b68fdb0fea129a067c0cf14a2042c5138a73147a07240da88da8393033c528807d147a2d040858a27086629ca067c80d0216289c53980cf0392057414941c98216289c53981c9048a1bac149ca3d008a2a5c562895510760e8a0e4c6ab10b22b2c0e44245819e1aac5548a3d0216289c18e8a73008a2a5c50689a313b209144ac88b907e22a943c88601124a0cb47528423087a08540e781e308f2082c1208293056235dc03d85af02ea2b141768896848b1aac44681c9947a042c513831d14e61d0408182ff154a0d443c886010f9d033e0678603147a042c513831d14e61bf43da895d0dc61c8c46d40cf947a042c5138a73008a28344d189d9153e2d040f78497120a218443f9081048a033c10a81c919aa2a943c8869f026d072637b86f9102e0e9c7d581c90ff1125e4538a730892125c71c88450ac5125e5398a3d1682042c5138a9f0a7210cc51e81ef0216289c53980450f22182434f878d026e0bf410a8bc88893114422d8743154910ce2198aa48747040c4c8410b94e620342b8813114a23b540858615092e25541d38c9315521f0c3758e1f0a7209842ab855301c2256c224410b901a04c45288a3d1daa15c45398a9f0d56042c55483a3121e1e1c302860710cd0e8e17f8a97141a268c4ec86eb17e22b140a98eeb12aa2a3471c884510f6221c6088b671ea60e8c82385fd0b3a02ca487c6410c7e10f42228e1f237e3bac0a681ff00d5042e4068a9f0262294451e857114e6042c30186fd0f6a2a940f1895d0d12087c22d890f053d267621e8114921f1b8c487887c932306bc08d48db87e22a92085ca51153e1a640858bf490cf03842ab44338866040c22d821f18d63cc446d877b10cd263618884f9050e2b8c274450d8dc61b9c28684ca9313387c29c8f3a9303022493f49758f2225d481340ad815a159a4bec089010a128c8b849758ada3b9c22180e7039e2ac24b1ca83148e258c50e49718c16183403f4965879e06946a649638a5e0bfc883426986b609a2492c6991ccd244e39186e291ff038c06248f991f23a6c2c985970a16004247cc14b15f123de1d68f6f1f81238e3c5855291b3173c40f90391f2d224e78f85d887870f0c1a140a381ae000c05148838a72498c24d84c10dfe165c130814c90233a1c321863f039e1d1c68843c387861f423a9c6070ea5197603a83b9020914a60b8838a855f0abc1c543338a5e441a069ca1b01a629d2177d1e1153226845358a9f06662a3a0afc731112638f20aec477017b11d46bc89251c0224d40af88d902ba1bb450289d1017a23dc61683cb0a52238c24282ef102114a623b84751af2) (ReplayFast.packedGroup 6 0x56c4a38949178a2024063808f012204744ee92bf01da27c42d0826a85c30a5c063808f0122180434b879d128e2f14595811d01d2277214bc79d129220247e58f8a84d70f2c19a421388463e620c0c9f908f6283204ac6090302282404a89fd0dfa3a940f181c50d2227b468489f10f3a16844a4833510120f2c95f41c584d61e6a04ac09303022824047868d012a056c4a28ba1048e085409b81c50f2628320c0c07d0426060475189fc8303060411b8615052e1e44504868d02b62d8420f4297812a182411b813705c208720c0c72313ca0254304807100de01b402c805500ae0b5476881ef05f606041c88301052e085409b879114121a3485443018722024c0488ba107f2227c4f48cd7077a0fca17dc05700b201b4037807100aa025416a8ed10f0a34fc09b8b21082e085418c829713d2000c42d418180ae0164036806f00e2015404a82d51da21c8c4f286090302085414b885b114a0fe44f4838d164204cc25586e31b9a0bec0a2879313ea283429785c90b0d0bee6e6814503550a5e0f78093011e09020c0c05700b201b4037807100aa025416a8ed10e46084c4f28609026e19d40f087830f221b8c5908a090dfe373486a84170d1a050c0c088f913d1084e304823712ba0a5c10982b912250b5637e8612852f08dc4ae8095017218f4309426b96c209220e2c09301221e6c4a4880907960fea0e0c6e30ede0ddc16a82fa812b025434f8a08812b070433e8093011e187c4a28ba11872091c10a867d0c12023c04a87230d4219ec75b89ec83831a5c33e87830f2228240e086a113d9070602b805900da01bc03880551da208dc04780950f3e25144a38ba118722f1420f847f084610b44f8855b0122031c076909313b9062e30183688303000c61e40e18b4a168c40d40af8f062efa046c8fd129e18943e181e3072247a2021c80d011a02bc35c8043155203843d8835d154a130c3c08783025629cc8798a51074e0bfc70f85530aae108c9a980c70e263d1c54f86eb121d0386021808d015e2a5c51380e1119a0d6470f818b134e09546308a6281c302bc02188b11c3d010e70f808d015e2a5c29c8557018e06045319335098213240708a27035e0e4c52880ef00d623341ac8043092503866728eeb01c20ed46e6806b05f23e6a0c0c0af0a72155c0468181144e0d7477584c31b9a1e043c2826120ea405c070801d050e052c92c838e830302bc29c8557018e023454b81810f022d4c41c8bcf1fa629440778355110641247d391c4830302340578111018e2a5c2ee8d4914a23c7c2af83a70b2e175c2648bcf0392226c33084fa815f2a5c046880d0ae215b45138a7303021e4435381c114a202bc4d3866d14c614e400691550abe04dc22485b71fe1070603e8181901a15c40e0818114a1070604686b9101a15b42b8805106b2048454b8a270b3e2a3429c818b134e298c78588831aae2ed20c0caa5144e2a5c4d18a0d0ada29cc06488f1113221dc41b829f144e2a5c18e808d046e276450681af16a620bc820832307c60ff41e384668193116c0818acb17f637e46358fad100a312c35f40af901a15c40578a73152e0c7435983a707c60f24513866d0a72269c53183a705fe0c744d18a0d02762a9406485d719ba031c0f1855b06e210f48df8145029a181c59540c988b621dc43f8acb17f62f148f680c916a504ee3c88601245a249432186eb03c632da057c56d1019000e18e804500ea071411b804502760a5c01283f911222e5c1ce8301152e167c44082a509ba1ff41358847115206040578003038247ca0e2cbcf0735060614b8891242648ac0e08583015d04ee5cb888109ba0a5c152802507f2224418083c5242648ac0e081591036248c09d88a90b061674057413b854a186436286fa815f0a5c5cb8881054a0e7426e83f9004a206c436881710a21ff44238891060207d46498275015e04ec039818103890dc637e81f6852f2f3c59c41f78c060b220e2c297242506fe2d08a78834f180c95440a38886135c2ad4045834e002c00483f9179e2e5c1ce830111021bac67b89c71c6601144c58a830b5e028c1a3883316720c9c0f18ea5150e24cc053c0c70a86149447080a70886155c06b81110af5028e0058045150616bc0d389c719ee2a24051860313162e5c1ce888109ba1bac1fc8891179e0c0459c832715fa0a940538445087a31542868843037d028e0d3800b172e011454185af1316220426e83f9179e0c0445488f72191011600580091c66069c4e38cf7073a2e5c2cf898f138a16942a1888109ba1bac1fc8891179e0c0459c832703c60a9440d881710da20cc20588a90bd609ac0e28afd0c82108c221867d14d21e6c4a28c3906e2028c13a804503ee04d21b8c8911d1a1b141b8440b8b0614d40e08cd883ef102c0fb41a7801600241fc8891179e2e5c1ce8301034e2a2c4c58a83132a16bc4408fb9192613742d48adf1036205c438886d10662ce4193861d01461e6c5dc8d1686e304d41b841a787f22e5c4408fb90b3e13742d289c5131e205c5e7839d06022ce4863859a8013069c0048b971102057444886eb04d909ae15291a104d509b63c787ed18421c943f283bd033e484c13686e50a161cca0d3c1a7006e387a179ccf7034f002401b8bcf073a002c04685fd0f221a9c00684a508522a0409b81a7045202020d3c00b011a))))) (q (q (q (ReplayFast.packedGroup 6 0x8163c8811300b21e0c37e8781011a41d420484c104c207dc120806b0f1e082c48a9049028a1f6c0ea408d80b21bf40fb878f0f0a081410482ab03fe0adc56c8479122901663c1808d048e1c9c204808d048e05fc3c287830dba01640a58af7071d09266648d2c80b302341238f630e4e016403480f10e021e440898783020a154c3c787850f4a1ea43d6877705f20ac4159833f00e90166046824702fe1c343c881130f1e010c3c2932709823d8c36e824900d627ec90d80eb239216dc08280591ace290452582e112c1091e046879102261e0c3c0812f04c610242c886e10d6a091c50542638f02023413191c50f22044c3c78043025e04141ea87831e263d8c1248553243603ac3d287a907b61db42db86eb072e4132131c7850f061e04380896b0dc63c4c15487730f461dc2097c79102261e143c187810f5647140a2859711f205c4124408d8f221e3c021808d152229a45478a9308b61a041e589e2811b00dc01a878f008616fc3c891e102261e143c1815d011a19f445b8237183625844af8901172e0a5c135865306ba347c3e181050b5e16b41c892670aa6108c09786290812078c01282a30112315432f912d04c60be414581bd262e32ac72842ef8212285a170ccc7182220146968a1e852f15c4135c109142e28843408a1e811b05743c780430b7e1e448f081130f0a1e0c177826b183625844af8b6f12122e5c04684230f860e4481785530ae209dc749426b8f1e1e44177826b020a05743c780430b7e1e448f081130f0a1e0c60d83cb12c2257c8268901198e24245cb8391162a108c47c902f0aa61eb42b88e751e3d09de78f88f884d71e3c0ae80430b7e3832124c783205e155c2b68f62848f006c85c42418f0a1e0c13b820503f613c42c6806b01ca0312109c6ab17e2113a0e2c78f0f0a1e0432f924f1b29063e3448c08831348647478a34830300dc01a845b031d038e1838a60812b1ba4285876281271f4427540398a5e40ca01ac0351382167c4e24035801627644e28803001627644e285bf006a00e42b440918c0e18141b0408f861218e203dc08102860312038c7e9148d01be143827f028e04f425f806a80b30414563800912bd012e081835106a61df40c48800804300dc0108f57009500ce01b802100662b8201bc4a7066a00dc08489f880ab040c020c3cb008100de4ee805513e201645048037022616844fa405580b228242b8805513c20d7435c88070f0643cc4f290ef074e3e2c5e88fd2806f0164504803700fa279201bc58900b2282402a89e101220f2c6a6858111362264081803716de27744f4907b0f620c0202cc05920024afa036c14100d501661e5858880af318c0fc80e680ab0254504806d00de015c038805500b201ec5b586870126023c10f8b3f048d025604a89e501c63e2c95f8391072e0ef44f48311079628343c787ed0fce1f946e7851281c701b4037805700e2015402c807b16d6024c047889d1132228442e8b6f11ea038c33e86890d0627b44fe81811a8a28340e281e3043e09020e2c06d00de015c038805500b201ec5b587b518ce3b6a0c0c1810ada086a071c85d00da01bc02b807100aa016403d8b6b0126023c950409580da01bc02b807100aa016403d8b6b046e0c741d38f8b113a217404a8ed10d06107a04ac0e3140a0e9c7c5889d10f62174036806f00ae01c402a805900f62dac3da81e304921a2404a89ec81c70e9c7c5889d116a21ec42e806d00de015c038805500b201ec5b582fb0dd6244404a89ed0d1209240f182131ab90256355851704b101ee038806f00da016402a8057012a3b6c03d82fd01c627940e28a09074e0bec7c582e1113a078c6ea41c581c627940e2826b1d4a1bac17d426b81c6279403d82fd03c60e9c8c48f8a838b038c4f2805700e20164037805500da025476d83711da1038e14b807b062227a4049809101c60efc5e183fa821710d42a940e380f608dc33e8691021627b203dc07b01c6282413581e300ae0164036806f00e201541aa8ed081c7025402b805900da01bc038805500f63b6c488807d05f6279203dc0e3141209ac0f181c500f60d2c0da86990f22180411b8093011e1f3c120434b90c223d40c041c58f8a1622071c07b13da1a4413581e3038901ee13581e3046e024c04780e300f628241a58793141a1e744a2893d17422dbc12082150c621c340f587c9158e42dc2db89e913ea052c463434b846e09ac071869b0c02382c33b872f171901ee34d86010f2201ec33b80851719038e23184650c02025440c84cd01c61e0c3c88793141228341c9834b26410e4e2db85c90b2227d2071c0e3141227e419185a913e10c8e34d87bf12ea1d1c78140e386463c0c5f886010886118c34d826b046e125c5068bad039e3a1c071836981ce156a1a5cbd50f390c8e4f8852708a2180413581e30126023c3ce8945127a2e845b78bfb0482159c10a817d175a1c341a58a0c84d7015c038805900de015403680951db609ac4f2832314120dc41b489fc86e307bc34685f717b609221b4c323141209ac4f290fd1d490d563468249174225140ad432384d602544f2805700e20164037805500da3b6c17082fa86030ee44fa42fb874e41b47c542e180e201bc036805900aa1bac48886010d321902135c26b052f01f4504426b80ae0164036806f00e201541708ed1052e) (q (ReplayFast.packedGroup 6 0x3b41ab8207078503c674b8f330bc603c20efc44503bd10fe21f8cfe889b167c543411f823e013a224c60100aa204221fc207119a0d645bd8551078510ce3c3917f01cd10b607581728593053421941ff8c0a181c06f41df8e0e191a032c9a3132e1c3c4cd404782ca07fa009c0850296004c00d81df008e0c442168da4808f077c009801b029614e402384330aa5011e22480470a7215c442681df0026021c29c8d550ab61154032913a808f011c0efc0130a723d22023c00b008e052c0ef85b71715077e0ae81df16ba306c7ca41df9556102423a910d1ed24132009c14b00262e2a09fcc1d148d004e00983190a72067c0ce813f1099004e18c814b0a7247340cf838f0c5a077c16480130f190b2629c8319239a067c0a5838f0c5a077c6e785b70f1a002c1c880470f2a24d43e18955129e2eec5b7879d18762aaa157cc931539011e0a580870a7210fc023831908c20e3c3c08b8b109a067409f84cd0c5a138c0e882c8827f052c1c48fcd0982075409f806a808f011c37e8260808f10f4302801b089a10fc0a580851b4a0c4402384551715011e2798047055d115600d80850a720a2c2ad8ca3201111360a580850a72004c4ef844d171621340cf84550ab6118425e84c900d60a2c0b8900888c3277c08a862c88ab14e421e8115237d1136009814b0a72113421e8319022a24a47e6444d8a72004c4ef814b087e3f343c4831109e61acc157cb730c8a0aec157444982962e2a21fc14b085b067c5c5442987fe01fa20fc081029a165a205c6f50de601ea204ca9523ba16e40058a8a835b06b40d48f2f00f5100e49e8bfb128a2c0c1ced1b90acd0156009878f00861e4402a898f15062a4429783cb080610241ce8a4680ab100c2cf840900aa15c43c7801300861e0c4c58a4521de0c82204c0550f062e22201c01319ed015602a80131436167c50e40558f1e004c021805507e50fe60848a8e87e719b454143e3950e313c53343b5966a2b2c201439d84ee221c15540e183c201ea047c5b102aa01ea01ac035011d00de01b80e0819300dc064439b806e43221c9c035006e217a149c03705250df601a803711b10b1e01b8035058d0dc601b80350ead0d8601b8035090905ee01a803702f50d5601b8035087d012601a803700910d4601a80370ec900fe01b803e869700d401b8454868f00dc01a8490866b00d401b8fea864300d401b870a860300d401b84f685fb00dc01a837c85f700dc98b40b3806a00dc05942db806a00dc47742b9806e0d1a15bc03519550ace01b803511850aae01a80370b550aa601a8c50854300dc01a858e852f00d4418428d806a00dc462427d806e00d493b427b806e00d43344135806a00dc09a4277806e00d4150426b806a3fe2131c035006e40e209cc035006e04e212ac0350a69091e01a90ce83db00d401b81ec848b00dc01a909e848300dc01a8942840b00dc46741ff806e239a0fec035006e3b820fbc0350ff1078601a8ada838b00d401b8aba82ab00dc01a881e825f00d401b87fe80ef00d401b8076825700dc3fe40af806e206a02ec03700b9023601b8816811700dc56f407b806e315202cc037006a2052016c0371601004e3c881130f0a1e0c3c080130ada00b4057805900f6154c2ab843501de01fc0358dcd04fa07f412291e280f71e4408980130ada01643c7802d015e010c3c287830f02154c2ab843501de01fc0358dcd04fa126c7599305020a17843868215060e31da02cc7910f1e044c009805900f61af40958035006e1e3c021808b131e0df450e408b8f1e010c25c85430f2200dc01a83a707960bfc60e85bf021225848268973143e288443d88870dee1be42d585af090e315203dc6bd0086291c095805f8212284a02cc7830f22044c009856d0aae00b425c878f0f0a01d4082812f02fe052c92c85d8805b004c0168791022615b412a80690f06154c2ab91bf086a4d4c05a90e904f607f40e2402d8f22044c00984b902ba1adc2b682550f1e1e0c016812b00ea055402c81e10aa5016635b8791022615b43c787850f02022428f91ef04663fd47e68059093e10d40a6827b1cd2247202cc51f08c214440a6877105722472016c7910226004c25c815d23c215b43c780430f0601644aa894f12022dbc60d85b723ce476c79c85590846188c34183cb0f962104016832080b31e143c187c307223a4c13b8556802701640098709002601643c082c903fe0ac403d879102261e0c0468637237e10f405a85570f4a1132009c07b00b21e4408987830f02004c164808d0c6e46fc222843d00d619e40a1855703f61e9416d401380b201ec009879102261e0c375805f237e111421e863d00d6050c0a2808b03c33554204408b8f1e010c08283d51a4a04cc3c887850f02022414681e1042a46cc56b8c7680bf1bac02c807b00261e44089878f00861e143c1902f0aa6031c2b883db1e3e16dc6ab85971fce004427184cd033e006c6d2810506f63a4c4b3808b101220fa009c79102261e0c0fb80130b2e46fc27192c280271e4408987830f02004c3d487ad1d42017c90d902f1e1a02d42048e090b21017e3c284450c7a017a0fbc79102261e041648201011a18dc8df843d0286113a046c7830f0244bc31f407b80b21e4408987850f061e0437e81f7011a098483a8409098201ac10280ef040201ec0a184f11715) (ReplayFast.packedGroup 6 0x90c56382150e1a04dc72c82e907e506d6005822d0d7204ec0828043022606d413280710012221417b4265845a1ae408981b50a7204ec08280550b6e2cc40288cff04ca177c1e98b8b25124b941d242658016010c1f9815d05d23aa2116c13b020a0c1c0058043084e01d403e811323ce4cec44288910a720f142db82d6827701540058043077208b429c826523ce1a7c03e807105fe0b6409d800c85b301c4107869f0086015421382d9245a112216cc2ff074e0f2c8ed815d06c2008c7a342658016010c1e58055077208b41f98539002616dc387908312be1d3c8ed86ab13be0994248831116fa04343028753126d099602a807107e2412c403835d084d08b629c85b71a92157a107c0550b6e083c11683f3184238e4132810507721edc2b683dc84cb08b41f985b7184238e40218367078a0994183870d0e4639dc089895f0a720b62132c5b7045a0fcc61080431c72083c02a8265084e35a4038800906ee2214089869505ed09962db822d07e630841cb8043041e01541bb91e712a64cec175888504ca1dba1bbc3670c1204dc1bb821510f239fc309888504cb1bac6fd422d8b6e099471c815f020a0c1c1cb8447006608b421391fb085617d499d888511220db42c28d2e82bf01540af4447877a38f2132c22d084e083c02a800b00860f2c13280710f6e01f48f3908312c2331c0898d350ada1a246e842658016010c1e5822d084e083c02a831d2096099484191e70f7224ac1af426580161972116c4470016010c1328105078a01546b486c1041e11bc089822d0c022d4422c8e0f07e215dc3e5870d029e1224476446f888e002c0218265020a0f1402a8d690d82083c23786950f720fc43e590830e1a0ba48f38a0f029e180473288ec84cb111c005804300aa35a4360820f0b6e0ee429c801308de1a541e5826501120fc43e5908305d2479c91689df0a7e24ba1f8c961110e0bde1f8846684cb0f2c02886c100220bdc291870d03d631bc3e5920704ca258443b81e3110e0a7c3f48466888f01542db8e3909d601546b4820f06ce1ee41ae83f1148e02c4004888488570fc4548442787e228ca1f9ca9307e316fc2dc8043001600ca107c3f1008616fc10743f1841e002c2dc8032841f01542db820f0d3e1adc35c86ab02be2a4402a85b71c720ee465283dd802614e48248d4902fe1c0413f8f230a7a1b9423c8f1315d9083e2db820f1c721a7c215420f820a1a7c548820f152216dc2fa8c211525083e35b86b914d2083c51942fd9f02081212fca6904be2a42048c4431a121e1c04842898f0e155a136c6bb0a4212a211ec0af10e9034e1d3832b1f82031c31384230ab9018e1d491371bbd00ce11e80331462034c5428289148a018c197864e80c700cc5188289148a034c54281ef00c61fb411e80550e4a308413681051ac61d4428282b505fe0a7c34f8877150e2b2c1ee426d932a193c43b86eb111e09b2144c2fd020a0a2435b8a6701a62a1403e8a870bda00cc1078a3085fb0a2435b8a6701a62a1403e8a870bda018c3f68033146201541b384fb0b6e0fc427b8ae514350a260698a8500fa2a1c2f680630fda2a0c0198a3100aa1e5c48187b714360a2427d85b709ee16a4279428997f230da11ec0d30066018c5188a850d1e299c8c38cf680c72a0c0218063148a034c54280331462262c1e5836080c7010c11e8a7500aa0a24031835b0212286a144c23d14ea00cc144813114350a260848042847b150c67b403399ee00cc50d811b8d7206d2019c055047a35a45228289150e034c5428055047a11bc5338a830222262c2d685af138606bc0648581129e23c441b83c70792451c820803302350a2602a823d150604441448a45138606bc084804320ce160211ec23d148a21bc1f9423d93161fb417e8042836b01541ae880681a708f406987ed0085034e02a898b01a628c41e58427036a2914825817b0f960854386817c884f2a1c213844701a628c424884cc888f111c50d44cd899a2912288c95d1a3113364c5843f8796087c0bd40d381a6109e53a85a91505034e06980551be60144213843f1489034e02a898b1962133452283cb05fe0c841aa80c7105a034a266c055166233da213ca1b13160bf211ec427143608f4021844782122a0a213c427088e2a1a213c0551c1e28c411e80430796262c10f817b148a1aac481423d847a13ec54184cd084d13ee02a84eb820a057e1db815f0fc513363558d450ae233da11ec055099a180434c823d1735133654385b715061aac6a284cd151217d402a898b09d6299c22d84f7146221bc7078a451436270c17f80c91b720e9c4318217129e08843e185af0a66078420544f7843e0fc43448869143615c432544f39aa629d2266cc210dfa180c02a8725099913ae5418829105513363f288570dc112e6044808509450e763be8b3517f60e72253c6010a3a1902252ca17134e29a207ac44301ea3b9a198c7ed162e0cc428282b487bb087c02a8aef202a0ef41ee8042892315c41ad8490893722ec03d449994ce16e4534411f88861b6479d86b101ea157426b811e892f022439887d6892701fc2ab449181da43cc7f080e6890f022404291c0890b0fe450f447f9dfe031223dc0890f1a152c8064475887a0c62233ca1d02061652096c0ed06ae15bc0268e1522c204b2232c60b0ccd11863c580568787))) (q (q (ReplayFast.packedGroup 6 0x93428d8a45146207e46318c81143505d60ba815700662a2c0be8a85039a2a1c33f879b127a2dbc49f8b971506262c54692930c66061452285df1e8a2f7448382a114ad06160198a8b0cfe1e6c49e8b6f150618cc4a28b03127e2e5c4c58fb9000616bc52b83710b8a241a0bec1cd150e18440198a8b030a295c1268a45062608040be879d127a302c565933b146106160c281dd8e4a0dba0c2c611003600cc545818514ae365c0ea839102d61c0c1ee8069088a0da470c80b9148a078c33e90a8830b2a340198a8b170200cc54581cd150e18440018a4503ba1e6c49e8acb0dfa302c0c28a3083bb07345438033151619f4191867f073228c41d28a848333365c0ea819902d6005a0bac1750e4a176a0bac1cd150e184400d836f012a07440ba85db0fa600cc545878314ae1e740ee893f128a24f4370800316062b2c28584cb060e29147c682bf0c8a19943b68a850d76269451841758c220dbc0ba850b0dc207763758a57006619ac545417586de295c308801b012a0a0c0e68a8709de0c1c0ba81d10b6e07743708f8d14ae0734543861100662a2c3ce893f000629142ef86450a4a390454241dd94ae0c1c0e68a87037a2a0c0198a8b13161bac3ce8ddf2032085c49e83a1073e29145658bfb0bbe14942d680b2839b184400d84270f261cd40ee91b716fe02540eb89eb0ce6073459141dd884e1cd43c9861100360ff41de84270e6a1e4c308834903ba0e540e68b25231a2c8c33941cd884e1cd43c98611003614243b184691f1a075c33981cd091615721cac4270e6a1e4c3088033151627ac33882150cfa1e8449e8acb1c6e0fcc52b41dd8e6a18445738ce703ba1d841ca442780662a2c5418a8d084e0ef46f24427951a00cc2138a5715161e7449e8ec91505109e391836e87fb02540cf81d7249245ea0e6c3f314ae031c541824d148a03b40e68a1a87e71cd43c9861100360dbc5928287249602543718bd90eb23aba09dc1990275045e0198a8b150a2a2423b8dd281ff069407f811687e3057468f43eb85a241921b4d0e9088a1914100833d06d1074e33c817101de13a40e9410b81ce042c1d142398d0e1e7a0e9c1d3148905ee1d3817b05fe08e21f3c53311510f7694d850c85970b2c1e9406f80661e7c545406d850a09fc037801109763f0c03643d38d921b2c2fd84d509ea126c25942bf89ce0afa1d6ca1b138636fc400432380662a2c34886870d1a299c543807915090a5e37b808a851f17b434e83708077081c193803a84f3453c184834c849b0d9c0e9c03315161e7452b8003127d073e0d78a1a82d300cc5458a852102299c2f88627080214c42b78a830f3e0eb449e4119927a2fec4a28b03169a117425b8824814700cc723408f8f3a24f45d5808e80f31a6c3008be50dfa073c1d2844316f61a6c30083231dce15b44ea8be50dd62fc40e9824d0f0a01e408c80a3071209e2051c169014509e614783d282331a6c3008be5049a1e4c1918ee70ada1e140e78bf103a6054c2218b7b074a08dc2b78ab103c62754375847112f2028c2db8d57018e0394145853f08aa0a5c3548d25071a1f0c44086f1073e16b450980210206046203cc69b0c022f9412687930f0a2fc450781cf074a110c5bd83231dce15bc4ea8ab101460394231866704f201e4267819f12f109e61f58fc304f10e364aa894f110e2dbc3e68c14849b1a6c3008be5039e2fc41d2824d08c60394051424d839e1a6c2218ab10c022f940a785f90e9209320e9c1710145073e34d860106463b9c2b7856d08862ac40f18be50dd611c450786fd07ba08040e881cf03a62eb41f382798ab63c7c13c838c87cf01d476a92d1052d0f7634d860117ca2fc41918443242e3a1a1d6cbfb0e710c8e1ee878309ae110c4ea869b15620eb43d390270e1a0f9c4ae80e70f16078c3008be50dd611c43918bf106462eb46b9855d0ade3d1403a8297027a0e341c78391077a2544276429794c2298c51f8a5f142a29644bf829687a70f4c71943dd8f06135c22189d50d362ac41d687a7204e18045f2854d08862fc43a480eb09410f4e3ce8ddf127e0e445cb838713710eb622180e704022ac21d2c60709690e8e073849284c3004c1308319029a0e3c7f3828500210dde23a83a282fb1bac3818ddf01de3f2a07ac79302f9013e02786b10ada03d21b1c60916f902462b780908447088c1e3834c82f32524404893d15960f240bc83f6858b0b141fe43618d0e087c3ae879a86bb0eac999432783fe414a050c2ff127e2f3c1938949101224f4565905b0cb637b404680a11e690bde1e581b996ba434460d406783263f8c0dc806702da15c489f42f3950e0ba62cf8a90852f1e7449f89471bbe250469c88f5075a1c5c38a85ad052d0b9633f82a720b21342171c8930aad0b661438d97055b37ac15642d78b9e17340aa42279d5e089a119c6e31d961dca118c23104660b8c172836e84d712ac4f7401598421c943f68055002a209c39942658b52150c12c854319ee150c004800b0772010c03e8105148e0bcc72141bb82da06ea08cc34f191e0462121c147071108b677e826a823f15b408f421d85ba08720dac7ed173504ee04283e11b4904de1898fd081ab455402a86010d320d8a004c0091c721fb410740cd819a0354070400980aa002c021813b020a08b435c81b500fa01c4004888512be) (ReplayFast.packedGroup 6 0x29140318a8519ee02845468a57112a2a1c0688b7d015243a4222855a815302840198a8b131609741a28207146202a41b240d180c62a1400f8a4519ee180454380a3129220243c38a830ea6034450d8c3714ae156c06cc7530c6a2612068c0331516262c1e18a3101530c8c0c08a670ade3d02053c307077e24fc49e894911222b2c40480d106d60db41fb83f5052a02a40d6406f8ef2186c615406399ee00cc545801f148a02840378a3102b61a3449f8bcb00c603b40538391072e295c18880fb068a2a1c0f18c9516ad029e00f8a4500c603b40198a8b014201bc518815b127e2e5c3468615151a262c3e186eb065e38542ad8a671ec605440c08a8680c700cc5458a8300de28c40ad89491012251c5e2893d17f62b2c00f85431316286c0d78063014e25a41fb85af0b5a0bb4046808b1066036411f81fd0759029e0198a8b150601bc518815b129220240d78063127e2f2c34680a7003e29142a1898b07220e5c1d58a57062203ec54385ed0b5a1f0404684d10c4622b40f18119068a10a421840d381da49ea037c01f148a02840198a8b01a62a1c33f8a8300de25244048947178a08dc2d785ad022e108c08c855b018e03b450d81af023a018c010411780662a2c33f806f127e2f2c8b186f9022d046601984710142108c332411793162a0c2d785ad011621c40198a8b0cfe045c52b831100de2524404893f179617b411b91630c4e1f040f18cd118c6073a08bca8300de25244048945187224fc5cb82370142262c2d78d1f072e16b437c808b10e233440d7880f0bce286c076812d0ab620f453340d3846e00cc545801f1506262c069856b0d1624fc49e894917962e5c4488acb101203ec52b83bf060e16bc7178f171b660bc42d6823c81f72a343c980a1003e291430a831106c6104c08b89711929034e11b8a450a8600cc5458a831316299c0968a1b035e1e744a38949178a202403185af0b5a0234010883301b1029e54680331516029c191867f14622a1c065c60d0195029e30a80a101f60cbc544801f148a0c4c0de80331506262c03785ad127e16bc5e58b97247e374c36a87c308460a8c2ad82fb01da08dc1b240a182fa039a04bc4fd0acd007e0198a8b15062a341d38cf70a86029c00f8ddf0b5e16b404b80331516007c3428a830f3a24fc5e785ad0b5e0e9c6ef898b053e0a94046805d00f60e6c45f85ed0231025e0198a8b15061e7449f8bcf0dd62eec54483a7151a262c543879302a212ac17f829f014205e415283bd078e02bc0458157038a24b42db851908ae1c7427f401f99ee2a2407d81d3074e093452b831d14ce028c49f8b97179e2b14375801f0e4a034c54387930c121a840b081512122025c33883e108c643546f581e481a72a0c0198a8b19ee2a2453380a3127e2e5c2d7898b0b5a2a147dc805d117e02bc43a808d115a01ec56286eb129220245e78bcb03ba17b40b48d17143615bc069811983d2188415b8119156e07ce18281f682d32a142a181ef16ae034c0b48430803f0c74301844306ee007c3228c07041614443ee85e883bb00cc54583230cfe077451840a781462a0c49f8b97131616bc56282b910660e9c0f98a87042e2f3c49e85f5150a33dc1d3803315160bfc7e980a71015085e0198a8b0cfe324c5cc806e83e71b041d38033151607cc1978dde83e71a5c30083a700662a2c3ce8ddf127e1bac5e7824e83cb365c18c8389070e051c14289f683bb2a14301801e83a703ec07341cd856e213a0d1c1e51bbe16bc15180b2830b1bd41cf8dde82fb03ec54481bd150600cc545898b0a4a1e7449f893d172e2fec2d785ad02fa15942b181850f862b141d4807b011a21440e681a3150907365e5898b0bde22a405581e10802374c314832303e5068e0198a8b0f3a24fc5cb8185158a29143e183910f0e04dc100854f01de2fc43224185931600cc5458a83037a03ec544817d0f3a24f45fd87830a4a1e1c00d86eb065e34241f18697094d05f63ce893f172e16f42e0817d0f3a2524404893f123616bc2d685e500c601ec4328155030a1f040d183fb058e2cb41e941a385a60b2a0c2c2c521a105f62d783971a3e43442d686f50782022c0fe4175818e03b45a98a1a81f700cc545879d00662a2c0e68a87030a149407d8a850cfe17b40be8ab7060e295a07dc17501f6074c0d18a5683a70a1c2b0924a830b24fc5cb817501f618440c28a850346295c143924b13be1cec59285e90dc6138c03586eb03a61f0c5628391026e29120d1c93d159624fc0198a8b02ea03ec1de81cd150e01141838a45159e0d3c18982011462318c4e14185927a2b2c49f8033151605d407d83bd039a2a1c2f6817d14ae01145228313060e146c1a78a31138607e4631417d80662a2c0e68a870cfe2524404893f172e05d407d83bd0c2206f4541898b062e0a1c925873b0dc63ec417286eb0f86134456285ad0722078c17d81a3148905d607d83bd039a2a1c3088a8300662a2c4c58a8d02ea0a1c051893f128a24f45cb8b0316de1f2c4838bb30e1a171470986e302a61bac37e87c3150a19fc1b882a309a105d61f280fb839a2a1c54180331516262c0be8a850cfe1e6c49f8945127a2e5c5818b6f02ea2a3431980fb14ae23946e185af06e103ee54680fb06dd05d60ee817500662a2c3c2817d150a0734543867f0f3624f456585ed14ae)) (q (ReplayFast.packedGroup 6 0x7c00e807900a6180402a832d090e085410e822f171a129c59587471cd611a404391ef021e019c094816702de0e2a033c00900ce05d2044c01d0d3e00340ca801700aa025400f85390026455404484a3014205343e340a1832a007404a801f0026015400b800d0d3e14e48aa80890142128c403807d059a0f6a050c195001a01f404d85390d3e01543d980a1059a154a050c00d032a004c02a80170d3e007429c9155011200440a68d570f8d0226044847b0f12182c0a69128813724ac09240958afa271c03e859f148e00346718a32801b01f43cb809b002e028400681950f62025406d40a1832a1ec400e804301b600740218009032a015417f8b8f110e304480a82151cb217e40f58451002636f400f4095832a1ec400b801f02ba05d404a8215129e2dbc4aa80090d4e01543cb82ff0a5e21242f586730e1a1f2404dc01d022d025600b801f02ba05d4004801d00cf25544438043071a405417f8148803b015434f872b23f61fb41db8751057a0ad490587750a1e094433a4017832a025403380e70a72026c00480670a72028404a80e703aa365c09983910332149400e870d00aa005c3f380430f92257c5cb88a50d8609ac2c34017812a019c0738d9703aa05ac6e6809500ce039c6cb83b1001214e405081d502d6005c04381330a761e2c292878700aa27bc1b484ab0b0e237c60880bf0ada15c42a687b30f5e11a42d38343121a19dc2a440bf812a019c07381d50a7227bc6cb816b002e021c7c6801d00aa157419d8172813707546cb816b0351019e00e80551a92019c04d814702fd026e033805513b6183c1c2809b0dce104478e806700aa276c1c2860f01361b9c20883110239026e6e6801d00ce04f40bf406780aa352400e80950136276c18880670da61b441c582bb017e10e421e806b042205c459087290e8e1d2c3a28557046a1ee4246894c817f156c2a981711045019e02a8095003a026c4ed80bf02da156c21c806700d505b602a8095003a026c05f89db062244ec2b8816d04fe2e74035416d8c1e1b9c2088552817f015404a801d0136183c6a4819701d605b413080bf02f9065e02a8095003a026c0cb84110ab5065e00e872500aa025400e809b0c1e155c2b88d490dce065c00f89db06221c340218e3904161f220bec7250bb606840bf41738e9a1ef204dc3190db60722033c789063210449654041956a154a00ec09b00820e141bc83190f12015404a836f032e0a1413f80e700ce1b8455a84bf098a01ac00e85530ae202fc0d685db034205b42ad406780820c64033840f01360a140be801d070a1e2402a809506de065c073855b0aa615b42b8844b017e06ec0d081b50bb5019e04d828502fa007436b86eb00820e141bc831906221e2402a809506de065c13f80e712da108421a843900d6019c0d9842c80cf007c02a80bf00ce21ac2ab87ed02da073a033c0550aa205cc03387eb008605d40fe895482fb05f40208319012a0dbc073819d081e156a0cec09b0dae01041c283790622015404a836f032e06740d6c7ed15d50676021801f0dd601542ed851502ea1d7c3ad89550f6e221c2b881e482fb026c36b804106320c4402a809506de065c3758789003e3844075817d00aa10842a8886b0fda1d7c2ed851482fb0154228850f0fd6010c6de8db702e9010602a809506de276c0d680e7008206e4062404180aa02541b7809b032e007c4ed817d01f204340ce87eb0082010a0e7c5db034106e612b85d8835b015404a836f0eaa182407389db016a026c13f814100d60a140a380110dbe065c144855b0ada139423585150bb61fb44104197850a09fc00990490022142c7f3841f070a1fda04dc09506de015404d819713b602d41c74197813602541b780e70f120c4418c86e90822154c2b8913b1e3e14a204dc09506de039c02a85570ab615b44ce88f2812b026c1c180550702276c04a80e7029a02d40a08197039e373437281ad1f1a156a0d6d1ef0a162c5a04ac09b070601546a485390702276c3088197039e1d8c04a8c2123dd026e0d681b901360a1c27482ad013613a43758391050e184400d81ad077a074c925873b012a30820e9c009209a010a04dc05503a6276c1bf860f03ba1ba404d86e683bb01540e989db037206b400f83bd082213140ee88e3008615c400487cd041725840fec88703cb167c23341dd87c20f7c00e41d380aa039c0e485eb037206b41de817d003e167c4b141b9835a007c02a831113b60ef40dc878701ce13a41c890e90766263438681cf010e0f8402187cb12c2257c6638b970d8627bc1b484e109be167c03e846d04be15b435b849e8373015418889db1a922df46898257018a066c0dc81cf03a609fc1ba8ad283a7048c372915921d1073e39e904e83731b7c09190e909c2156a0d6c00b23de2e2c00984a2835310ec16c417d81ce15c44334179a1d210520bac59f0f860e9c52341698c964ca20abc1a9079e0fda08ec5531046156a08cc10514c1045e0218aaa81c312c425680e081f70dbc1888cd70dfa0da4370806d1761034637e86030dc634243708f13237902a630890fe8067081418283e6803f00cc545801f20be2a0a051c3c516ba43446b34063872e06e200fc01f148a028c52b831100c5028e0198a8b1506262c1cb879d1bbe1374053406399ee007c5228a830146251c5e28175003e) (ReplayFast.packedGroup 6 0x17c42f980b2808301f402f82850e4a1bf405486030dc2002c02083e10022131428091bd0faa07240738cf68083002403e804100be1c9437e80a90c061b8403680550172191435686af00a62dcc5d8833907660cf47f980fb0ae9015603e804100be1c9437e80a90c061b840368087001634847c684e106320f74285919d01ba46dc3c180c50f3a03e449e8bfb0082021c005801f19ee01542978e3b0b7212640c38a908083002c67b800900821e143c1805f0e4a1bf403e80a90c061b840368d0901a215ec3ea855307120b8c27090e88083002439286fd00fa02a4301821b1a12039c2bd8041022901f630187250dfa1b8402f800b00fa1ab432080cf017101f630187250dfa1b8402f8f1301821abc33e87250c061bf4370807d012a021a04dc00b003e14bc2cf8a91189e29a204ac00b003e1e6449e8acb0b3e02da043c009001638ca03ec793029e1a5c113405f8dfa069a02ac6fd012101460ae817480873fd43b8401d8846450200ac31904850036371806d0dc1002600e800d020a005403a804304ca0034082801500a2290c001895f0012359a028c0510f620154021405184b2007402180510236015600a8087001a0414004805f012a306a028c01d002a003448a401d8026021a00ac05500fa00541ad865104b20054134857101da02fa00ac00d020a021c03e809d002a007404d805119fe0574252800923c2116c18383bf072e269c6a782e70a5e0286005801e813b269c510401d810e0074009c00b0025007603e801c8137027400f82650135027603e805501aa044a04dc57d002a01f4006805501362cc450c864b1c7e207204dc57d00fa027404d401580fa096403e80150142015406acb31013b461c00ec0090039005600a809d00aa35a406a409d801a04143f6804300fa0024050805101aa33fc60d895f11222e5c4b08887010e0f14252830718b216b42d78f1712e6022c04e8c1108b60b842b487190e36041c0e240d5801201f4050801d808600342f08eab0039028605082690ae203b422f80bf80a6169c07385568143086c021807d010e0284329801f0b76306c4b08c11010e010c03e8653003e16ec02a8cb106b6130c132857102d102861ad807d00aa19440988258813709942a040958006257a043c0950016007c2978087022200340048544812b021c088800d020a010c0048d6704de2582043ca1d04ca29dc04a808715221dac1328a770ae20034082869f0535025650e8265023629da043c649001a021c44280b6810f28741328a770ae2003408280550006291c1ad82690f7a1adc029401d801a041418390bf1d5a39c200ac00d0029005e0e883ba801b00340ca40138b3e007a006c017002618540ae801d001a32f4043811b012a1a0422d809b00860f2c4f182671525026e004800b003e21bc2978175129e0e746a74095810e046c0048017002618540ae800d0f2e025408b800b003e461c437852f02ea36dc2a440958236002400b80130c2a057402a83cb0136413459883a701b5021e0048017002618540ae801d001a32f40438095008632941e58c1d0e6e167c82689610ada16b42d7801f074e0ea448085390aa6108c21a82c90c52188c0de80250d060bea04ac00b003e461c2cf8a68810f005c009801d001a1a0422d80870016007c2978089012a234c485908f22a62f8204ac6810c2a057465e8bcb0b3e24cc5f18ca714660c2c21285a5048102262cf8a92810f007422d80130d0211c400b800d197a18540218ca5079630744f18961198e2c5200ec017001a2a8400986ed08562a4400e80430796167c8268109003e0e9c5108ce514950076006800b0899004e00687970026045c00582f30f2e004c08b800b003e0074027c59f151d00763cb8013022e1fb4107801d230e002c00f800d002e21cc2b880510a5e1524469804f19fe380c2cf893305fe291a027c8730ae21fb402a86ab0f720edc0af9187002e0cc41af85130fc20c44044813b1b9e33c430382010766386200ec7970026086c08b40138796021c4b0896710f6221c6088cc71012007404a8013009e0bfc8258c7116aa0a7c82d817b04420aac0e681f4809f005c0ae86eb0796003402a8a4b148e017c6f9809114522c3c5774013810e25844438c11003a025400b815d001a015424880131662013a009c017003a0574006808712c2221c60880950922014467f831100aa022404d8013010e2584663800d002e38d400f844d198e003400b8e351822423a04dc2ef14d1025600b815d04ca0f2c3e2800d0772261c53d864b1b920aac5219329002e00344cc83b900aa25bc2ff401d803a021a009c53900261e344ef810d0c0a24da043c009183500764af8b9704ca0f2c3e2800d002e1f0c0b283a9003a0ee44cc8a75130e29f49128f5f0b4612c457d8067806a023200ec95f172e1f0c1d4816507222b1448d8961198e0f2c03383111fbe00742b68009010e0d04242808981de1d4c1094087801a0d6460888870796152416f877d1c91019e3e2800d002e0d9c56b8a4b149a29244bd85f521f2047c7af8a4109aa116c03d8fff178100761888fdf090a3b7c1d18607026e03bc109400d801a01f400e86eb00ce065434c805500f2249421e8601094e0cb4243822e80cf007400b815c803b022400e807d001a065429c80d4803b06540448699001a01f404d8449087a)))) (q (q (q (ReplayFast.packedGroup 6 0x481a0ebc2290ce903ae0a281d10ab6154c075805683ab156c7b1801e82e3014c7b2810c82d7014c0b8816b03a2156a0e9ca730d162a7a0e8c01f1d3a052a0e7c3e10031073654b841911ad072654f8b0d154906ee04a8109008106e621a8464836f04f408641b582661b9a0d9c8911d1a168c29b8583011a07dc1388372835f05140d68e13029106b609d860f0dc106ae3008d02835316dc08641a78dc21eac099806a8343014c04f80bd03290676311862b0be60a8c094419981f241320cac1490295064e4b08194831b00c41be40918122021c08b418b8b3e02520bdc341068a081c0594167822a18043c986971d4a03d4395863f040208bc0a781671ade1dc42408e848123024400a4177843e1b3a05ec6071ac9027e302843d0c7d024605e801b0f8a05dc04a807300fa1bac37a86f300da1f042cf85af011a01ec4198091035e027c022817b0319027e04a81af00a61f14039809f018e156c221806703160c940f18ea5031b0664015418b835e21fc5e788f511363bdc4b28ded01af0f340aa409f80fa0c82048c54300e6006c03e804103160114048802b0bea319c4b08849031a0c82048c04101221f14036854300fa180450786971d4a18fc799843d056203c40fd809f01ae0c820c5c09100ce1f140368073078605ec04d802b00121a240678b06830f1abc0c5417b80f204540c34177817a006c0bd8177002a01040c98087012a01cc375806d0f8206740158079030f3a945078697030d067608b81af0333033c4514193812a064c0cbc5a900a906561469082832702f400d86af0dd6036c0bb818b840e302c06c864682fb0d0419f80f3002d05ee0bd8055017a006c03986eb06120c2c37a86f30122019c043817d022d061e10480f082fb025403e80f9183a16bc4b0808d18223d4c0fb417b8b5202520bbc2ff008905ce255810c802f048c74d801682df37145d981c482db01cc015800904923d420b4c4b9029502f630a80bc82cf1cfc0a78503022a1a5c744849682c317d43888b64823f047c5f8809082bf16840504037806e02820a8c3a9011500fe3bc803e80030c0c000414d8ef60e72024c45b00910036054800c803315f400c401f8b2e007a0a5c593003d05260a6801e8287050c00f4145828a007a0a3c14b003d050625e801e827b131c00f413b8992007a099c4c1003d0206040801e80a714e400f403f8ef6014a000c001007d04c659a91b8819b1abc0db402380460332013c027066904a601282fa824b1cb4465411f8ade0a6208ec67d073100ee1ab803a81eb1cac07a411b8e0a062a01ec00b007904563008176822730bc03e41119c36045a087cc0300f904362c8801e820b166400f40fb80da1db2004c0091df103e6004840881c7002415740dd80124c4206dc00901c500f6004803c814b002405240d580120a42067c009221903060048f68817f002433240b78012310a059c00906c9026e0048a3a812b002454a407d8012267a039c009154d01b600487ee80cf00245384057801215ea02ac00914fd01160048a4e80830024512403980121e52015c0091545006e0048a9c802b002497f400b801633dc00a80410016007c01583ff010e14bc2cf85a50b46271c4c78a910cfe17b43f88ab7127e2f2c00d8a331406019a00dc725008200e400a802b010e183c69086e10016105c4e3801f0b3e2a443f8893d17f619fc29785ed156e12fc262801b00aa011450e8cef0016007c2cf8acb0b6e02c417f800d0cb200dc1f787ea80ab2a442f68a6908b60e72022c6bb050100ae004800b1c6600ac005801f0082005417480390e4a1e7449f8945127a2c0c5fd8b43006e002c00f852f172e1f14360859f0b4a168c4e380451f72263c33f85ed1f6e02a4046807b013e07dc4938042806f167c523402b8016007c020801505d200e439287d1005601b401b80ed00ae04b463181db03c61e6449f893d17962fec005809b0ab6393c2118b62806f002c00f8041002a0ba4036852f0b3e271c4c78a1d0cfe17b43f88ab7128a24f45818acb17f62d3408081030616100c184802d88ba081401683c706a500ae004800b1c66002c00f82e90f8a1b048728799127e251449e8bcb17422c0c5fd8c0f0a5e2d0c2cf85a50b46271c51985ed14062adc01b808d125a010c015830f013e02a452c404388ba01546c3402b83ee09147b380730e41005601c872500fa02a4304909102a21e4c00a80951f0e1a8c11789ea802b002401c807d21221c9405481510c121e4c0058161175a1a84705802b08c619647c690d5063200543f584371bd6137c021877f0326094c12884f904da15e404ec0df1b4d0256113867080fb00e40a887250c121b8c3c9800b00fa21e416e81d700d243548668d3e808b002c00f859f14b20114523407d807205443048bad1f0e27aa01cc0390dd6002c00f805f00db0024719405f989a347c2cf8a588073021c37f8dcd0dd60104005801f0072182402f4039810e373437f86eb0082002c00f803900bf1e7449f8bcb172e05d42cf8cf7138e03bc54885ed0cfe2ffc3124039810e1c94005801f0f2625f402f867108a200e432c87eb0b6e23446dd40398e4a002c3c9897d00be06ac592867108a2021c6e6801f22da0c640a08cf701ce039406280f90071017e3c987250d461d643f187510fca067c2858b250809015632b872080a7) (ReplayFast.packedGroup 6 0x2aa4830840b00ea29cc22d8161198a055410c85c1056e313a03ac4430d5a3bbc2ad81e3018e32ba023cac50dd6268c03686150d82180c068839b1a121c3447b8c0914e500ce04f80750a86000430a80a30f3a24fc4a2893d16062dbc05e8a91148e263c5198ec71af6011c34385f50e1e281c7b38032817b2dbc0ed801180da00440738f45120d02961c98a4c8023034438687290f9216dc2dd801081473a4c17b8a5880a33dac2d68050813f0004036809f14a2291c4a0870d01a23efa04fc79d127e2f3c5cb80010d5e028c54b8003074e2b14531859f0dd6068402980bd013e0ddc0a4801f0a16128c278819f0bb20312051c79d1776043c1c940238d5e1bf4011809f0631016e5238a3f1d26028a011c6af0dfa301c05e80e6801b05140e840018002025400980a500da00040608117012a011400d802300b6003400080c880b7030404a804500fa150c0158683048a25844af896710f62e5c4048fb90b5a16bc3e1805b025618744388835064a0cac66883051ea9029603680010182045c04a8045003601f401180f9014a00ac064800d92be2e5c00180e30f86046403986eb0b3e182439180710346093c00640c9822e02540678bdc814b17b460d896112be259c6638b971012246402d8157038a0f3438d82c3222101c6391860921221b840728f13044d016e7dc85ad0b5e022a028c05100f501661318ddb02a901466e280590f921f2c2e180d680871be414b40018002010c005815d0149010e0288001153229240118a9f008626848f08a9b02ba097c4ab894f123e2dbc36382291b3212ac02981a8808f2e5c56284dd000622945e7893d12922eec5b78bfb101209dc2e88d7b1d8e07140aa88ab117a230442586fb00b644dc15285b5036212741a3404397021b040008a4913262e5c5e78ac509ba155414f8163054a0e6a018c79b1a3624fc2bf858a8003014400080a105d200040508127006d00060288023006219fc2f6879b127e2f2c5cb8c0f040a011c0388a970b5e16b403d80011c0218943e181e904dd0006057892d00f6023433f879b127a2fec4a28b03127e2f3c2f685430d82010c10b82b701920002021c8a9169a010c0f940718cfe1e6c49f8bcb00a2303c03841f18dfe07da038c67f0f362514581893d16de24fc2f68bcb172e081456582ff04d607c2023c0310cfe1e6c49f8bcb00a2303c4a388f5127a2dbc4a28b0314a219fc2f6869d2526291c5e58b97040a01c42d7828f00ba41c41368cf48063014455280230a86014452589971522479c3ce893f127a2f2c5cb8bcf16de16bc2d68fb90062023403d88ad04261de43be8531056e07a419280470d1610c43e08628808f1df43ce893f179e16bc5cb8fb90b5a01ec15b81e9064a14bc3bc82170f82011a109cbfb16de23ec67d400f8cfe1e6c49e8b6f128a2c0c8a2893f252617b45e58b97040a2524404800f20e20f3c7d8823d0441003e33f85ed0d3a4514007828e8423057c49e41278fe224f42f68126840b1be43e182a30c4907be5cb88e50cfe17b434e837102b70f5484341278a5e24c2007c155001e0d72092c79b127a2dbc16b85a500f5038618583090409015603d80e110ca09ca028c055189a014202ac055024a2a7c54b815b14e615ac49f8bcb172e2f3c2d781ef007a049a0f7ca9f1f721a2c4d18a3d03de40d4840808d03e641120adc12500aa11c40ad803d04c9056e0928a9713462a7c02a80230a8628f408881ef02b624fc5e58b971f7216bc81a808d115a08b46c1412580aa1e74117806e81cb08443b6400d84261c8c3048053024a069c00680a90296039427880c484e34b4460d4233879a3a62116c06d03471bac0ae86090e461b8c37081c10d423c4c8cf8232808f1a2c3ce893f172e1f0c0b28fb9127a2fec5658bcf1796011c03d808d0b7e3d4c0f981a30c4a08b419441a383d20adc0d1426f863e0adc45442119e261b820afcbfb16de14bc2e490b7175623ec0188210814b499c6ef406f97760e4a02aca5116ba04fa011c06f00aa057c011806f80de290c4c3879d014a2eec0058393150101be037920280a30284005805080df2c443ce893f172e2f3c1378fb91c9a17cc2f885b100dd09be17f8b1084db174c42a8d1c842f14c4299821684d70ebc0b18b0a842f017403d88af03c210c410b41af828a37340d741f18bda1a744598370804701542938117008a006c03e82ff019e0c0413b82b306aa3eec2f881f10b62008a134c9870725099e3ce893d17f62dbc47d808e84cb057487d42618d162992052c3a70149097e0ae8ac484bb12541a84259820641fa12bd0e523c22ada05dc7750176204a0dbca9112662a4a008c1b70296051c008425394b629546298a528427014c109424f8f0a0c642318c56849b3e1c086406f80460ca430b806e82fb0c44059817c80c32a4c548806114b108d62fa8234849319fc5484245983a0252121c47314ed09065488b5d18cd08fe82f8a76846b24fc4548945160624f40a6852d0a0e0bf2117c10f12f508a64d090b6844f1a8c119422187f644d41fb418d8b920632083c5d3020e2d6a0cac081032907ce18181f2842f07a45b44213827606e2108c0770e3d083e547868b14d1082e3ce81fd927a2dbc2f0907a83f7311408641f78266007c0d7c1af028e05fa0fac79d03cb24f45b7894a83bb1a8c0eb41db8796)) (q (ReplayFast.packedGroup 6 0x35c468f8a63031a0ea4051409780ea0574031879d1bbe24fc6b88bcb012e03dc05ec00100a6374c21180be812f0e5c04b40b18cd6025a053d2030d161da204bca530d16296a03ac00b012e1b0403180b103121e6c49f8945127a2e5c4488bfb017a268c5318a9f14e60e5c68f852f0df20c3403a85f1084a114c7a9857f081901d62d285a300f6029c03a40bd8016018c04b80b1031207f43cd40b18016000c105803c812f02c405080968163000c05080630d4602c4014c0010e46014c05e8dcd0e0203bc2ad90b911e6103c43c8028817b000439186090dc21b8c0d68f870fa20774014807f0456136443c40658f3a24f45b78064814b00043008e8880f3050c0e840658b422a043fd8a5480c7018c050803700c6002c050800300f2057402f40638002000c35085e1014a1e7449f893d12922de45cb8b6f10122f7c76680650dd602c430081151d122064031806b101a4b540a98bb3072e102c23e805881631e7449f8b971d9a1bac49e8b6f00ca252440485e100da000c6eb87230ede0bac71640a5800601e43ce893f127a2e5c5b7806507e200043ce893d16de2b2c00180790bc2025c096803d17ba02c204bc79d127a2dbc032893f172e01b400181a31a3d01961388a6280c71a8439182d50dfa02e410e8631090203ea028c79f127e24f44548acb17f6025a001c003001602843ce893f0b3e0142030d1bb00010146297806080231e6c49f859f172e0fc452c4003800201940018011154a298c2f08307159e28f46008aa90bea168454083c30666289a008c0630bc20194001801100a2029405e879b019a253c44c85a11a3e261c53e92b1054e1694183895f03663912052c0010c2a1b0460080a5047216845174051818200462f080650006004406b80010c2a180c37e8c011a1200343cd80c9128a260c4bb8ba1183100460328051000225fc2f080650006180c37e8c011a120044515800d14a624f45678361076a2dbc3bd877d06120c2c098871b0b9e0d2a06bc79d017b0f1449f893d129202f45cb8b6f1012347c2e6908302b60f5c15384dd1db502961e2893f129202f45cb88090b42347c4c380a481830f44032c001000601940608aa51346298c54085e1060e2b3c51e8c0115521e742fa8307072e24fc49e8fb1172e22444998acb1a3e0dac2958e370816071c15440c180ca030452e8a7b01ca2a84698879d0b62041c38a8717017a06145b540c181ca035c072806502260302072c03900ca000c4f380e380021bf430181ad0dc21f443c6808104022484914864081af2d64066cb6f15962fac3268d6d23b103063cd893d16de2514581893f12360194001861501820dec2e8870f0bea08ec84185d3193a361c167812f0b6216cc45f829309661b1a060d24514be266c06440658002000c0328aa514c62a5c2f0830725f62b3c51383c31479019600180630bc2019433e80c1088602e43ce893d16de420c97740c18002018c342811d136a2d7a032c0630bc201b400186150f3624f45b787cb0e1a03448ec80650191018e52e92af00c62a4204fca7713322502006c00d14da1a4451b40038006027c53140a7861e078204fca9f154a19fc3cd893f179617b420d839713462a5c04f80a68007000c54c879d25c6264c0608a5a81931e6c060c93f127a252405e8b9716de202468f9083014b0a9c021c4dd0735000e001899714ba4abc1cb879d2006377c49e8949017a010c5b78809048e0fd2047d22314aa16cc6bd808e800719fc3cd893d16de17b44a28b03127e2f2c5cb8205181e0294001828f017b0f147d840a58cfe1e6c49e8b6f0bda2514581893f17962e5c1028c0f1af60a3c2d78a58813f1e6c49f8945127a167c2d28b0316de2a444c78a9703de2a3a044c31d000101d62d185a500f604d44328274804716dc011406fa0e231a201bc59f006d016e3868940806f168453b40038ba60f643e64001800602840c58003006e000402d872b0f2603d40a7821508a21e7449e8bfb1596028417f834d077a1fac2db8dba80b7000c01b800b0f3a24fc5cb80a1011205d42d286f5045e028c17f805b0a6e167c0db405b85fe3a340f0852f0a0d01468ec87f2808b1a5c1268674806708ac6ba4023923605cc363401194ba08e4515400d8d0e1a145164003800602542cf8003012a065c0018095022e011403e800100461a5c300805300a2046406782ff06aa078c7518ab1001a2caa001c00300662a5a001c59f000600447ad40478e460702001c0030002008c34b860100f2014c03a801114a228f476a8a730d220e9c854806f013d00460008023000601d43ce893f127a2eec5cb8b6f045e04fc02380a48007000c7ad8003002216a452140118f3a2eec2d48268800700040118601141e014c066801114a200f41d38ddf0f3a1bac49f81ab0006003453140118002008c5078601019a014c03c879d127a2dbc02d801101d5016e3ce893d16de24fc02d800304e1028e2d1807a813f078c595407585aa2574751406f80f203aa011c023002a008c406905f0067291c4c7806f0f39008e000803300fa011408b802b004610fc04d40238056025408b80510232008c03980910ece3d42028c0031609008e01c8022808f16bc02840338002027c0198aa5152e268c5288a3d074e08e4343893f128a24f42d7859f0b5a2e5c5e78b0317f6014c56286eb008e) (ReplayFast.packedGroup 6 0x289c67781030a5e171c2e5805120660c24185802c8277057c552411f82ba03d602980030026047409d81f1035e04cc035838901de3762030c1c3025100ce02981d4803f0474029878c8027007c0508037000604740198061003e03b400980f512fa283c5c681348027007c05082e90066047c001811d00c20034009898f1466060453440138026007a000c17d00010226044819c802f005c0004161830e00020adc4330001055e0bd800082a7300400040d981b20002085c10b0001053e4b8800081bb03740004137826e0002096c12d0001024e04980008237046c00041458ea6000203fc07f0001050e22780008247048c0004115822a000209fc179000104a60448128827b48fc000413b8306000205fc0bf000104d65c18000816f02dc0004133a1d20002098d0d9000104be875800082572ec400040ef81de0002076c0ed0001049e19f8000824b0d1400041218682000208ec3110001044e1d98000821f0824000410584020002074c2030001034e1038000817307e4000409786ae000201dd0e523c2030c49f89450b42168c2d28bcb11522c0c5178a7914f629f46ff86d517c60c2c5f0840103d900ce00f80a1006e000400f800b02ba000c05083110066377c1c88e5b03c6167c0278a33066e2a4a019c00100060c4488480d2803f00040018311003e018401d80b9152e00cc3008697014a03042cf80e88067000401d80b914e6000c188801f00c2025c3cd8a3d134600ca05cc001003e000c1888061007602e400686010cfa029406081f501d102e605c8104821b000418886030462110427c4105800200ec0018311003e018408286010d2e3a2406080e980021bf45f883b3028a03a409b8fc8810302040004107820e149c47d410796de29ec5508527175645cc1a841058002007c0018799127a00e40ed808180ea0204689402f8dfa180c017406180020d5c103832700c103ee2d080df945e1a1c53d403b803e000c08f803b0c76000c00f803b023e1e7449e8b6f0b42090a062ca330d0e2a4201dc00100da00ec18880c50dfa180c03a81af002200bc04080df08fe05fa062c001062203ec3c386050c0e07fc0a480c51dfe05a489440fb80021ab440c8e8921d201ac0a280e9026e232207bd0e50b42168c4c38a2f14f229ec0e581d9024903c65b7868d1472451c083825c81d71a740c9409d945e1a3453c401f803e01262cf81f5152d00ce0248aa4803f00cc075818900da007c3cc893f127a2f2c5cb891b16de2b2c40680e5013a068c6c292d5015f02bc901401f8002000c01980eb0312014c3cc893f127a2f2c5b780bf08463d8c086801f0b6e06bc60d8dfc81d703ac54b880d0b3e029a075c1f500da00cc05380e50346377c047879d127e24f45e58b9712362dbc565920325aa02bc3468044815f17bc0b2800306ce432c6e9841b040a017405788bf10da0f2c60d88d709a609e438b827281cb439406b80e50b520732072c00300ea017a06bc799127e2f2c607893d16de25145818a2f14f229dc53d8dc5039616bc14740a78002014c70a40a3831a028a019c033014e167c54b40a7814e00cc05c80c98b3e083a05cc1e50f31029e0008033025a18ec2d080b880b32dbc5378d7b092a0162026c26114f100ce11b8033009a203404e80a7011205743cc8d43127e24f45e58acb07560ea490192d5079609e42f786d5083604a204ec00300ea029c02f4075800206bc064405f80021e6449e8b6f000606bc188808100ea048c74d8bb1077a2ed41f487cb020a066c386805e809b00041ab8003062211847ee839121d207c40ae8dde80670004096880d00021aec1ab804d024204b40018311013a02e4047815d053a00cc745828b2212197a047c001000606bc0648001000606bc1888081011e048c74d8bb1176a0fa4082819b0dba017e36f813b0dae017c0d340b9800204b411f409d80020224096823701721e6449f893d17962e5c565809d02ba480c2d985b125aa451c1e5827902521b5204ec001000606bc04e80c9850e13a430890e90dfe06d204ec001000606bc09683570622020403a8e9b17622ed41f48191020a066c09d809c817300040968a771d061e7a047c001000643a40f8800280eb00043cc893f172e000c1c890e903e23612032ca7b0cfe29e2031c0011a86327c656405f91fe0002022cf4d146500be37086e3038204cc09e802f237900463568d908007000c008804500c6011402f80a080c700043758166808b02e403280010022018c05c80030d2e1f7c03a808101921e746ef893f127a35c45bc8b9716de2b2c5ef866317d6306c38687170b6e011410a862f0752023a064c0010022018c05c80030d2e1f7c03a86eb0fb24a5c3ce893f127a22445b78acb0bc203244d18a6315522a040c283970de60c1c55c836d0b660336095911a819302040fd40c180da12bc07840b98172017c00080030022283c34b80a500c61bac08a806d01e102e60008053000600440318697014a01d4507806b01de156c21e879d127e2e5c03c8201026e447c75240b18a4e099a04bca3d0d2229ca03ac697014a1c8c16a8ea3017221e421789810ce9004603a815d00c602c404b80a100ea004204bc07500c6025c5c0815d17962e5c3e18d71072e296c2f78252812f01d40ae80630162025c03a815d0f3624fc49e85a517962e5c5b780830f86))) (q (q (ReplayFast.packedGroup 6 0x5c00280030266111402587870045005e0018005000e004c059803f014204740ab80b701de041400c8017039e02d200cc0a1023a0e1c1c4828b016a021400c404b800a000c09984450e0e20640ad80be806b002c003c00701ee016c3cd893f000e2a042d980050d9a012c5548013144e251c5e28ef31292202449e8bfb1596246c2d480551cba040c818909705b617547d783c711d623a43bd803506a6102c20382d10d8d001e0028061000d016e00380050096018400280130f36251c5e28ef30c922524404893d17f62b2c5b7869700c608cc6bd80690b66125402d4069802628641e58d9f18b2235c1a9877d0e1a085405640638026288c1e5810300aa1f2c1a982d104f501860098003023a1a5c017805f941e0294059813300d603bc090404b800a001c023c6010d2e054c37e806d008d001e3cd89491012251c5e2893f16f2001400980070a862e9c02f804b154a289c55486cd00aa08d2025c79b127e2de45d38543127a2fec5b78b970096041c3cd893d15962dbc1e58c5902061f2c0a6865506a5017e0038005000600e42d0808080b705540e2840b1bbe16c40a840558026000c08e81a5079203fc1fb8391018e055a025c0131442319c51140078f3624f45b780070062001c3cd893d17f62b2c4a28b03000a004c001802f00aa268c5528a27147a2aa4830821f02ee331402580e080ab00e43cd893d16de00140018c1b0b6e1724029801f13be18140ca403f80d2043c097403195020f2c958402f81a61abc0b081df17e203bc09a40078f3624f45fd8b6f127e2294002800302a6001c30186fd02a6004c53d8a8114323b1c2e8803100da29dc02d802e8063000c1b387f3229a41fc29785c90e1a03f47908138805b014c01c801f01b2008e0a2855a800f00e40864005800a02840098003023a002c0ae879f127e24f45e58b970b3e013c549813d0bde02cc11b811e800b008c0ae80050f32350c49f893d17962dbc0418165000e168c2d083a9150229f40c6807a800f008c0ae80051a861e6449f8b97179624f45658b6f12364b54057880c800b000c08e802302ba004c002879b127e2e5c3e18391016604840638947178a24f45b79101027a00b45544005804605740028649002608dc0038799127e24f46a18bcb172e2b2c5fd80830b4a168c1d4807b00622a7c513811f020200fa018cb6f031a057a003c053046e008c0ae879f127e2f2c5cb808300622a7c0038aa8806305743cf893f1796020c49e8b6f172e00b47f780079ba617bc26d8006805b30745494023800a192436080310f3224f40118031005a000a018c003000a182439187ab002600c40598075002602cc001811d0dc202a406e820d00fe12fc097403b8c12000c00986a1008e02cc03a4031804a00143608649007a08443cf4025800603d400e40238b42057c540400f828e1a848b4841d248e118c0a44005800a0284007800b004614bc01d4023800a002c0ae800f0026000c061893f172e1f0c1c88bcb181e251c5e2894516062e8448d80a10b4a168c8f0811d075202cc05b808b00c604840f18a1f146a2a6454d80c7213a0fb407f81c4800b003c01180e50046017c8f0815d001e004c001811d06ce150c018879f1bbe32b449f8945127a168c2d283910752078c0128bcb12362c0c5b7807b011a049431188ad018e018451e8aa5144e2aa40f3906104aa015412b8005015642b4218406180c20634550402380be47840ae800f0026008c3cf8d43075224fc4a2893d128e05945e58b0317f62f146078089150228f45528a2703922aa436685b120c2151c5a6808b21360712044c0230f3e24fc5e5805f25aa480c04486ef013d0226007879f127e2f2c607893d16de25145818bbb02ba350c1d491e125aa035c0758d048047000c02f91e102ba003c009811d00a61e7c49f893d16de02248f0815d15322a7c54d920900463662044c0b300c5017e02f808901ef004c3cc85a1127a28645408bfb04b1022602f80891019039607b863a8113017c00780e480bf000c360800f018624f400e805f027501d637f813e80c3173c147405f801e030c49f8bcb181e24f45b7894516062f2c2cf85a5151e28cc54b8d7b14060a3a00ec11d00a607c40d78133024649e405b400f803a003c02f80a123c208dc3cf893f127a2f2c5cb815d023e06fa02fc00b001f017c8f0815d003a08dc3cf893f127a2f2c5cb8b6f181e1f0c028800f02ca0c542d88205195a018455b405f803a08dc02f879f127e2f2c60785a1001f2a0453c800f14f5017e001801d005b01d402f880c803b0074050802d046e004c04491e10f3e24fc4a2893d0b4616945e58b9716062fec3e1811f143e2a6454d810116860ea47c08ed0823f16942d18625040a04a40e190108113002c00ec02d046e047c8f0879f127e24f45e58b9716de1f0c0b28051083608143128129037a039c00e40519532014454f401d80261e7c49f8bcb181e2e5c8f081cd0b5a001c50f83f9153d001e3e181650a86004c10280890c4a0074046812900ae22b400384710861047e360802d046e03d43cf893f127a168c2d28bcb172e2dbc09d8c0f0f86252c1d48a9f011a17b42978851127622a2018d1e1153e2a6c9048030803b1e6c49f801d0aa501466338a9a805b0574005811f02ba1b04009879b127e24f45e58b6f15962fec607813b1296) (ReplayFast.packedGroup 5 0x2643be86f9019a3c12001c07d0003003c10d800b000e003400080050cfa0294007860101821bac37e80188003004400680070c0220640018133001e002c0098000802300340058010801f00340058007000a19f40098003023a017a006c00b001a007c050400d80160014088800d02ba003c04e8ddf0f3a24fc49e816516f22e5c5b78bdf01e20ea454d82330161007e002859f151e1a34519400f801600340ae80050222000c08e8ddf0f3a0e4449e80b716de49e47f786a90d1a2102006c00b000a0034022868d2405003600580050312001c036803a8017001c002867d0026000c08e800b0c0202940698115005e054c5958707022604d4079800d01962222006c0030016001c08a86eb02a600bc00c400b800a003405080370192000c003800d001605743c980cb023a039c3c6814f1bbe0e44085855b02420494241824b06350036006801f001e05743ce8ddf127a16842d283a916de261c54080a314f9003e007801f80260034002808f02ba007c026879d1bbe251c2d885b307522f14779807b03a61e7449e8b6f000a01641e5868b0f96008c54d401f811e05740098007001a08dc324800508e21e746ef893f127a251c0b28bcb16de2b2c5e28ef3003e16c41d4805d00f6008448b8693004a2aa436685ef0a0e14b409480270c5100960098acb16de0f2c3e58bb3004a01bc1f58154804b288c011cd7b04c5007e00980070c9228645408a7d079608cc6bd8c5905ea2ecc03b830904490066009879d128e2f14779893d17f62dbc6ef880d25aa23740848d7b02060ea453b82c1212e0d42006c0490019003e00381f500790036012815d001e377c1c880070006014c012800d028e07ac002867d00260474036805702e212e4251850f1bd2197c0eb82f90515003e0298007000a19f4001811d00da377c1c8800d028e07ac0078557024204942ad848f04b61dd2007c053000e000c0a780ef003e003c07480b900d605240a081b8801f001c001814703d6001433e811d024e003c33782510175003608e8e9b02562ed40a54007803202840028007001a03ea003c0030032001c017821a8023001433e80130006180c08d86fd10320044099806b0166024a00cc019001a001406f85a9018900660038153001a1e7449e8b6f00624b5440685a90481003600380050cfa000c017800d0886031400b859f00a6156a00bc0ef028a2fc40a14007800a001c14e8064800f001c05080050b3e09240274007800e00143ce893f127a2e5c5b780510cfe265c5528aa11522306c11985ad228e09f2003c025000a1e74174893d0cfe2dbc4a58a9e800b001410d8006800b00d40018005005e)) (q (ReplayFast.packedGroup 4 0x404a859f000600145078697014a01ac00b80530ab610f4003807902d604da003c003008e001600080870002045c0dd8001010e000404a859f0002001c0368095000a026c08b801b0006029c0d1801d00ce01cc3478c1d12c2240405e40078002001408b8119078a0e5c036800303460662002c001012e045c001812d00da001409880cf072203e482686eb00e20242002c001025a02540018119000a257c5cb83f10b3e00a2002c001022e04641e28bdd0129000e00080870002062c0068005005a000400281170232001c0a9809b00061c340058ac68007000408c80030022001a001c001022e04641e2800500560024563896112be331c5cb8891000e000400183970c2a1b0430186fd02a6342404d8067031e1dec68f8f1706da056402140098002045c002870d001201b40684011800a00e40714005800a003e000818a800b0014006c001002900160008117000a06ec000801b01da029c04a803300ce06bc0b64005800200ac00a80050002026c08c8117012a0f145ee800b92c2221c06a40078002045c04880091d5100160008117012a006c00280010006010408c83c501b630dc8a5889d1132137437c85af110e2dbc045822302dd001600080030232045c04a859f078a0e5c00d812d00ce16b407c8bdd08b6235470685af12be) (ReplayFast.packedGroup 0 0x1002a000c00780a08007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h43 h44 h46 h56 h58 h59 h61 h62 h64 h91 h107 h112 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3331,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z4003,Z880,Z880⟩,(R u1 Z1644 1),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1041,Z4122,Z1041,Z1041⟩,Z1826,Z2650⟩,⟨⟨(R u43 Z481 43),Z3778,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z700 7),Z3912,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1466,(R u46 Z2280 46),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3384,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z913 27),Z4026,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1687,Z2560⟩,⟨⟨(R u1 Z370 1),Z3618,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4153,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1847,(R u120 Z2679 120)⟩,⟨⟨Z568,Z3811,Z568,Z568⟩,Z1277,(R u120 Z2049 120),(R Z2830 u56 56)⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,(R u62 Z1491 62),(R u62 (R u46 Z2335 46) 62),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3439,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z972 u28 28),Z4051,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1731,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z411 65),Z3683,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1113 7),Z1886,Z2700⟩,⟨⟨Z612,Z3860,Z612,Z612⟩,(R Z1318 u122 122),(R u121 Z2109 121),Z2850⟩,⟨⟨(R u1 Z798 1),Z3961,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1536 32),(R u43 Z2389 43),(R u62 (R u46 Z3178 46) 62)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3514,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z998,Z4087,Z998,Z998⟩,Z1773,(R Z2620 u59 59)⟩,⟨⟨Z451,Z3742,Z451,Z451⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u91 91) u96 96),(R u43 Z2188 43),(R u120 Z2900 120)⟩,⟨⟨Z840,Z3981,Z840,Z840⟩,Z1576,(R (R Z2433 u107 107) u112 112),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3339,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z889,Z4009,Z889,Z889⟩,(R u1 Z1655 1),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4135,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1830,Z2657⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨(R u7 Z706 7),Z3918,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),Z2313,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z4032,Z928,Z928⟩,Z1704,(R Z2566 u58 58)⟩,⟨⟨(R u1 Z379 1),Z3627,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4161,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1851,Z2683⟩,⟨⟨Z575,Z3821,Z575,Z575⟩,(R (R Z1293 u28 28) u58 58),(R u57 Z2070 57),(R u120 Z2836 120)⟩,⟨⟨(R u32 Z749 32),Z3941,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u62 (R u32 Z1496 32) 62),(R u62 (R u46 Z2341 46) 62),Z3086⟩⟩,⟨⟨⟨Z163,Z3462,Z163,Z163⟩,⟨(R Z977 u28 28),Z4056,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1742,Z2594⟩,⟨⟨Z424,Z3708,Z424,Z424⟩,(R u7 Z1122 7),Z1895,(R Z2722 u61 61)⟩,⟨⟨Z619,Z3864,Z619,Z619⟩,(R u27 Z1336 27),(R (R Z2141 u44 44) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R u1 Z806 1),Z3965,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 (R u27 Z1540 27) 32),(R u43 Z2394 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3521,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,(R Z4105 u112 112),Z1002,Z1002⟩,(R Z1794 u107 107),Z2632⟩,⟨⟨Z459,Z3750,Z459,Z459⟩,Z1158,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1449,(R (R (R u43 Z2195 43) u44 44) u59 59),(R u120 Z2904 120)⟩,⟨⟨Z854,Z3987,Z854,Z854⟩,(R (R Z1585 u91 91) u96 96),(R (R Z2460 u44 44) u64 64),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z4015,Z896,Z896⟩,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),(R Z4141 u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,Z2667⟩,⟨⟨Z527,Z3791,Z527,Z527⟩,(R u121 Z1249 121),(R u71 Z2003 71),Z2818⟩,⟨⟨(R u71 Z720 71),(R Z3924 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R (R Z2323 u110 110) u125 125),(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨(R Z948 u91 91),Z4039,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1715,Z2573⟩,⟨⟨Z391,Z3652,Z391,Z391⟩,(R u70 Z1095 70),Z1869,Z2687⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,Z1298,(R u57 (R u43 Z2078 43) 57),(R u120 Z2840 120)⟩,⟨⟨Z761,Z3945,Z761,Z761⟩,Z1512,(R u62 (R u46 Z2346 46) 62),Z3096⟩⟩,⟨⟨⟨Z189,Z3491,Z189,Z189⟩,⟨Z982,Z4062,Z982,Z982⟩,Z1746,Z2607⟩,⟨⟨Z434,Z3716,Z434,Z434⟩,(R u7 Z1129 7),Z1905,Z2729⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2158,(R u120 Z2892 120)⟩,⟨⟨(R u65 Z824 65),Z3969,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1545 27),(R u43 Z2399 43),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3546,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1022,Z4110,Z1022,Z1022⟩,Z1799,Z2641⟩,⟨⟨Z468,Z3758,Z468,Z468⟩,(R Z1186 u56 56),(R u7 Z1968 7),Z2760⟩,⟨⟨(R u70 Z676 70),Z3902,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1453 u61 61),Z2265,(R u120 Z2908 120)⟩,⟨⟨Z863,Z3993,Z863,Z863⟩,(R u32 Z1595 32),(R u57 Z2496 57),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3376,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4021,Z902,Z902⟩,(R u65 Z1681 65),Z2548⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3614,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4147,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1841,Z2675⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3801,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1261 121),Z2016,Z2823⟩,⟨⟨(R u71 Z727 71),Z3928,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R Z2328 u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3433,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z952,Z4043,Z952,Z952⟩,Z1724,Z2580⟩,⟨⟨(R u65 Z403 65),Z3660,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1102 70),Z1880,(R u120 Z2691 120)⟩,⟨⟨(R Z601 u5 5),Z3841,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1306,(R u121 Z2096 121),Z2845⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3952,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R Z1531 u96 96) u126 126),(R u43 Z2383 43),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3508,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z987,(R Z4082 u112 112),Z987,Z987⟩,Z1752,(R Z2616 u59 59)⟩,⟨⟨Z446,Z3722,Z446,Z446⟩,(R u71 Z1144 71),(R u46 (R u6 Z1920 6) 46),Z2738⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3879,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1416,(R Z2167 u122 122),(R u120 Z2896 120)⟩,⟨⟨(R u65 Z832 65),Z3977,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1550,Z2424,Z3247⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,(R Z1821 u44 44),Z2645⟩,⟨⟨Z474,Z3771,Z474,Z474⟩,(R u120 Z1202 120),(R u7 Z1976 7),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,(R (R Z2272 u107 107) u112 112),(R u57 Z2926 57)⟩,⟨⟨Z873,(R Z3999 u112 112),Z873,Z873⟩,(R (R u32 Z1611 32) u64 64),(R u57 Z2503 57),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3333,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4004,Z882,Z882⟩,(R u1 Z1647 1),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1043,(R Z4132 u112 112),Z1043,Z1043⟩,Z1827,Z2651⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3780,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 Z1225 57),(R u71 Z1991 71),Z2785⟩,⟨⟨(R u7 Z701 7),Z3915,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R u46 Z2283 46),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3385,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z4027,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1693,(R Z2562 u58 58)⟩,⟨⟨(R u1 Z373 1),Z3619,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1848,(R u120 Z2680 120)⟩,⟨⟨Z569,Z3816,Z569,Z569⟩,Z1286,(R Z2059 u112 112),(R u120 Z2833 120)⟩,⟨⟨Z739,Z3937,Z739,Z739⟩,(R u32 Z1492 32),(R u62 (R u46 Z2337 46) 62),Z3083⟩⟩,⟨⟨⟨Z141,Z3441,Z141,Z141⟩,⟨(R Z973 u28 28),Z4052,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1733,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z412 65),Z3690,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1116 7),Z1889,Z2704⟩,⟨⟨Z613,Z3861,Z613,Z613⟩,(R Z1319 u122 122),Z2117,Z2858⟩,⟨⟨(R u1 Z800 1),Z3962,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1537 32),Z2390,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3515,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z999,Z4089,Z999,Z999⟩,Z1775,Z2624⟩,⟨⟨Z453,Z3743,Z453,Z453⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R Z2748 u125 125)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3884,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R (R Z1424 u91 91) u96 96),(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2901 120)⟩,⟨⟨Z845,Z3982,Z845,Z845⟩,(R (R Z1581 u91 91) u96 96),(R u46 Z2437 46),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z4010,Z892,Z892⟩,(R u1 Z1656 1),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3578,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,Z2661⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3786,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z1999 71),(R Z2804 u126 126)⟩,⟨⟨Z709,Z3921,Z709,Z709⟩,(R Z1478 u125 125),Z2315,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3405,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4034,Z931,Z931⟩,Z1705,(R Z2567 u58 58)⟩,⟨⟨(R u1 Z382 1),Z3629,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,(R u120 Z2684 120)⟩,⟨⟨Z576,Z3823,Z576,Z576⟩,(R (R Z1295 u28 28) u58 58),(R u57 Z2072 57),(R u120 Z2837 120)⟩,⟨⟨(R u32 Z751 32),Z3942,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u62 (R u32 Z1497 32) 62),(R u46 Z2342 46),Z3087⟩⟩,⟨⟨⟨Z164,Z3469,Z164,Z164⟩,⟨Z979,Z4057,Z979,Z979⟩,Z1743,Z2600⟩,⟨⟨Z425,Z3710,Z425,Z425⟩,(R u7 Z1124 7),(R Z1900 u69 69),(R Z2724 u61 61)⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,(R u27 Z1339 27),Z2145,(R u120 Z2889 120)⟩,⟨⟨(R u1 Z809 1),Z3966,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 (R u27 Z1541 27) 32),(R u43 Z2395 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3522,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,(R Z1796 u107 107),Z2633⟩,⟨⟨Z460,Z3753,Z460,Z460⟩,Z1163,(R Z1952 u110 110),Z2753⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R (R u43 Z2196 43) u59 59),(R u120 Z2905 120)⟩,⟨⟨Z856,Z3988,Z856,Z856⟩,(R Z1586 u91 91),Z2488,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4016,Z897,Z897⟩,(R u65 Z1675 65),Z2537⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,(R Z4142 u112 112),Z1057,Z1057⟩,Z1838,(R Z2670 u56 56)⟩,⟨⟨Z528,Z3792,Z528,Z528⟩,(R u121 Z1251 121),(R u71 Z2004 71),Z2819⟩,⟨⟨(R u71 Z721 71),Z3925,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1482 32),(R (R Z2325 u110 110) u125 125),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z949 u91 91),(R Z4040 u112 112),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1720,Z2574⟩,⟨⟨(R u65 Z396 65),Z3653,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),(R Z1874 u5 5),Z2688⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,Z1300,(R u57 (R u43 Z2080 43) 57),(R u120 Z2841 120)⟩,⟨⟨Z766,Z3946,Z766,Z766⟩,Z1513,(R u62 (R u46 Z2348 46) 62),Z3097⟩⟩,⟨⟨⟨Z190,Z3495,Z190,Z190⟩,⟨Z983,Z4078,Z983,Z983⟩,(R u43 Z1748 43),Z2610⟩,⟨⟨Z437,Z3718,Z437,Z437⟩,(R u7 Z1130 7),(R u6 Z1912 6),Z2730⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R (R Z2164 u110 110) u122 122),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z826 65),Z3970,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1546 27),(R u43 Z2401 43),Z3243⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3547,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1025 u5 5),Z4112,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1811,Z2642⟩,⟨⟨Z469,Z3760,Z469,Z469⟩,Z1190,(R u7 Z1971 7),(R u62 Z2761 62)⟩,⟨⟨(R Z682 u110 110),Z3903,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1454 u61 61),Z2269,(R u120 Z2909 120)⟩,⟨⟨Z866,Z3994,Z866,Z866⟩,(R u32 (R Z1608 u28 28) 32),(R u57 Z2497 57),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3378,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z903 27),Z4023,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1682 65),Z2551⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4148,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1842,Z2676⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3803,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1263 u91 91),(R Z2034 u56 56),Z2824⟩,⟨⟨(R u71 Z729 71),Z3929,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R u46 Z2330 46),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3434,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z954,Z4045,Z954,Z954⟩,Z1725,Z2583⟩,⟨⟨(R u65 Z405 65),Z3661,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1881,(R u120 Z2692 120)⟩,⟨⟨(R Z602 u5 5),Z3854,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1307,(R u121 Z2098 121),Z2846⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3956,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R Z1533 u96 96) u126 126),Z2385,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3509,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z988,Z4083,Z988,Z988⟩,(R u43 Z1754 43),Z2617⟩,⟨⟨Z447,Z3724,Z447,Z447⟩,(R u71 Z1146 71),(R u46 (R u6 Z1923 6) 46),Z2739⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,(R (R Z2168 u110 110) u122 122),(R u120 Z2897 120)⟩,⟨⟨(R u65 Z834 65),Z3978,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1552 27),(R (R Z2429 u107 107) u112 112),Z3254⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1035,Z4117,Z1035,Z1035⟩,(R Z1823 u44 44),Z2646⟩,⟨⟨(R u27 Z477 27),Z3774,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1210 u96 96),(R u7 Z1977 7),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1460,(R (R Z2274 u107 107) u112 112),(R u57 Z2927 57)⟩,⟨⟨Z875,(R Z4000 u112 112),Z875,Z875⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u57 Z2505 57),Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3335,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,Z4005,Z884,Z884⟩,(R u1 Z1649 1),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,Z1828,Z2655⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3782,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1226 57),(R u71 Z1993 71),Z2786⟩,⟨⟨(R u7 Z703 7),Z3916,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1471,Z2289,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3386,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z4029,Z921,Z921⟩,Z1696,(R Z2563 u58 58)⟩,⟨⟨(R u1 Z376 1),Z3620,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4157,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1849,Z2681⟩,⟨⟨Z573,Z3817,Z573,Z573⟩,(R (R Z1291 u28 28) u58 58),Z2064,(R u120 Z2834 120)⟩,⟨⟨(R u32 Z745 32),Z3938,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1493 32),(R u62 (R u46 Z2339 46) 62),Z3084⟩⟩,⟨⟨⟨Z161,Z3443,Z161,Z161⟩,⟨(R Z975 u28 28),Z4054,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1736,(R Z2592 u122 122)⟩,⟨⟨Z417,Z3696,Z417,Z417⟩,(R u7 Z1118 7),Z1890,Z2707⟩,⟨⟨Z616,Z3862,Z616,Z616⟩,(R Z1320 u122 122),(R u46 Z2122 46),(R u120 Z2886 120)⟩,⟨⟨(R u1 Z802 1),(R Z3963 u112 112),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1538 32),Z2392,Z3211⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3517,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1000,Z4102,Z1000,Z1000⟩,Z1778,Z2625⟩,⟨⟨Z454,Z3746,Z454,Z454⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R Z2750 u125 125)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3885,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R (R Z1426 u91 91) u96 96),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2902 120)⟩,⟨⟨Z847,Z3983,Z847,Z847⟩,(R (R Z1582 u91 91) u96 96),(R u46 Z2439 46),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4013,Z894,Z894⟩,Z1661,(R u121 Z2529 121)⟩,⟨⟨Z315,Z3579,Z315,Z315⟩,⟨(R Z1054 u69 69),Z4139,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1834,Z2662⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3787,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u57 Z1234 57),(R u71 Z2000 71),Z2806⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),Z2317,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3408,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z4036,Z937,Z937⟩,Z1707,Z2568⟩,⟨⟨(R u1 Z383 1),Z3635,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1091 70),Z1860,(R u120 Z2685 120)⟩,⟨⟨Z577,Z3824,Z577,Z577⟩,Z1296,(R u57 Z2074 57),(R u120 Z2838 120)⟩,⟨⟨(R u32 Z755 32),Z3943,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u62 Z1499 62),(R u62 (R u46 Z2343 46) 62),Z3088⟩⟩,⟨⟨⟨Z187,Z3472,Z187,Z187⟩,⟨Z980,Z4058,Z980,Z980⟩,Z1744,Z2601⟩,⟨⟨Z431,Z3712,Z431,Z431⟩,(R u7 Z1126 7),(R Z1901 u69 69),(R Z2725 u61 61)⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),Z2147,(R u120 Z2890 120)⟩,⟨⟨(R u1 Z811 1),Z3967,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1543 32),Z2396,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4107,Z1004,Z1004⟩,(R Z1797 u107 107),Z2639⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,(R u32 Z1168 32),Z1958,(R u62 Z2758 62)⟩,⟨⟨(R u70 Z670 70),Z3900,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),Z2263,(R u120 Z2906 120)⟩,⟨⟨Z858,Z3991,Z858,Z858⟩,(R u32 Z1589 32),(R u57 Z2490 57),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3373,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4018,Z898,Z898⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3596,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4144 u112 112),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1839,(R Z2673 u56 56)⟩,⟨⟨(R Z548 u28 28),Z3794,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u121 Z1252 121),Z2005,Z2820⟩,⟨⟨(R u71 Z723 71),Z3926,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1483 32),(R (R Z2326 u110 110) u125 125),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z950 u91 91),Z4041,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1721,Z2577⟩,⟨⟨(R u65 Z399 65),Z3654,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1099 70),(R Z1875 u5 5),Z2689⟩,⟨⟨Z590,Z3837,Z590,Z590⟩,Z1301,(R u57 Z2081 57),Z2843⟩,⟨⟨(R Z787 u112 112),Z3948,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1529 u96 96) u126 126),(R u46 Z2351 46),Z3098⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3498,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z985,Z4079,Z985,Z985⟩,Z1749,Z2613⟩,⟨⟨Z440,Z3719,Z440,Z440⟩,(R u71 Z1139 71),(R u46 (R u6 Z1914 6) 46),Z2732⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1348 27) u59 59),(R Z2165 u110 110),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z828 65),Z3973,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1547 27),Z2406,Z3244⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3550,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1027 u5 5),Z4114,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1812,Z2643⟩,⟨⟨Z471,Z3762,Z471,Z471⟩,(R u120 Z1193 120),(R u7 Z1973 7),(R u62 Z2762 62)⟩,⟨⟨Z686,Z3904,Z686,Z686⟩,Z1456,(R (R Z2270 u107 107) u112 112),(R u120 Z2910 120)⟩,⟨⟨Z868,Z3997,Z868,Z868⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u57 Z2499 57),Z3319⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3380,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,(R Z4024 u112 112),Z905,Z905⟩,(R u65 Z1684 65),Z2554⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4150,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1843,Z2677⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3805,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1269,(R u120 Z2040 120),(R Z2828 u56 56)⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1488 62),(R u46 Z2331 46),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3436,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z955,Z4047,Z955,Z955⟩,Z1727,Z2586⟩,⟨⟨(R u65 Z408 65),Z3663,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,Z1883,Z2693⟩,⟨⟨Z609,Z3858,Z609,Z609⟩,Z1312,(R u121 Z2100 121),Z2847⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,Z1534,(R u43 Z2387 43),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3510,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z4084,Z992,Z992⟩,(R u43 Z1760 43),(R Z2618 u59 59)⟩,⟨⟨Z448,Z3735,Z448,Z448⟩,(R u71 Z1148 71),(R u46 (R u6 Z1925 6) 46),Z2742⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R (R Z2169 u110 110) u122 122),(R u120 Z2898 120)⟩,⟨⟨(R u65 Z835 65),Z3979,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1553 27),(R (R Z2430 u107 107) u112 112),Z3255⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,(R Z1824 u44 44),Z2647⟩,⟨⟨(R u43 Z478 43),Z3775,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1216,(R u7 Z1978 7),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z695 7),Z3908,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,Z2276,(R u57 Z2928 57)⟩,⟨⟨Z876,Z4001,Z876,Z876⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2506 57),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3337,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z886,Z4006,Z886,Z886⟩,(R u1 Z1653 1),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4134,Z1048,Z1048⟩,Z1829,Z2656⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3783,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u7 Z704 7),Z3917,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),(R Z2302 u61 61),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3388,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z4031,Z925,Z925⟩,Z1701,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z377 1),Z3621,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4159,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1850,Z2682⟩,⟨⟨Z574,Z3818,Z574,Z574⟩,(R (R Z1292 u28 28) u58 58),(R u57 (R u43 Z2067 43) 57),(R u120 Z2835 120)⟩,⟨⟨Z746,Z3940,Z746,Z746⟩,(R u62 (R u32 Z1494 32) 62),(R u46 Z2340 46),Z3085⟩⟩,⟨⟨⟨Z162,Z3446,Z162,Z162⟩,⟨(R Z976 u28 28),(R Z4055 u112 112),(R Z976 u28 28),(R Z976 u28 28)⟩,Z1741,(R Z2593 u122 122)⟩,⟨⟨Z421,Z3707,Z421,Z421⟩,(R u7 Z1120 7),Z1892,(R Z2721 u61 61)⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,(R Z1321 u122 122),(R u46 Z2135 46),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z804 1),(R Z3964 u112 112),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1539 27) 32),(R u43 Z2393 43),Z3231⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3519,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4104,Z1001,Z1001⟩,Z1784,Z2630⟩,⟨⟨Z457,Z3749,Z457,Z457⟩,(R u71 Z1156 71),(R u70 Z1947 70),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1428,(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2903 120)⟩,⟨⟨Z849,Z3984,Z849,Z849⟩,(R (R Z1583 u91 91) u96 96),(R u46 Z2450 46),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z4014,Z895,Z895⟩,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4140 u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1836,Z2663⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3789,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u57 Z1235 57),(R u71 Z2002 71),Z2817⟩,⟨⟨(R u71 Z717 71),(R Z3923 u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),Z2320,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u91 91),Z4037,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1710,Z2570⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),Z1866,(R u120 Z2686 120)⟩,⟨⟨Z578,Z3830,Z578,Z578⟩,Z1297,(R u57 (R u43 Z2076 43) 57),(R u120 Z2839 120)⟩,⟨⟨(R u32 Z758 32),Z3944,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u62 Z1500 62),(R u62 (R u46 Z2345 46) 62),Z3095⟩⟩,⟨⟨⟨Z188,Z3488,Z188,Z188⟩,⟨Z981,Z4060,Z981,Z981⟩,Z1745,Z2604⟩,⟨⟨Z433,Z3713,Z433,Z433⟩,(R u7 Z1127 7),(R Z1902 u69 69),(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),Z2152,(R u120 Z2891 120)⟩,⟨⟨(R u65 Z821 65),Z3968,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1544 32),Z2398,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1019,Z4108,Z1019,Z1019⟩,(R Z1798 u107 107),Z2640⟩,⟨⟨Z466,Z3757,Z466,Z466⟩,(R u32 Z1174 32),(R u7 Z1965 7),Z2759⟩,⟨⟨(R u70 Z673 70),Z3901,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),Z2264,(R u120 Z2907 120)⟩,⟨⟨Z860,Z3992,Z860,Z860⟩,(R u32 Z1590 32),(R u57 Z2493 57),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3375,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),Z4020,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1679 65),Z2545⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3613,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4146 u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1840,(R u120 Z2674 120)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3800,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1260 121),Z2011,Z2821⟩,⟨⟨(R u71 Z726 71),Z3927,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 (R u32 Z1485 32) 62),(R (R Z2327 u110 110) u125 125),Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3432,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z4042,Z951,Z951⟩,Z1722,Z2579⟩,⟨⟨(R u65 Z402 65),Z3656,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1100 70),(R Z1876 u5 5),(R u120 Z2690 120)⟩,⟨⟨Z599,Z3839,Z599,Z599⟩,Z1303,(R u57 Z2083 57),Z2844⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3951,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R Z1530 u96 96) u126 126),Z2382,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3505,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4081,Z986,Z986⟩,(R u43 Z1751 43),(R Z2615 u59 59)⟩,⟨⟨Z443,Z3721,Z443,Z443⟩,(R u71 Z1142 71),(R u6 Z1915 6),Z2736⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R (R Z2166 u110 110) u122 122),(R u120 Z2895 120)⟩,⟨⟨(R u65 Z830 65),Z3974,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2422,Z3245⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1032,(R Z4115 u112 112),Z1032,Z1032⟩,(R Z1820 u44 44),Z2644⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,(R u120 Z1196 120),(R u7 Z1974 7),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z688 7),Z3905,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,(R (R Z2271 u107 107) u112 112),(R u120 Z2911 120)⟩,⟨⟨Z872,Z3998,Z872,Z872⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u57 Z2502 57),Z3320⟩⟩⟩,⟨⟨⟨⟨Z35,Z3382,Z35,Z35⟩,⟨(R u27 Z907 27),Z4025,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1685 65),Z2557⟩,⟨⟨Z368,Z3617,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4152,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1846,(R u120 Z2678 120)⟩,⟨⟨Z567,Z3806,Z567,Z567⟩,Z1274,(R u120 Z2043 120),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 Z1490 62),(R u62 (R u46 Z2332 46) 62),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3437,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z957,Z4049,Z957,Z957⟩,Z1730,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z409 65),Z3670,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1110,Z1884,Z2697⟩,⟨⟨Z610,Z3859,Z610,Z610⟩,(R Z1317 u122 122),(R u121 Z2107 121),Z2849⟩,⟨⟨(R u1 Z795 1),Z3958,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 (R u27 Z1535 27) 32),(R u43 Z2388 43),(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3512,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z993,Z4085,Z993,Z993⟩,(R u43 Z1763 43),(R Z2619 u59 59)⟩,⟨⟨Z450,Z3737,Z450,Z450⟩,(R u71 Z1150 71),(R u70 Z1935 70),Z2745⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3882,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R Z1422 u91 91) u96 96),(R u43 Z2185 43),(R u120 Z2899 120)⟩,⟨⟨(R u65 Z837 65),Z3980,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1575,(R (R Z2431 u107 107) u112 112),Z3256⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1039,Z4120,Z1039,Z1039⟩,(R Z1825 u44 44),Z2649⟩,⟨⟨(R u27 Z480 27),Z3776,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1220 27) 57),Z1979,(R u120 Z2782 120)⟩,⟨⟨(R u7 Z697 7),Z3911,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1465,(R u46 Z2278 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z878,Z4002,Z878,Z878⟩,Z1640,Z2511,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
