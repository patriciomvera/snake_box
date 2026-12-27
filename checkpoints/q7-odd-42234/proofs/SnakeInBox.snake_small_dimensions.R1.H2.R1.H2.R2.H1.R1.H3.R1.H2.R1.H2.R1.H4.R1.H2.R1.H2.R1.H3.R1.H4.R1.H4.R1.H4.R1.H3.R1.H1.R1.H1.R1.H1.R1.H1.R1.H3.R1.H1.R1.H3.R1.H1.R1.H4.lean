import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1007667) (lf 155653) (lf 155653)) (node (lf 8265006124671490523280) (lf 16644186232) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11658900734477227950108) (lf 15101272279)) (node (node (lf 1302663) (lf 141304224751809) (lf 1302663) (lf 1302663)) (node (lf 128105521160359) (lf 128657088397396) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933327044768) (lf 123709890977949)) (node (node (lf 47830433718291) (lf 3244337) (lf 47830433718291) (lf 47830433718291)) (lf 16040452263) (lf 1044953874766020744) (lf 53332689952801)) (node (node (lf 981871590655615122) (lf 15436128358) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 15101206733) (lf 15638257833))) (node (node (node (lf 73733) (lf 1153058409375531192) (lf 73733) (lf 73733)) (node (lf 1351717) (lf 138548666662936) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 9150593986187843240088)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 10994736881380318609451) (lf 139652607492186) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14161633475) (lf 9298167940976811278492)) (node (node (lf 18143619768341) (lf 3227975) (lf 18143619768341) (lf 18143619768341)) (lf 434227) (lf 981897982156300482) (lf 141302345474257)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 106115288604825) (lf 14698602707) (lf 15973834922))) (node (node (node (lf 1630343) (lf 141304224522429) (lf 1630343) (lf 1630343)) (node (lf 6641602578041397330052) (lf 116560312827956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732696719070832476190) (lf 122610245066955)) (node (node (lf 14161207443) (lf 3244303) (lf 14161207443) (lf 14161207443)) (lf 3020251173) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 101715094462601) (lf 3309923) (lf 101715094462601) (lf 101715094462601)) (lf 33538661834773) (lf 14027432133) (lf 13060772241828601151522)) (node (node (lf 6375596059) (lf 15436144742) (lf 6375596059) (lf 6375596059)) (lf 34638576115739) (lf 121510330785941) (lf 7449960495))) (node (node (node (lf 1417373) (lf 141304358887647) (lf 1417373) (lf 1417373)) (node (lf 1035920284480454790) (lf 136351925076026) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197744829) (lf 51133398294557)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (lf 7449485359) (lf 14564253893) (lf 122610245099727)) (node (node (lf 32437673615379) (lf 11275378728) (lf 32437673615379) (lf 32437673615379)) (lf 846777897163571364) (lf 14966989007) (lf 495453140528185382)) (node (node (lf 1318945) (lf 12483436602) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 51682885648406) (lf 140203773485263)))) (node (node (node (node (lf 286739) (lf 67076786634802) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 17046839422) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 14564384921)) (node (node (lf 1695903) (lf 1157564759124410560) (lf 1695903) (lf 1695903)) (node (lf 128105521225897) (lf 119861129461846) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 5838659603) (lf 3211583) (lf 5838659603) (lf 5838659603)) (lf 3288719401) (lf 12175256455500821782594) (lf 53332622835744)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 6107603027) (lf 2040041))) (node (node (node (lf 1122437) (lf 8389615675) (lf 1122437) (lf 1122437)) (node (lf 29140078370853) (lf 12886278184) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697948) (lf 4501428942933745877066)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 138553498501216) (lf 102815948431523) (lf 102815948431523)) (lf 1459208065340948484) (lf 53332690034775)) (node (node (lf 18143619751945) (lf 3342667) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 1679437) (lf 141302345375905)) (node (node (lf 14832378013) (lf 12483354682) (lf 14832378013) (lf 14832378013)) (lf 864792845361676440) (lf 14698569875) (lf 1024107))) (node (node (node (lf 11342651529) (lf 140754468700348) (lf 11342651529) (lf 11342651529)) (node (lf 3154452519) (lf 126455917625396) (lf 3154452519) (lf 3154452519)) (lf 140200686117039) (lf 999920078253867210)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 13893165251) (lf 105784551419033653416149022)) (node (node (lf 101715631349909) (lf 3187075) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986916) (lf 1695823) (lf 15570862244)) (node (node (lf 3468267126628559306774) (lf 16644104312) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 4501284810151336165402) (lf 121510330671253) (lf 8523735119))) (node (node (node (lf 253969) (lf 140754603065566) (lf 253969) (lf 253969)) (node (lf 22542605918217) (lf 14362869846) (lf 22542605918217) (lf 22542605918217)) (lf 141300197744817) (lf 68725987057749)) (node (node (lf 117110136283283) (lf 3195173) (lf 117110136283283) (lf 117110136283283)) (lf 4228243495) (lf 14564253833) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 12483338298) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163456660) (lf 16040714443) (lf 130857454854310)) (node (node (lf 10625756950164884652048) (lf 14228267092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 846779546229620890) (lf 122610110881991) (lf 1144045712696983758)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 3615787041520735256611) (lf 12886147096) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100906021045) (lf 123709622493337)) (node (node (lf 139273) (lf 1157563659344150720) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 136353804124246) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570617411) (lf 123709890928797)) (node (node (lf 118207768879251) (lf 3350935) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783085) (lf 129206509478091) (lf 141302345490653)) (node (node (lf 2214830101) (lf 17046741118) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 5839151171) (lf 1925227))) (node (node (node (lf 1105927) (lf 8255266907) (lf 1105927) (lf 1105927)) (node (lf 11342749859) (lf 123156577386536) (lf 11342749859) (lf 11342749859)) (lf 1564735) (lf 4501419935184131276826)) (node (node (lf 5570256915) (lf 3178765) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 138553901154406) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 252219172996694024) (lf 3277149) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840787) (lf 6241787981) (lf 9445746397716005126304)) (node (node (lf 8117414157133615939732) (lf 14228185172) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116998273120665752) (lf 51132995624981) (lf 8389484589))) (node (node (node (lf 630801) (lf 69827243663423) (lf 630801) (lf 630801)) (node (lf 6912532515) (lf 139650057355316) (lf 6912532515) (lf 6912532515)) (lf 864796144299262110) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 3211543) (lf 46732801122323) (lf 46732801122323)) (lf 11611234469) (lf 15503843527) (lf 123710025195727)) (node (node (lf 7969714099905612644488) (lf 1089543) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524872212) (lf 5302214727) (lf 1892455)) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 990909030104334484) (lf 61030076833839))) (node (node (node (lf 647175) (lf 140203706269886) (lf 647175) (lf 647175)) (node (lf 3837174991453258285064) (lf 15705047146) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197728433) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 3309863) (lf 117110136348821) (lf 117110136348821)) (lf 11879702699) (lf 15638143173) (lf 8265145767599913156766)) (node (node (lf 102814874558611) (lf 14228168788) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 8781650092566125297862) (lf 130857387475110)) (node (node (lf 123705863954585) (lf 14630920282) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504349) (lf 999917878962176150) (lf 1144045712428351662)))) (node (node (node (node (lf 1597587) (lf 140754200363192) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (lf 106115557138589) (lf 16711950553)) (node (node (lf 1187977) (lf 3219847) (lf 1187977) (lf 1187977)) (node (lf 32438613270563) (lf 126458467762266) (lf 32438613270563) (lf 32438613270563)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 963853893275631750) (lf 3260741) (lf 963853893275631750) (lf 963853893275631750)) (lf 864788446912544912) (lf 120410416439491) (lf 141302345490641)) (node (node (lf 6241361941) (lf 1187975) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 14430150867) (lf 61030076801067))) (node (node (node (lf 581639) (lf 8389615677) (lf 581639) (lf 581639)) (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 122610379350171)) (node (node (lf 12013707411) (lf 3293453) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 139653681234026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1679557) (lf 69825498701855)) (node (node (lf 101715094462613) (lf 3318163) (lf 101715094462613) (lf 101715094462613)) (lf 12550824099) (lf 761933) (lf 6913024067)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 34638710399003) (lf 414377900465750036) (lf 1957999))) (node (node (node (lf 9887797121271134814212) (lf 69827176546366) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287591070) (lf 68725987057755)) (node (node (lf 46732801187861) (lf 3195163) (lf 46732801187861) (lf 46732801187861)) (lf 12684992677) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 7969822190145161560200) (lf 1187973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 99517816152213) (lf 7449731143) (lf 61029808136231)) (node (node (lf 12819095703) (lf 11275477032) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 52232641470487) (lf 69826438291503))) (node (node (node (lf 9961593105864873607174) (lf 141304358969569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 117661971955796) (lf 101716168335525) (lf 101716168335525)) (lf 7121298999747529801888) (lf 105181121531399715726917660)) (node (node (lf 7822230220957683957892) (lf 3260715) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11745452199) (lf 1044953874766020804) (lf 9371950412022486253726)) (node (node (lf 120407194820755) (lf 14630821978) (lf 120407194820755) (lf 120407194820755)) (lf 30789681332246) (lf 6510223437) (lf 66527500754985)) (node (node (lf 123708011454621) (lf 15436226662) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 123709622509781) (lf 663601))))) (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 16912449553) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 136904298930391)) (node (node (lf 1433735) (lf 141304224555201) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 136353669906516) (lf 97318121808009) (lf 97318121808009)) (lf 9445602263833815416992) (lf 121510733455565)) (node (node (lf 2080579607) (lf 3309873) (lf 2080579607) (lf 2080579607)) (lf 16040583343) (lf 1044953874766004360) (lf 53332622934096)) (node (node (lf 981886983952629915) (lf 15704342533) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639449) (lf 1008921229322190992) (lf 16712016103))) (node (node (node (lf 172037) (lf 8523849851) (lf 172037) (lf 172037)) (node (lf 24741763391523) (lf 139648178307096) (lf 24741763391523) (lf 24741763391523)) (lf 139100905971869) (lf 1794139)) (node (node (lf 1543675923) (lf 3293443) (lf 1543675923) (lf 1543675923)) (node (lf 10994736881380184383522) (lf 126458870415456) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 945866985711370435) (lf 9298154428528259072156)) (node (node (lf 13745439023113) (lf 3342663) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 1053955576194228418) (lf 141302345474209)) (node (node (lf 14832345243) (lf 12080021511) (lf 14832345243) (lf 14832345243)) (lf 136902151184553) (lf 14430134467) (lf 130857655943338))) (node (node (node (lf 1122313) (lf 17181941980) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 122610245066907)) (node (node (lf 12013756563) (lf 3260687) (lf 12013756563) (lf 12013756563)) (lf 4094009387) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 119307280507017) (lf 3309933) (lf 119307280507017) (lf 119307280507017)) (lf 33538930286613) (lf 14832771277) (lf 15637979301)) (node (node (lf 4228112407) (lf 15704342535) (lf 4228112407) (lf 4228112407)) (lf 67624193450027) (lf 117112149942421) (lf 8523735143))) (node (node (node (lf 1679517) (lf 141304358887615) (lf 1679517) (lf 1679517)) (node (lf 1035923583082487942) (lf 138550948364346) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691389089) (lf 68725718605901)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (lf 3154468903) (lf 15637995717) (lf 140202699612375)) (node (node (lf 50029859659795) (lf 12080021509) (lf 50029859659795) (lf 50029859659795)) (lf 846777897163571348) (lf 16040730831) (lf 131407277777095)) (node (node (lf 53328528793625) (lf 1572881) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221098) (lf 47834259308566) (lf 140203773485231)))) (node (node (node (node (lf 548883) (lf 1728691) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 136903762043033)) (node (node (lf 1695919) (lf 9482770506747171569856) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 123159664394326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570601027) (lf 139103053766813)) (node (node (lf 5838725143) (lf 3244351) (lf 5838725143) (lf 5838725143)) (lf 3288703017) (lf 12175328513094859710530) (lf 53332488618016)) (node (node (lf 1946378261) (lf 16912449541) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 5704933443) (lf 16712016041))) (node (node (node (lf 1220741) (lf 8523833451) (lf 1220741) (lf 1220741)) (node (lf 10773096719422698307588) (lf 116559507521576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9298023808194401632412) (lf 3468402267056396386330)) (node (node (lf 3422740499) (lf 3211529) (lf 3422740499) (lf 3422740499)) (node (lf 129204227498147) (lf 139653010145376) (lf 129204227498147) (lf 129204227498147)) (lf 13758931139) (lf 53332690034767)) (node (node (lf 31338296188949) (lf 3178833) (lf 31338296188949) (lf 31338296188949)) (lf 417827) (lf 5167996997) (lf 9445746397716005191888)) (node (node (lf 12684861589) (lf 1572871) (lf 12684861589) (lf 12684861589)) (lf 1116998273120764072) (lf 8043744303020015894674) (lf 876621))) (node (node (node (lf 6198790635083801870468) (lf 16980345020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628003282983) (lf 128654940913716) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 999920078253867162)) (node (node (lf 29138736029715) (lf 3195157) (lf 29138736029715) (lf 29138736029715)) (lf 368677) (lf 14430036163) (lf 105785658228184424664121374)) (node (node (lf 119307817394325) (lf 3219847) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986900) (lf 5436465223) (lf 15570862244)) (node (node (lf 10805829787) (lf 16912449543) (lf 10805829787) (lf 10805829787)) (lf 4501275802401721630746) (lf 990910679573217476) (lf 8523735087))) (node (node (node (lf 385041) (lf 140754603065534) (lf 385041) (lf 385041)) (node (lf 26940786663433) (lf 14631305306) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744801) (lf 53332555767837)) (node (node (lf 99516339658901) (lf 3227941) (lf 99516339658901) (lf 99516339658901)) (lf 7449468967) (lf 15637995657) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 1572869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228325415) (lf 14966972615) (lf 1071984270166769830)) (node (node (lf 106113677910173) (lf 14362001425) (lf 106113677910173) (lf 106113677910173)) (lf 855786745484361882) (lf 122609976533143) (lf 1144045712696983726)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 116558433779736) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 16711885013)) (node (node (lf 270353) (lf 3162371) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 138552827412566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644359235) (lf 139103322218701)) (node (node (lf 118208171548823) (lf 3178821) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783081) (lf 120410282221763) (lf 123710025212065)) (node (node (lf 4093911069) (lf 139271) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 5839151123) (lf 7449960491))) (node (node (node (lf 73735) (lf 8255266875) (lf 73735) (lf 73735)) (node (lf 99517413499043) (lf 126455112319016) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 4501428942383386017818)) (node (node (lf 3025491222364862709779) (lf 3195149) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 139653412798566) (lf 129205167055019) (lf 129205167055019)) (lf 13758931139) (lf 69825498701911)) (node (node (lf 252219172996677640) (lf 3342685) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550840499) (lf 663629) (lf 9445746397715736690848)) (node (node (lf 1302559) (lf 14362001415) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 50583239802948) (lf 1024077))) (node (node (node (lf 237573) (lf 69827243532351) (lf 237573) (lf 237573)) (node (lf 6912598055) (lf 12886425658) (lf 6912598055) (lf 6912598055)) (lf 1144019871287689390) (lf 1810525)) (node (node (lf 29139004497941) (lf 3227927) (lf 29139004497941) (lf 29139004497941)) (lf 12684992683) (lf 15503909063) (lf 140202833862875)) (node (node (lf 7969822190145161576596) (lf 139269) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740197) (lf 6375989323) (lf 61029808365639)) (node (node (lf 10671579287) (lf 10200743953) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 990910679573102740) (lf 69826438324303))) (node (node (node (lf 385055) (lf 141304359002361) (lf 385055) (lf 385055)) (node (lf 3837174995301750325256) (lf 16644571256) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728417) (lf 68725718556701)) (node (node (lf 6641530511650192507012) (lf 3162411) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702695) (lf 15637979273) (lf 9371954918371161194654)) (node (node (lf 120407060603027) (lf 14362001413) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 1712209) (lf 1908841)) (node (node (lf 123708011454623) (lf 15033171985) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860085) (lf 972895731106496662) (lf 909417)))) (node (node (node (node (lf 1597603) (lf 140754200232120) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 139101174472885) (lf 15101272217)) (node (node (lf 1319057) (lf 3227907) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 128657491050586) (lf 58827831877675) (lf 58827831877675)) (lf 14161584323) (lf 9298167940976811344076)) (node (node (lf 963857191877664902) (lf 3342661) (lf 963857191877664902) (lf 963857191877664902)) (lf 864788446912512144) (lf 129206509461699) (lf 123710025113761)) (node (node (lf 6241624093) (lf 10200743943) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 14698586323) (lf 4501501008774590709802))) (node (node (node (lf 1122439) (lf 68727731888189) (lf 1122439) (lf 1122439)) (node (lf 11611218085) (lf 139649252048936) (lf 11611218085) (lf 11611218085)) (lf 69823216705567) (lf 121510733439179)) (node (node (lf 14161191059) (lf 3326221) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 138555109113976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1745093) (lf 52232909938767)) (node (node (lf 119307280507029) (lf 3342687) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 14027432139) (lf 6913024035)) (node (node (lf 6375612447) (lf 15033171975) (lf 6375612447) (lf 6375612447)) (lf 67624193466427) (lf 50583239688212) (lf 7449960551))) (node (node (node (lf 1286289) (lf 69827176415294) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 123157785346106) (lf 127005338443943) (lf 127005338443943)) (lf 1144019321196232862) (lf 53332555816989)) (node (node (lf 83417800140907063963435012) (lf 3244315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846773498580123812) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 1269787) (lf 10200743941) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 7449862223) (lf 495453140528414790)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 47834326425623) (lf 140203773485287))) (node (node (node (lf 1302673) (lf 141304358969537) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 119860995244116) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545776) (lf 123709890978005)) (node (node (lf 7822230220957885309060) (lf 3309867) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12819226795) (lf 972891882010476680) (lf 1843297)) (node (node (lf 120409073901723) (lf 15033171973) (lf 120409073901723) (lf 120409073901723)) (lf 34088618868758) (lf 12396644407632502292496) (lf 8121032745)) (node (node (lf 123708011454617) (lf 15704342545) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 14564384981) (lf 60480119504944))))) (node (node (node (node (node (lf 548869) (lf 811059) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 16912621692) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 123709622509721)) (node (node (lf 1695879) (lf 141303956119745) (lf 1695879) (lf 1695879)) (node (lf 128104984289445) (lf 138552693194836) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 139103053766869)) (node (node (lf 47830836387863) (lf 3195197) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 1663051) (lf 53332622934048)) (node (node (lf 981886983952621714) (lf 15704563818) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639541) (lf 1728595) (lf 136904835915945))) (node (node (node (lf 303109) (lf 8389615723) (lf 303109) (lf 303109)) (node (lf 29139809902627) (lf 98967321215016) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 52233044189211)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 128657893703776) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 18143619768329) (lf 3162443) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 1053962173398221003) (lf 141302345441489)) (node (node (lf 10805813397) (lf 12080701492) (lf 10805813397) (lf 10805813397)) (lf 136902151184537) (lf 14430134419) (lf 15772237994))) (node (node (node (lf 9739988966106397196292) (lf 17181941948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2751782947) (lf 119858847760436) (lf 2751782947) (lf 2751782947)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 14161240211) (lf 3293455) (lf 14161240211) (lf 14161240211)) (lf 368683) (lf 12027664488512300269574) (lf 69825364418639)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (lf 33538661720085) (lf 14832738501) (lf 1900740)) (node (node (lf 6375596055) (lf 15704580202) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336230954) (lf 121510599237829) (lf 7449927759))) (node (node (node (lf 1679533) (lf 141304358756543) (lf 1679533) (lf 1679533)) (node (lf 1035923583015338118) (lf 139650460008506) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 99516339626131) (lf 3277089) (lf 99516339626131) (lf 99516339626131)) (lf 4228243499) (lf 13356277897) (lf 122610245099679)) (node (node (lf 50031738740763) (lf 12080685108) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 13893198023) (lf 131407277777063)) (node (node (lf 53328528777241) (lf 1573009) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221082) (lf 51682885550102) (lf 140203773452495)))) (node (node (node (node (lf 548899) (lf 1720498) (lf 548899) (lf 548899)) (node (lf 6644097059) (lf 98966247473176) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 15101272277)) (node (node (lf 927837191354318982) (lf 1157564759124213952) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 126458199326806) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 123709890928845)) (node (node (lf 84023517438318590189256710) (lf 3277119) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11215841098488869093392) (lf 113813212455107) (lf 123710025212121)) (node (node (lf 4093878299) (lf 16912523388) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 5704933395) (lf 1908905))) (node (node (node (lf 1351813) (lf 8523833435) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 117659019165736) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 4501428942933745877018)) (node (node (lf 5570224147) (lf 3227913) (lf 5570224147) (lf 5570224147)) (node (lf 129205167038635) (lf 128658296356966) (lf 129205167038635) (lf 129205167038635)) (lf 14295802051) (lf 69825498701915)) (node (node (lf 252219172996694036) (lf 3211601) (lf 252219172996694036) (lf 252219172996694036)) (lf 417811) (lf 630859) (lf 8302034753247350751392)) (node (node (lf 14832345237) (lf 1572999) (lf 14832345237) (lf 14832345237)) (lf 1116998273120764056) (lf 1744981) (lf 876589))) (node (node (node (lf 237585) (lf 140754468700348) (lf 237585) (lf 237585)) (node (lf 6912548903) (lf 136351522422836) (lf 6912548903) (lf 6912548903)) (lf 140200551866543) (lf 999920078253801626)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (lf 499757) (lf 15503777987) (lf 105785658223678075989245982)) (node (node (lf 119307280490633) (lf 57349) (lf 119307280490633) (lf 119307280490633)) (lf 252230719546621972) (lf 6376005711) (lf 1605796)) (node (node (lf 10805829783) (lf 16912539772) (lf 10805829783) (lf 10805829783)) (lf 4501284809600976371738) (lf 990910679573217428) (lf 69826438324327))) (node (node (node (lf 647185) (lf 140754602934462) (lf 647185) (lf 647185)) (node (lf 2066251531580122365960) (lf 15033958496) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197728441) (lf 68725987057741)) (node (node (lf 117108525703317) (lf 3309861) (lf 117108525703317) (lf 117108525703317)) (lf 7449600047) (lf 15638077637) (lf 140202699579551)) (node (node (lf 102815008792731) (lf 1572997) (lf 102815008792731) (lf 102815008792731)) (lf 4228325399) (lf 16040714439) (lf 127558852591782)) (node (node (lf 123705863954589) (lf 14362484822) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 999917878962176198) (lf 1076488969238724782)))) (node (node (node (node (lf 1597575) (lf 141303956054201) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 14564368537)) (node (node (lf 401425) (lf 3187075) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644392003) (lf 139103322218653)) (node (node (lf 118208171532435) (lf 3195205) (lf 118208171532435) (lf 118208171532435)) (lf 106114751766697) (lf 129206375243971) (lf 141302345490649)) (node (node (lf 6241394717) (lf 1187847) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 6107586627) (lf 7181459499))) (node (node (node (lf 188423) (lf 8255135803) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 128654135607336) (lf 11611185315) (lf 11611185315)) (lf 4228341791) (lf 122610379350227)) (node (node (lf 10134659219) (lf 3244301) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 136355146301546) (lf 129205167022243) (lf 129205167022243)) (lf 14295802051) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 3162463) (lf 88520954929301) (lf 88520954929301)) (lf 12148170915) (lf 6241755205) (lf 9445746396616225063072)) (node (node (lf 2214846491) (lf 14362402902) (lf 2214846491) (lf 2214846491)) (lf 34638710399027) (lf 50583239802900) (lf 1024045))) (node (node (node (lf 368645) (lf 69826438225983) (lf 368645) (lf 368645)) (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287689374) (lf 53332555817045)) (node (node (lf 46731190542357) (lf 3277079) (lf 46731190542357) (lf 46731190542357)) (lf 11879686309) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 7969822186296669536392) (lf 1187845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996995749) (lf 7449731147) (lf 61029808365607)) (node (node (lf 12819095707) (lf 10201735192) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 1761367) (lf 69826438324271))) (node (node (node (lf 647199) (lf 141304359002337) (lf 647199) (lf 647199)) (node (lf 3837174995301750308872) (lf 16913006716) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197695665) (lf 105180088500219139439820828)) (node (node (lf 7822122132367603810436) (lf 3195179) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819243183) (lf 15638143185) (lf 9371954918371161129118)) (node (node (lf 120409073885339) (lf 14362386518) (lf 120409073885339) (lf 120409073885339)) (lf 34088618967078) (lf 53331750412365) (lf 8121032807)) (node (node (lf 106113677893785) (lf 15033573472) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860077) (lf 999917878962077846) (lf 909393)))) (node (node (node (node (lf 873787397950718084) (lf 136904768684216) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 128653061865496) (lf 12013887651) (lf 12013887651)) (lf 139101174472877) (lf 136904298930329)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (node (lf 58827831861283) (lf 136354072559706) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 963857191810515078) (lf 3162439) (lf 963857191810515078) (lf 963857191810515078)) (lf 864788446778294416) (lf 129207314800843) (lf 141302345490593)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 136901614280873) (lf 14295916739) (lf 131407411765419))) (node (node (node (lf 1237127) (lf 8389369917) (lf 1237127) (lf 1237127)) (node (lf 12148088997) (lf 102266661453876) (lf 12148088997) (lf 12148088997)) (lf 8523341871) (lf 121510733439131)) (node (node (lf 10403111059) (lf 3162383) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 139654620758136) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14295867589) (lf 69825364451415)) (node (node (lf 88520954929289) (lf 3195235) (lf 88520954929289) (lf 88520954929289)) (lf 837768498751226002) (lf 13758980293) (lf 7181459523)) (node (node (lf 2080595991) (lf 15033491552) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 121510599237843) (lf 8523735147))) (node (node (node (lf 1417361) (lf 69826371108926) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 126456320278586) (lf 127005338427555) (lf 127005338427555)) (lf 106115691421881) (lf 51133398294605)) (node (node (lf 83418980732527781374738436) (lf 3277083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1433647) (lf 8486466157489704943750) (lf 140202833862863)) (node (node (lf 32437539397651) (lf 10201636888) (lf 32437539397651) (lf 32437539397651)) (lf 101716973625493) (lf 14027448523) (lf 495453140528414758)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 52232641372183) (lf 131407411994831))) (node (node (node (lf 1433745) (lf 141304358772929) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 123159530176596) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545760) (lf 123709890977997)) (node (node (lf 1237015) (lf 3178801) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 1044949476048404616) (lf 53332690051153)) (node (node (lf 120409073868947) (lf 15033475168) (lf 120409073868947) (lf 120409073868947)) (lf 34088216215574) (lf 14027448525) (lf 16712016103)) (node (node (lf 8264866511433774596240) (lf 15704662122) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11658617006051033448476) (lf 136903762043093) (lf 1007715))))) (node (node (node (node (node (lf 286727) (lf 679987) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 17046683665) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 16711885015)) (node (node (lf 1433759) (lf 1157564759124410592) (lf 1433759) (lf 1433759)) (node (lf 128105521160357) (lf 139652204838996) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 5838675991) (lf 3277117) (lf 5838675991) (lf 5838675991)) (lf 1450033) (lf 58829979623499) (lf 436900847076114464)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 5839167571) (lf 15638257833))) (node (node (node (lf 565253) (lf 8389615707) (lf 565253) (lf 565253)) (node (lf 29140078338083) (lf 102265856147496) (lf 29140078338083) (lf 29140078338083)) (lf 9298023808194401697964) (lf 51133398278171)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 136354475212896) (lf 129204361732267) (lf 129204361732267)) (lf 46734412128323) (lf 1826911)) (node (node (lf 31338296188951) (lf 3195211) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 1053962173398212802) (lf 123709622460577)) (node (node (lf 12684894365) (lf 12482723847) (lf 12684894365) (lf 12684894365)) (lf 136901614182553) (lf 14698569923) (lf 130857655943338))) (node (node (node (lf 9740061023700435124228) (lf 140754468700348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56627600613411) (lf 123157382692916) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 120410684874907)) (node (node (lf 7748434236364146507923) (lf 3326223) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 401453) (lf 12027736546106338197510) (lf 69825364418591)) (node (node (lf 88520954912905) (lf 3252619) (lf 88520954912905) (lf 88520954912905)) (lf 2213861519564692815892) (lf 990906280989769924) (lf 1900708)) (node (node (lf 6375858207) (lf 16643981319) (lf 6375858207) (lf 6375858207)) (lf 4501284810151336230938) (lf 121510599237781) (lf 7449927727))) (node (node (node (lf 918828892453732484) (lf 140203773386943) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1384489) (lf 14228652116) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 53332555767885)) (node (node (lf 117108525670547) (lf 3178789) (lf 117108525670547) (lf 117108525670547)) (lf 7449468971) (lf 15638143175) (lf 140202699612367)) (node (node (lf 50031738707987) (lf 12482723845) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 14966972619) (lf 130857454854342)) (node (node (lf 10625473221738958618640) (lf 14227767313) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 119311441748167) (lf 140203773452463)))) (node (node (node (node (lf 9518817198302440767492) (lf 2039929) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 102264782405656) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 136904298930389)) (node (node (lf 1187857) (lf 1157564758855778496) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 128657222615126) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033746499) (lf 139103322218709)) (node (node (lf 87421443301523) (lf 3309887) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 120410416455883) (lf 123710025212113)) (node (node (lf 6241361947) (lf 17046683653) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 6107619411) (lf 16712016041))) (node (node (node (lf 1613957) (lf 8523833403) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808193998979228) (lf 4501428942933745811482)) (node (node (lf 3422773267) (lf 3326217) (lf 3422773267) (lf 3422773267)) (node (lf 102816082649251) (lf 136354877866086) (lf 102816082649251) (lf 102816082649251)) (lf 1614019) (lf 53332690034719)) (node (node (lf 252215324504653832) (lf 3342673) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959840803) (lf 5436448837) (lf 9445746397716005191840)) (node (node (lf 14832607389) (lf 14227767303) (lf 14832607389) (lf 14832607389)) (lf 1116994424494424216) (lf 51132995625029) (lf 8389484621))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 56628003266595) (lf 138550545711156) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 990912328639266970)) (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (lf 11879686315) (lf 14430101703) (lf 123710025195735)) (node (node (lf 6789122479188201341064) (lf 1105925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 7449747535) (lf 15570862244)) (node (node (lf 12819112095) (lf 17046683655) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 972894631594852500) (lf 61030076833871))) (node (node (node (lf 385031) (lf 1153061708313116862) (lf 385031) (lf 385031)) (node (lf 3837174995301750325284) (lf 15436611686) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 117110136316053) (lf 3227943) (lf 117110136316053) (lf 117110136316053)) (lf 4058562945784431853606) (lf 14027366537) (lf 9371954918371161194702)) (node (node (lf 120407194837147) (lf 14227767301) (lf 120407194837147) (lf 120407194837147)) (lf 4228276247) (lf 16040845519) (lf 1071984270166769830)) (node (node (lf 106113677910169) (lf 14630469649) (lf 106113677910169) (lf 106113677910169)) (lf 33539064504365) (lf 8191327264458147414166) (lf 1144045712696787118)))) (node (node (node (node (lf 1335443) (lf 140754200363224) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 106115557138605) (lf 136903762026649)) (node (node (lf 663569) (lf 3195139) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 711652314142883974) (lf 3227973) (lf 711652314142883974) (lf 711652314142883974)) (lf 797232803100295312) (lf 129207314784459) (lf 123710025179297)) (node (node (lf 4093878293) (lf 1105937) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 6107586579) (lf 61030076801099))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 136350717116456) (lf 12148056227) (lf 12148056227)) (lf 8523341883) (lf 122610379350219)) (node (node (lf 10403094675) (lf 3260685) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 138554169589866) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295867589) (lf 69825498701903)) (node (node (lf 84122774184073) (lf 3277151) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 630853) (lf 7181492323)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 46734747664404) (lf 1639378441197944876))) (node (node (node (lf 368669) (lf 69827176546398) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 117660227125306) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 53332555817037)) (node (node (lf 46732801155093) (lf 3162395) (lf 46732801155093) (lf 46732801155093)) (lf 12685025453) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 7969822190145161576584) (lf 1089553) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 6375989319) (lf 56631493189671)) (node (node (lf 14966579355) (lf 11274616849) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 52232641470535) (lf 69826438291535))) (node (node (node (lf 647215) (lf 141304359002305) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 17047224446) (lf 97318121824421) (lf 97318121824421)) (lf 141300197630113) (lf 105181121531399715726983196)) (node (node (lf 7822230218758660702340) (lf 3244331) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040468655) (lf 15638077577) (lf 9371954918370892693662)) (node (node (lf 102815008776339) (lf 14630469637) (lf 102815008776339) (lf 102815008776339)) (lf 34088618967062) (lf 6510223439) (lf 7047274537)) (node (node (lf 123705863938201) (lf 15435874321) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 999917328870719638) (lf 860241)))) (node (node (node (node (lf 1089541) (lf 1153058409375531192) (lf 1089541) (lf 1089541)) (node (lf 801734203301724323) (lf 136349643374616) (lf 801734203301724323) (lf 801734203301724323)) (lf 139101174472861) (lf 16711884953)) (node (node (lf 1712273) (lf 3260675) (lf 1712273) (lf 1712273)) (node (lf 10994736874783114616866) (lf 138553095848026) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161600707) (lf 9298167940976811344028)) (node (node (lf 1253401) (lf 3211591) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 129207314768067) (lf 141302345474265)) (node (node (lf 10537361557) (lf 11274616839) (lf 10537361557) (lf 10537361557)) (lf 136901614280857) (lf 14295916691) (lf 15973834954))) (node (node (node (lf 1368199) (lf 68727664771132) (lf 1368199) (lf 1368199)) (node (lf 12148121765) (lf 12886376500) (lf 12148121765) (lf 12148121765)) (lf 8523341855) (lf 121510733373595)) (node (node (lf 12013723795) (lf 3211535) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 52232909938719)) (node (node (lf 119307817394327) (lf 3228003) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 14832738507) (lf 7181459491)) (node (node (lf 4228112411) (lf 15435874311) (lf 4228112411) (lf 4228112411)) (lf 33539064422427) (lf 121510330785989) (lf 7449960527))) (node (node (node (lf 1679505) (lf 572024230268092478) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 128655343566906) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691421857) (lf 68725718605909)) (node (node (lf 86321931657363) (lf 3326235) (lf 86321931657363) (lf 86321931657363)) (lf 4228259887) (lf 14027382981) (lf 140202833862815)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 103915996881045) (lf 14027448519) (lf 468430992672604198)) (node (node (lf 8191210140627843104918) (lf 12482723857) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 51682885648454) (lf 131407411994799))) (node (node (node (lf 1695889) (lf 141304224751841) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 126458065109076) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 139103322218715)) (node (node (lf 1677910035) (lf 3211569) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 1044953874094915720) (lf 53332690051105)) (node (node (lf 837756402579759250) (lf 15435874309) (lf 837756402579759250) (lf 837756402579759250)) (lf 1515577) (lf 15101206735) (lf 1908967)) (node (node (lf 8265006124671624773776) (lf 16643981329) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 11658900734477227950124) (lf 119311441764505) (lf 1007699))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e341a68963072a101402a400392d6257c0128023000600141e2834d07da258c1ca8055929e007c11e8361066e0cd43a584af003900163c6895e800725cc02a8953000a000c4a682e3077e0d1c03c88bf1182226444e88f511de248414f82550e6e1eec262875a868f0b8c4b5824300aa014c4a9800300020d1c5b0897f168e225447081e911421f3a47cc6e30bed2286355885b131e217e43b8b92868f25ac1a3896305c601540298953000600045c78b47112a23840f48b950f9f25dc0b585a111ba228447c829f0e6e1f3c3ad84bf0aae17dc42f86e3131d2e565ab8b9393162e4632c883e971f090c5b0897e968f015402980030002235c479816b053e1f3c39b875b097e2d8c5a3896e971b263c411898a9717251c4774b7196e225fa5bcc10716f12e2603c854901192e1e43b8842970b0c8c5c1c02500460d325c0c4d316c52dfe25d850296fb1df440b4b7b8f9221625bcc243049a25fc4b98b6189a62d825bbc613102d2dd6347884296e7130c2ef855b0eb52dc63b98b6f89a61db25b6c8c116d7251c4904b698e6e20225b3c58f0d76130c2ef4b658b1216da5b1c5990bf617ca5b0c77f0ed92d7e43e86010db21cca1a3c02500460d1a5aec41b09052d6e4c58b5990ee2d5e20d884496ab134c5a9c7830ed92d464a288f8969f0c8c1f98348969b15140334b4b835e1a8429f87a496931ecc3da8058968f20c45a2c58910112d0e29f8842968316642fe85f0967f04841bb4ae98ada2ba259ec7e70ada023259dc2b50f4d2ce612c87850ed92ba6181808c95b70abc1f54847908e2a944128aa910562aac56d8ae910852cde3dd8aa29617202c1eb864a95b7211c552882b155620945548831152e27d44de897d0d121a2c033841315b62ccc59b8b0b10d92cde58f8639166b0a941f34b33889e11340464b0b908e2a944128aa910562ba45554adb96160cec4de897d067200744058847154a20c454b8825155220ac55586e70a3219441ee8adb10d92c2e4238aa5104a2aa44188a970d1227d44be868b00ce104c5858b3107c92c562d984bf094a128a585cb0b108e2a944128aa910622a5c34489f512fa1a2c033841310562aac4de844d163e2c541f48b318c7a2032597c10b02122b9a595ca1901ae291a58ac2a907be2c543284b0b908e2a944128aa910622a5c34489f512fa1a2c033841310562aac31f8b0b07c92c9e06485b4908f211c5958aaa961b02fc4064b09889e1bb44384847964e2aa4586884705660ad415689f5137a25f44168b09152e147c28e8517162a0074046806702fa0cec3458b28965b03241a64b2b9616211c5868b2715521e74574886a964f2c3442382b3056a0ab44fa89bd12fa208c4138aab152e147c28e8517162a00740468067164e05f419d844f035e0f92594c3e503ba192a593cb0d108e0acc15a89f5137a25f4411882715562a5c28f8b1f003a2c960be864a964711141f24b21820e0dda58bc24d06e92c364be89bd108e0ad458b8b15152e209c554882d15562c345904b17908e2c5c1f0880c962f2c3458b8651152e20b4555882715522c865748844962f2c3442382b3056a0ab458b8a97105a209c5558aa90f3e2c664308844962f27d44de897d0c9e2c7c555882315522c5c3458066961b211c15982b513ea26f44be83d916322aac5868aa9104e2a5c58a8651163f1ba4373808c963b03442da4b1b8e9a1d143c582409633211c1ec82b5055a27d44de897d104620b45548a97082a019c58bc6890c9e2c562d485a700392c4e3448066908f26f44fa8b131556211c58387a0908f2c4c5558847137a25f422783e707d60ce419d801d0f4a27d44be851f0a2a2a5c4138aa9082a104c0334b13908e26f44be882d152e1e9428f8b0907d22c3e19c833b00392c264118aa9082a2c22423c9f5137a211c0d08b0f02f61e845838aab16121e92587cb0f108f211c0be833b152e0f8c4168aab1617111c5364847937a25f44238afb003a0ce45894847908e06040d18a97104e212c5544847952e209c554882d1556211c553897d137a056c40087ff0ffa27cc4dd897b036605b422781d703a60f8c3d287a110160ce419985050f721f6c425801d148e2a8c329853f090a126424e87750d3a17dc545862b0eba1d6c35d85dd04a2094c03c88bf1132225c00780b30196032450c86150b9d211e4be89bd16260ce41ee801d15f62a5c423882d104e075c5558b0b15512c4e1f18b130f41211e54b8181105a209c0d18aab155221cc4234b1383aa27d44de8303011a2c462b487a4961f2a5c4138aa9161b102c5364b0b90e621b2584c9f512fa208c4168aa9152e104c28b8066960f1f8c3f0808c960b22fc581c059160322644594aff8f761d7257ec893001d2bee28f87a495f3003c02c8893129222c257bc8bd129224aa57ac41310952bce28e86e70c912bc6199840507c92bbe21b885895db134c2f64aeb899214642514ae990ee29b2573c25104a62b960078079112e252c45f4ae391322b8645f807895bf12643cf4add8a0213fc2a0858295b721dc43a8a6c95b3168c2d2801c95af09643b64ad586922b4e110874c95a312d43a64acf846e0cdc1ac801d159b12d42e74acb89761d12564c77514912b165628ac2958f1dd453f4ac5958a0e2411e8a28958b0dfc1b08ac3870a28fa560c02b016e067c0bf807b00cd) (q (ReplayFast.packedGroup 6 0x644c89870716000407e889912a6261a5adc67f1091254e4b9896b10021ffc013802500460d342db896312de16645c7898f12a62e744af8395047a301c4b3882916b52e3e4178967168f0ccc406485f8822153e342884a8003000444c898707222e9a029c54d0a9d000607e8899130e258c42f896b0002014c4c78b5b12e62d1c4bd8601173d2d1e0108023071625cc4b5813303c22f244b78953173a2e3c4af8431072a11f41f68bbd168d254e4b98b8112fd014e4b1885f0042008c44c8987071625cc07e810312d604cc0f0805312a62f4c42c885b17ce07a44708895117a2fca5e9c025004210c41b9843712ce101423f847d060e0e545e94935929224d242fc899130e258c4b980fd12d6217c4c588771106106c4c7897b0716253c0118021003e04cc5f3885b10ae10c421b87bd12ce260c19983e3056a2b64406485f92d622644c3838b12c603f44aa894f0046008409981e11806263c43e897b179225bc2cc85fb16c6133c2f884d310ca1b8c376897f12ee02345ce885f12be0fb41ca831308f12e3e2fd8b8e9793009c0118bc8971f0e2c4a7801f173a257c1ca823d171e301c4b383c707da0d844058337066a17cc265801c980f0ccc2028360971f0e2c5ce895f063e0ca45c74b9d849a2e725bcc39516f1300e01080231132261c1c58133020603f40298953129a301c4bd81e911c2225445e8bf310b2215c21e80790c02300a5f9c953129a2fca603c84f113220dc37d888697cf009c01186a70dfe1ab42dd897712de16845f2c5fb0be1231e49d88a780f2229c4634b9f973e2f944b74899820e22625f1c3f3078d2f362c786a90c5922664b98bcd180e22625aac5a117c522663038b55113225aa5e6c973179a181c1bf881d0f1e0e1c4af4bcd92e6181c5f38b5512e52d1e5a3897696ab205c5aa8bcc97cf25cc303897301fa009c011896b110a22044bd898b17ce21ec609898e982b2c3c4064c13968216642f986a709a630244bf4c118fae215a607c6a710b52f96013802317c93036208884a981705f41f54c098f86215a601c6a70d82300c2f84c0786fe0e1c4af896b11322e6a602c6b710b9300e2d089768003041c0004c0180ce2ffe25e874c97fb2f2c4b74bfb8d66216a5fcc7e510d12fde269876697eb0bfc0464bf38f921f2c03c400192e600044b54bf18d6e1c242a7c54f10ad2f3601280210ee61e3c5e64bef8732206a5f6c789102d2fae35b8bb297cb16dc5b2858512ee2f8e36785f096ab181c5aa400197ca00045f1837f070e0e2c4af8b9b130d2fa620d884c97cb0004013802317c60e1c1c1838b12be258c4c38885110225ec4c58be517cf2f244b74be58bfa0d1a5f1c023004204ca5f0c7c310b12f7e25b85ca96ab205c1218b5517bd235e4a488d697bf25fc3c7824d12bd2f76375808c97b70ccc1f24bd980f205ac45f8bd792962362000c10700012f562ef855910ad0d6e1ad874697a709b44af4bd188220f925e7c35f0e992f36138895e9797009c0118b18978708f45c6c78d0e8d2c662c385b6824f21d44214001800225cc09381e102b603f44aa894f12d62c645c6898f105e20b4415896712ee260c22284430b4202345dfc6e1175b14743284b8d92aa253c22384490896259c046882910661bac4c5898310ee2c1c4344b199632263c417896715e22e9c4b14b19977e25dc41a882712ce262c205887710da2c6443548ef88162112001c877108900065c6800112d610c4001812702b60094011836f175a25fc4778bc2979319a42dd4bb38f92215a477c02500462f244af8bb311dd2f2643d8bc78f0a0e8c40c4bad92d610c40ad802500462eb45e1c98f086e259c57888ee975b21ec5e08bad12bd2f061d18b9b8f162062000cb8d12e6000c0938987037a03f41b7800117352e4e35388568003009401188ef12d610c40f0815b072a00045e0843102b62efc4bb8bc3072a2e4a5e2c69710852f064c7843717812f0e1dc8bc195e2259a5dfc955129e1684371864b0ca217dc0ef8871093a14fc2b28b070a452ef61ca81e11727217c23e841b172500064b5843103c2056c4aa894f00a6254c000894d12f607a44708895117a235c0b484370866263c03c86d910fa15240ef8481062602325ddc603172b221440b4b8d92e62e544c38003024e2e325dcc5fd10392ede2fe881a96cb009c0118b64973317f440b4b8d974e258c5c6895f12d60e645cc8773077d2ed63be881c9767009401082710ee625ac5d8c87b175f0e6440c4bad8eee2e625d5c5990be52ea63038816974f00940118ba586420d325c6c96b07460dd418f83210652258c5c689669747111c57843478f160d1a5cac003024e2e525d0c6ad10b52e7e2cc85f90db217c25cec77917312e565ca8b9b92be1dec5ccc025004209c25cbc6e50bed2e561ba831f06420ca44b18b8f92ce25ac1ca8b8d880a2de611e836096e310444224921847a1d1a001c10700051f3e28f86508007000c4b98b7912be24844c387730f9d2d8620a884a968f1b8c436492184861dd45b848ef869a258a450c41d00cd000e5bc8127037a03f41b8837300052276440881a913321ec4408b8c8f9f25ac1d183bf8c0e20721a3c39d1039000e4af8027004a008c00187ff069a16dc4b1896f05c71e3411e805589761d3a002c395047a0a32001c96b12be0094011800312ce) (ReplayFast.packedGroup 6 0x222c4f682810d4e027c04d80990bc2177c64080fd097e275430a8ccd02a133864148cdf87e620fa66ec59b1019336e63989e099b309341bc4c8d91160a0403f807b0d0a1a3c3784b3f91160a0403f807b0dee19ec37c488b91162cfc6468a0514121a9c3298823013a026c42d843113ca32a423f4cbd80f6266409c80b5022d222e59f8c8d05021a9c03f807b0e221bd431b888b140217f45048a051046279465e8813074601f44cc885710b632143dc87c3086e27f44fc89e10ed22cec12f4cbd940a207403f807d0f5232f44fe4cd78fe21e7a445cb3f00fe01ec38886f50c7218dc6468a0514121a9c407888b19ae1194236882300fa017442b885b0f7210dc4f083e507ce0ce43cf82b899af2cfc6468a0514121a9c3298823013a026c42d883f08620fb423c4cd5813602641bf8385071627744ea85ff19a703bc0ac4cc58f5227f2646c28100fe01ec342868f0de92cfe02d805f0db21b8c35089f505021a9c329809d013633145008c8d19a627541c589e510ee120c24083ed083610c44ee83210e0a2cfc1a54cd3850217ec04f809b0132055c0ac85eb199b172427d4c8d991a3332668c9fd199f1eec39b875a999b0a0404f80990bf62dfa665c7f50e05323614085fb0db20a0402d805f0dc61a846628ccb199a17ac3c68c8d075d333604f80991999332e36c828100b6017c37186a1198a027c04c8ccb199b12ec27d4ccb86fe027404d80990bd6134c0a889f9019203bc4ee832106960fb43c689d90e1a093443b847f199310c41ba4cc787422792662c873198717f45f64cc1886221aa65fc3750eba10c465dc7b910d532361408599133225644068337066a323400e849d16c532362cc899912b20cdc19a801d096a1d3425185e9159d31c6193859710111c361d580ef07610a0602f805b0e1a0a0436c86e30d39225604e809b10ba215c218882f18e10a0602f805b191a1a7431b870d0b4227d444a8653050132de1f289e0990b20ac6424281941227a43538281196e32ec5004cbd8f3e1df43f84cbb941220bc4f08607013e026465d87890a0132ee4cc89590996305265cc4d313f132de140882f13c21ffc3fe85d5132a023c2d98703094a15dc65b89f90f861dd442e875d0eb60ba421f848716db13145b68078996f26644ac84d309463052140c09d013601f44cc8c0913f2134c42b885b13ca1ee43de8431086e27f44f0840b16761dc43b384790502097a65ac4d30f06181c2804cb38f120efa658c88113c932be06b834c995709343ae4c8d941232344ee83210e1a1b3c4f889e90ca616243538c9f905a18a440488570a0a1e5c3dc879f13f9323638686cf13e21c4444a8a09105a1a9c04e809b10b62794218841b08fd313e04e809b06fe2d744f248958e1a017c02d86a50d9e1a8a386c07f00f6225438686f6912b017c02d88950d4a1b4c3514b1583221c1244ac07b00fe1c34378863713d227b44fa8c9f191a1a9c329899912b232ac6278621195e225419b8b150039225608f86a70ca626644ac8b15161e225258ac587162a177a44ac5870d4e194c03e805d13c20adc44a8cb10f4a27f2658c73f18c132be3868c9f0c42047c4f489ed13ea1a9c3298203066a22564ee8587132a255404785e10bbe16cc63d80a30216121c06c800f1126225447081e70e09313e3298c4f10e61e2440c4ca780ba256410b8240989f27a46278ca699573234406470d8e1a327e4f489ed193e161c3538653195632b664089d49957026c04c8c8f02a132a61f6883e994f2774652c39913c9328e5e9834a9943161c35385e0993f27a435380fd13da32762c385e0991b18d402f805b0d3a1c344f489ed0d4e194c6468c9b992a275264cc5b3192f12943a64c958b0e3202649c07b00b603140c04c9186420d2a646c9e913da3234647c0c918f5323604d809900f626640a880c10239322e62689dc9913161c2d94c878d521c0a642c7bd10ad320e2d4817e9903041c2f04c7f87da212a63ec39d103131ee2c385b498f3148c3284c778f9a1d6a63ac6b310ad31ce194837698e311fc20589e098df1ee43ae4c6d8b222bf2635c653109531a6126875e98cf162c2c68af898cb0cd419b801c98c726544aa808f019a035457c4c619066317e194880898bb21cc4214c5b8d0a210a62cc94b112d2c16582807898af041c1bc4c558f3614b42844c5381a60d2a58cc0d7163122c6458805898a3111c23f4c4f8c0e187c4f689d5189b161c6234ae395c622ca625c43107c52bf644a8afc989310c41f6847e988f035c2da4bbf81ae0d2a492c5a1177d10a64a48924884f10a40308426988b166c3254bc5908a2f144504c43904620fa620c0bf022d228620f88a0987f15043a24c3d84ba1db261dcc3b0d26210a61dc843108a1a544504c399686148261bc86910da112c5744c358c0e18645454c339086211420e8b129863168432886490bee02f4345817e96271a2c5894c2f874207ec0ab4c2d88360d8a615c4d10ecd2eae2ff8baa985309341384c2781de18440a94c25895e1d2a611c301052530861188746983f090c3b84c1d8d521c1260dc4b50e89306611b8746982f10dc5fd4c1385b2019a601c39f10352fce305881c97cf187c40e4bd387da21125dec61f10352e7e1cf8b9d8c3e2e3e3c4881c8003041c00049539186251448649059296241244cc4211089))) (q (q (ReplayFast.packedGroup 6 0xa0424f85a10bee305403d89990c123102668c4d319a13446061817e99a312fc24f8d1313d230542d0828100f6016c32989f90eea20346888019093a19440bf8ce519a134464fc8775097e203c30484e713aa34644018c471a21346604e80990ebe1d6c121824d0f721f0c4ec8a0905260a3c434887706a60eb268bc0d70b75344e60a805b00be18043524cc78fb621a265cc5a11019313e3dc87a0982b3054502849f0502194c6278cb913f216842f684d9198e0e14688ccd513b9331e3d489fd01fa25644cc8cc71412208c41f83ed19aa2774670832113c20ddc587843107c6344415a8111003933564ac899918ca2032663c7db10e210c46894cb9989e03f460a8a051972127c2d082810ca617b468b8a0919aa331c3dc887110d210c41bb83290ec6278266ac281013e026c02d805f19aa1a944f2887d0e65331e25f85a100f626643b08243049a2764677809d0132331c3c682929a2f12fc04e809b10461f0c41f876110b22bbc1f6824d086227844ec8d1113ca34561d08478989f127c2d082810be1305624f85a1050230542f848d991b227e260acc4f14120a0424f85a1013a026c03e807b0bda30541bf838513ca277420d8479168e116a60ac0fd093e168460a8d1399b60dda60ac0fd093e168404e809b086210dc4f089e5081611e46888c1519b60de2688c07b1332045c6208d0f817a0f9260ac95913320e844ec824d13f2136460a4c4f8502127c2d085f101fa313c4f24cdb863e2032627c87710da313c2188cda9a1b20b442b4c9f867a203246cc7c30eb5127e46c8281013e026c02d805f093e1a843998d0711b2127c02d805f0d4627c45028827193e1664140809b013a01f44ac807f0ca6213c67189f91a1a20fc4f283ed0fe21f0c3d4885913fa10c43cf84790a42006424c849d0b9e17bc09c80f29a1b0a042cc85f10b3212ec67685ce99d333a43994d0b8efa1da264fc281013e236404d805b00be127c3508733193e341e6758a08993f27c424f86531a0e327a684c78916fd341e1f68a051a0b209c41f4d03940233a644289e4993f27b44f88653193d127e24f8cf519d1340625285b29973027c04c87730eea32e42804c9f8d7a163c64f4ce999d2282446c89f100b6017c4fa869d16fe1dfc68089f899d333a424f4cb7842e1d3264fc82d193e18b442d831f02b610c41e08cb6893f127c46c89f10502027c04d805b00be1ccc34e8d0316ff027c04c8b7e9a07340c3bf89f89a07027c04d873313ea21a45048d018f8633fe4168cfd8d5a215a67dc5050f3d127e46c8281013e026c02d805f093e27e4567869d0e6633d644189e4959f1dfc565449f91b20a0404f809b00fa016c03f805f0ea21fc424f869d10ea1cca24fc07f00fa1d443f688d9013e026402e8959133212ec3a2874d09f61e3467a824119f6127c567880c99f725644cc807f09ba00742cc8cf7866e203267ac07f00be006c10a85210f4932b62cc85ec91b333d446c860113d9322e11e87810e95236667a88d9140218744ea805f00b6183c35189e90e3e194c4f28c8b16bb027404d839916b916ae00b801b0b55236667a871f0502016c02f88d9195a1a8c4f886bd1412313c436843119ee0ddc190832913ba2dc44f04cf98f021d1267bc10719ed23064608078995b183467a48d999ea27c42c78995011e25543298cad141220b4314862d10ae216c2ef85e105da15640e1848f015201e445f894b11b222cc4938cf913d21a3c502883f031a2d2267ccc7b0b66062c29581690a160f043cb880899ef186c4ea4c4f870a313c4ee4cad99ea27c42c7871f0502026c04c86530bc203f467b868f13d231ec0648cad029e21b4422845d13c933de4f8858f19ea016c02f86a30c2232b267ac9f100b6017c34e861513aa27d467985fb13d9336e2238cda99e7163c3548c8099e301e4461894511ca079a677cc41101933b603d899901de03a408b47638ec6111c4f24ce38b322bb2649c01902fa31e2598c5210f3d1d8e671876307ca2cc4649880c8ec71d8c675c87d13c91d8e140887119c61d8c674c87713c9339e07e837699cb202c672476393322564587880b0502017c02d86a50d421d8c672c51f0ca20f8457d4763867226644ac8b0f101601fc03e805d0fda0ae41f3863f096a1d143b184a299c70a0403f807d1332017c02e805b12b22104671880b161e0ce419983d710e210bc43e86a10ca2147c24c87ed0e9a1d143c0824099c7210402f805d00b6338c217887d0d4a33743504ce3880a2792669c09b01320e7c30b8cd285030a044f24c8d8b1e320259fc5851019222e3ff85e085032cfc4458a01191a28143298281088e27844148ce1107e27741f6839919c90a0659f888b140221ec646809d0136017402d848108fe0e64140842c999b1df43a3428187da0a046468a050ca620fc412882713fa27c431b8cdd07aa1e92445c88b13da323450289e5199a275459f86a70ca6027404d8c810716041c3ff88070b1e20fc1bb89f107da1ea4218863719c5339604e809b08f221942414ccd999a2794140809b013203bc1cb861502b133364ee8ccd13ca2cfc3298c8d140a33844f084470502027404d867b0e2227c423f8827195133364f28b3f0ca6323450289dd19c22784223888b013a026c03f807b0de218dc66687ff107e1ea41f68ce393fa11fc430879e999b) (ReplayFast.packedGroup 6 0x1245f38a83070a0de412182910462364c00e4da39b1e2904190878d01fa0efc2ea89b11b462a0c1c2837904860a4c6c8804908f2073408d4da39362175440e861f02320cec060880c9aef13343b34c23816a35da3a4ca7d0d66359a1dfc9b113d225c453c874914fe134c3c38ad91b1e0efc3b6876714822a0c121825b0f720c841c28add18462a1c6c0c37901fa368c2fb4add936227a41bc80fd0bee2b746d18a8695bb21845ee4ad995ae2b623a4ca7904ce26c44f3896f135e27a44b88add0f1a363c1df8a4115060c841c2874918462a1c6ce847b08fa0c1c18a87c30ff615cc6c08a131b3e21145424d9f870a1f0c6d083211046216421f843d1b3d3686128873b0eb936063c68609009207d46c085029b3b27a44b88db4984721ac4368dad0dd60124599831318451d263c683bf13d225c46ce8307062a11c43a48a870f861fec2998da915ef2a1c4f389af150a221c41186fb10ae2164029857b038e10f457b474988e211dc189878d136227a44b88877150a1ea45408da717ba218458385f70be2077c0bb84cb09c2007411887489b3b1e346c78a4106420efc54183851b6236dc1df89b113d225c46ce840b110636826ceca870f8627a44b88a85110e208c30088570d4e36741f6840908e6101c41f80670ca636e62c0872c9b3b11e40f981f912e226c43008d9d07ca2d542f885a5030136de3c683bf1506363c5208385064226c44f4897110fa36846dac3ed0812101c1a48067044236ce25c874892a71f143e3807912a611026d0cd951b4136c6304804902aa055c0648477069a088414a4daf9b060f926d6c86b10da15bc37686d916660c4c23d8481081207f257bcaf700f136a64418da914f936ae15683e697bb2c245ee88709b53212c5898cff14f5368e4d889e90d4e368c686808d0dca29ea6d3c80b15b2369615a83e29b471a9c3708d0d14f536861f28d8308f136764058b0f1b2f132c2f94d8d86660f8a6b2c0b707c92b7653c82671362279c4b789af13d225c407e878d1b1e29041908add150e0efc5418d97070a0ddc1bc843f087a090c1288d65142636345428d9d060e367e41187c30ff61ed40298079117e252c474c8b311d22d2411580d30699367623d828d1b370fb46ccc221069135963c681130c120124088829305220c4c118808d003a133c6b24d978f1a363c520832101fa3664509838306f2090c6c889b112e2365a6cccd8f14821e343048049103a2a0c1c2832106f2090c149829108ee0884596815895bb1e344d889e915ba21ac43686ed0db21bac5998313060211ec2408293081204f40fe4add9b1e2904190878d01fa26c44b8887b10fa21dc5418a85070a0de41218add1b22365e687811703a60f946cacb0f1b2712bc3a24d9187da11c46c54add936227a4089860900922b744388b071af9363e11e8c0695bb1bac2f58adc9b1b102c23e8d0f039a045a6c5c34904420a32687c33b1a1d36262c286a70bd9361e26585ec9b0b1b8c4384d83839606740fe4d818972019a6bfc04903f6186c0ab4d6b9ad61d6a6bec7a9150135ee3c783be9af31e3c40e4d77880a102407c4d758a361e7a6b9c51b094535c6435886d0ade076c0464d6f8f1a1d126b6c58f14f535ae40185e29ad315cc2804d679116215a6b2c4af09fd358e0b883e49ac3019c6afc4b90e8935761bf83851482356e20284789ab31e845404d5785f21e8248ec949123935561948437078d11560ec81dd1681114e22a808708a534863378d21107d354e21f86c710b5354617e82b89a9f20041a44d4d8d321a5c0334d4b8d261a540334d498d621c242a585de9a8f018c03284249a8b0d941b081ab01e92fd601f8bf49a8716642fe85cc966702345998d418dda21b269fc9c90119327e00c801b193d1286325864d0942148a69ec949117934ce24c85229a5700ac01785d099d321c44348447112132c61918348912b22546528d2b0baa027c04c899900fe34ca44acca5093e33a434289e90ca6225443989e516ba2774626861f13a922566748cb11a5627e450487c3093e33a433f89f5194a1acc44a89e49a6f21cc4344d09904631d2674cce91a6e342269dc09f013212fc27d4d3986ba1d2a69bc61319d134d64088744824b04943854ce98502027c04d805b00be33a43524d338f12140c28084af09b934c615a87a498cb25644cc8c649a571df424f8ca50ca634ac502868513d234be3a285871a0134ae695805b00be20dc3528d2d8c263422695c281013e026c674c61919d134a628f879e9a4f12fc2804d258d66321268ec82b10ad33be3298d0099a734043a24cbd95a60d32652c9ed1a3a28043038281093e27b468e8a01194a16842f889e500f62664440881b074a33ba652cca51a3a28044f6805b00be17f430186a4994b28143298d25194a27746698cbd19c22782676c87b103532f624f828113da16842f885ed013a026c4ac8999161e127424b86510b9e0f5c1ee8cbd08f22792669c49f197227b2652c49f1a4a3474500828113da16842f8807b1332334c6768c410b9e329440e874306c934961408d1d1402027c04d805b00be33a43524d23900e16d2671c5fb19c5339e2188ce69a43064c3824d1f8e6e1f346554d1d982a27b268dc321070a0dda668c019017a31e260accd10bf6305268cc23d0e99344e415885899a3127c2d08cd1101a)) (q (ReplayFast.packedGroup 6 0x1db417e82431b0123a60fc847e912f29e41df826704f60dfc1d18a830742284c1ca8a4108ea1d245438321136225c456e88e90c02225c58f875b0e6e1e345408da71b2923a65098749150e29e41908a7d11d233fc6c885a114f52b763c68d9c91d3284c3a48a8714fa33fc53d8da11362279c4b789af13d225c46198a851046367c42c830706e611fc47481e1161e121456e4b8995022cce3d48a84963f12fc3ab8b071012362442b4b07936225c4415882d150229ec6d38af78d9e17b244bc75d1a4e1ff45c943bf84ce09ec1bf83a114260e5452084750e922a1c3e18a7f0f0e0efa3a4c32119761d240838379112e0dda56ec131025a011c06588ab1217316400748e99b5e11fa44bc1071362279c4b789af13d221ac43686a7190217942c885930b1e29ec58f87e714fe3684261800f15ce224c0dc8949026222a40234749864232ec4d889e712de26bc4f48a7910d621b436c86ed0dd61b8c53e8b07166629ec54082dd0fce20c453f8737197e09445b48c710eb61654007889b112e251c4a58901123e13142bb87fb058e0c3223ac27b072a290419083a30742284c1bf826713ce26bc3c68475020e0de41bb82e911d22a1c21f890b1ace1d24362888300f22a1445e89490f6a1ecc47e8af7061a1fea485c2430f722e22474c27b06fe0e8c541839514820c841d08a1308ea041c1bb83790baa0ecc43b887d150a29f4310890b0642041c1bc82430f1a23a453f87690fb635f2474c321020e0ddc1bc82e90f1a099c4f3896f135e36846b584bf0982130c4748c810b262b9c0dc8d0f1ad21c22474c84f13ce25bc35a84411212252c474490b909e090c3c689e7135e1ee46df876914fd11d613d83a30742284c1ca8a4108ea11b41bf878d14f2332c190826715ba29fc4858a8714f226c44b88d7f110629f467f8a7b0b4236566ca880c9b230de43ae876101fa1ff425f88571b171a9c2fb4d7f950e2a0c6d0832113ce25bc4d78a851046367c42c82df0f6a23a4186894b11fd349e1bc8bdd8ec203f425f85f4921721dc43e8a85121629f256ec78d136225c42698ad90eda090c12d8adc92170c844d889e712de26bc4f48da11216090c1298bdd0f6a1ea45408b07036623a44a588bf11fe01e418685770ff523a63da88e897bb26c44f48bdd060a0acc6be490b9b42213c1d989b112de26bc4b883790eba0dd43b081c301fe1ce439b84bf001e2a0444d8da7128e2b7448582dd0881332e66583bf150d332e3dc887710fa21c45428a7d0d4e1b8c53d86591995308e3e18a7e96030c3402c8b0111fd2e2642a85e5097e1d646c84917928e245a1dfc7b90f862fdc53f428385660f8a13dcd7f062a1e3413d83bf13d225c45cd8a8317120a0c68781e108fa10246d980669713099c4f389af12de308c50983bf04f6363c5208383020e0c843c6837904860a44110834907da11f40f08131008e22a44a488bd06ee0ba46bf831506260c1c4d889e91a4e2a1c6d6843f03e62e22693cb9b0baa21b469387170c4135fe6c78a411846284c1c183bf0f1a09ec23d848107da07846cc8d0f17362a0a6b8c3ed07c5308e4b8827b184629f40248d8f14820c843c683bf136227a45cd8a83070a35fc18983151ae237040fa81ef00ce023425c857d09fa12fc268856d14fe21ac54387c30d66362a6e0c47d1aca0fb46dec0c9069535fe23d8d9b052924564a58914984701246118d7e9ae309ec02483bf136227a44b880fd1ae22a1c61187491b5a1f0c3c38a7e9847186c0fd8159184611f240fc78f0c3e207a3b5c7b910aa1daa6dbc0b7033e03e23b5c5e5097e1daa6b2c049029d2f9e205888684f72f9c1df826713ce25bc4d7827b060e0c4c23b84710f1a363c52083211b6e2a0c1c28dbd150e359450981071b5a0de44418243150a367c53f87690f721fec3d98af69acb363c5208a83070a35fc6b24dbd877e2f9c13d8313062a11c46db8a830baa363c5208385064211dc18383b313ce25bc427887710fa2a1453e8d6514261884083837906ee0ba46938d0f03ca078c2208909129622cc5a44d278486213c3c683b31362279c4d78971052208c46938a7f0eda1da426687db161e36f2693cdbf0ff635ac2b98d269b7f254c3ac81c70bc9359652083210f1a26c44f489710092053c064834d04420a446dd82651aca006425784cd01f213f43b380630ac6160a6ddc21b04320f8a6dbc78d10f62204442881d150e2a1453e8dbb1b6d36f615c83e29b7709dc3a34db78f1a36c453f876d1b6b13843a24db18f8634226d6c7490f8636b453f4d65961e359400e4dad94fa1acc3a485e50f7236a625f87669b17215c3ff85de9abb012430f815684f70efc4f489710f1a363c52083211b520fb42048473080e019c25c8d5d0f1a207430f8a13070636646c5827b0e9d362e1908d8a9b330c846cc82949b53363c52083210f1a2f9c1df89e712de27a44b8847903c236a454183851a1e0a5414982210476090c1a4834d06f2065c0838109142603746bf81f5119a29f403389470a5222d402c83f9150a21dc543884b0d66194c3824da986421e3440e861f1426041c1c1837904860a4c02181309b231dbc53f4d5d950635741a48d910442090c14a83790092368e0838a129a1f010c0248a13020e0e2c0984be79b1e2904190878d01fa0efc2ea89b112e2368c2388d0f0232) (ReplayFast.packedGroup 6 0x2a726fdc6eb0dda00522b0c5610ad614026fcc987154e271c4ff8a1f0e0a1c0c0f281e31bef15e42bb8b049beb03c420c83629be7041c2f24df187160e245054def955619645504ded85fa0c0410f4deb84ba1dc26f4c2b50f41379e2b3879e9bcb20a44128a5e9bc7010401e85f29bc3076c08d4ddf8ad613726eec827104a2a6a6edcaa50cb22a6a6ecca531baf10dc42d4dd58ade1fc4379c0870ded1bbe37980890ddd374e04280810ded2cde414882314c927462ce880c939b2cdc55249c9866a20324e2c107142d27064de86a10b9526f62e781ad0b9526e619b859f101926d6413882914b126c618b82cf0f4126b607781529353244432c894a934b010401f8770934320243af85db8bb60de24cec7a10e9a25b610a896c9333184c5da49978b3612d44c6c51f094526163098b8e92db0b441204969910630ea00ec975003925764b889a492b325b44d0494f931a26724a5c97d133125264c48996928f26444a74945930a252a4a0c965129124fe4ae8946927b26044a2493992c22502493c969127d24464bc893c811b256449c403b92ae249a014c029007500c64a88030803f007c488404b8052012a022c0910089011e0488046808b00cc02240478066011a00ac0150119004e009808c80230044046401d936a00724d2c9b1003926864d6801c933b273400e4999937a00724cbc9c90039253e4e8801c9297271400e4949934a00724a3c99d003925164e0801c9283268400e493f9352007249ec9b9003924e64cc801c924f265c00e408381060072040c08100390106020801c807f00fc00e403b80760072018c031003924464a7801c810b021400e403d807a007202cc91100b1003e488800e915f244445748df9222237a03cc93900f1228e49c88a2916f251445b48a5928a229244fc945113d24664a289189187251c461489b928e226a475c94711d5234e4a388d2919b251c46648ad928e22b23a0c94b0e8123d64a5892691e7252c47a48cb9296232a462c94911e51d0649e8740918724fc3a048bb92821d0203cc8c500f122de461807880b322ec02c48b5916a0162452c8b700b1003e452800e9147228c007489f913e003a44dc89b001d254e3e18952965f00d45974ae7806e2b9a668c5a919a1324e2d48c92986f010461b4893804a224a60bc82f182d207e1d3881e9abb0e9c6ae4bd186662f426e8c385174d2cf60208b3c821b00d408641e78126079a0f4c09303d1037601180dc9b9f20bc577430d812a0c32115c0250455095601b8254898b00e426244c78072131a254c027095115ee04b857a808b008402240478042011a06dc02301b5373644088ee9b1f0e646034c41872a363a5aec88116b9160e01e8c4089bb010426e40f3813e160a015c02b01e503de01580f681eb00ac07a40f9805603e218bc09d062d0c6e04e831a863b027418e404b8076012a100c09b040107f604d81fc95d301045744117807a045a08dc03d0235046601e811884c700fc131425f807e097a08ec03d023903ee01580fa8633027418c41ff813607fa130c03f04c1099601f8264848300b41204d838136360a6dbc02b1b6d34ce29e8d3291271ce439d800f0456224c4a488e69b9706bc3528dc980ca10ba6e3c04902ad370628e86489b5b14743d24ae38dc2192223ac78b104109ee6d6827b088e2a1c4d889e908861114046847506fe0e5452083211b8e370223acae308e9371e21887b90f7a2a046d78a7b105a216c1ba86bd048629e46e2c4db0ee111d65418dad08ea09ea6e0c43110b2344c4168dc095c72b8c5cd4daf8a3a1e7a6d6ca7f1b5e2a142058dad04f536be13d8447150e1f0c2188d6095c709ec2328ae3150636bc23ac9b113d2110c222808d08621e046c7847514820c84268876d1b87090c1ba4dc194f62a046dfc51d0fba1e7a571c27b08ca111c543843113ce25bc4d78881110a2a1453e8d8f1482208c57188589b5f09ec2308dad888e2a1c4d889e908861114046843114fe27a44b887c310b2344c411882d15022a1453d851d0f4a212c1568b129b4f14742b84d9f8f8635864118858961f0e0c590427b84f61dcc4f489711ac209ec3b989b113d225c45874d6380920562587c7450e8e2c3c25c823b00cd2c3e3a28747095e08c45878d63003911d61bf838508e9367635e8a7a9b3308ec3a34d618812101c6b048bf833a11f2459c82319761f4c03c88bf129622cc3d887af00b1365625784a29b231e7c6c4c53d0e8936060eb83e49aff163c53c4d69855a0f8a571c7c90f962b8a69ecd3d00f12b8e4118b9319762b8a693c6d310d9343e36c886c99971d641ba4cbf85960d2265dc66f18e30fec41f4c5985da0bac1ba4b93887e2d2635c885a95c72b8c5a44b1f81a60fec1a54b0783320d2a56ecc81100e0de256cc21507c522f625287449173016449c88b8912f06b439647498cb229ea23acd8f14810efe24e879e84ff03f41bc427b84f60e84509839514820c8423a826706fe1d24543827f020e0ddc1bc8243135e25bc4f3843d087e225c1df8d66912f1acc3628079118622f44a2894911ca22a4023812f0262034c0f443bf8f8629fc3c3876a84ff09ec1bf839514820c8413383a1142611d43a48a8715ba25c44d88a79112e29fc3c384d315b20efc13f8b1f0c022c1c5c985ec84ff09fc3b64b1f93d211fc6c183e70ece)))) (q (q (q (ReplayFast.packedGroup 6 0x11213ac091012a09d214cc29907953b461738b049d9f0c8c3118025044a08a4755895712a23b0c7648855087610e45f88ebb03ce035c75e805318221f4c38186671d1222e4766c8090b6e123445d495192a226546194ec990b61adc35c88591d56089401283231d9208a411280250646199c74c8e8911722b8440487d50fb20b9c45d848d078a0d142db495792ae023c6194ec9963a3b242c585b31d9712344044ec9913e226c46e88c102d63b12763c989140230ca762c2e707993b0e755885710b21ae435b84391d7b34f44608ae111623a642538b1d11352bbe3118a291d7a1ae435b89e313562bbc42a8eab0646211442183ed0ca60f1c1e28bd9163b163458e44a78b16129c2d94ec186460d2c06889c713fe38761bb8c591c3a043275ec32310b610ec21c89e3135625ac7558e6d17e23aec75e81e69d7723844718d3d1d323abe0298702805f3abc1c08dcf005e2f4a4c0c3ed196100be1108ebb108a210c20e8895162600bc3a7877d0f86260275dc2211d761d1a75fc7c314dd3af642283ed177d3aee3e18e7c9d731ef45384eb7912a210a75ac02f0e993ace30f8b7c9d630aac3d04eaf994628a2755c32307e23a5606c834a994725844ec8c328f2f0a743cb882f19462afa3cbc29d1d2a1e5c7558abe9d5b0054008803e9d57375c754c6b30d4e0c8c6e78855152628e455d838f150a0dd41268ea49d4f25b43d04ea599c62ac274ac29d0f2e2a1455f8dd70d662a4c5cc877d1d1a2ac2747c7cb15c1328e62d8a868f2f316c3cb4bd985ce2f623cbc97113d230cc53343c18ace34ca14ece23053a328c5288a4f1482291c52286550b121ab4316862910b6215c1e087b91012399c3cb8a4a9c6f291c7478a4499470a7471b8aa919462a9c70d8a9714fa28c41c785891d293a8639c873b15c938ae36186c11cea38aa74fcd9b0e9938ae39f890b15c210e43ea885899470a7471b8a7d14622aa47158e9f1d42286406b8ca29d471df43a24ca38646328a750c60b10360e945364e9f86fe0e3440d860b14313a763be8e9b8f862a8a71bc29d1c5638dc51d8abf150e2a842c4865517522af41c78e958b662f4c745c4a515a539ee18387fa9c6f0a747158e231cf638dc6eb86ad0d721adc53d8977136e27bc54f8e8b15c2230469e88e11d2a3a5c74c8c470b6616d406c8b030a5e39c274cc66b0cce2c0a74bc38f1cdb0c8c7364e9594f627bc4db8977071e0c8c2c5858d113608941a68cb101b2035c2d883ef03ce2c0c749c5790e153a4632b8b029d1f1ab46eb4e379c6e1ab454e8607102e1df454c8e8d8f86373a745c43910b21ee43ea8e6715353a26112822918cd3a1e32a8e858b12311a741c3b906953a0610a874c97531e245d44e7f8b16163457e4e7d8efa29ba5e9cbd3196139ee51c8a2f0d5a215c3dc8e67190a28d273bc597113538be2aa8b04998727dc4df8b04853b38ac7118cc31c5e1a9c73b8aab13762aa44bd89f312fa27d45188a97154e291c71986c10d862a94671829d154539e63de8dce9cef38bc3538e2b1cee1ab44bc89f1153e38cc54d8ce315321f346e74e779c5e1a9c6618e2b1c46264455e898f139e281c5048a3b157e2a845288e330d561abc55c8ce315660a763bc829c9ceb1cf4739c595101139c60f3870a853b0c8c39b88090b2e1654737875d0fa2230444d829d044a0842737c24b048e2b92717ce2b1c6e26445048abf14ee166425d85fb1c5e172a736c3ef04520d22735c91d1225330e6618e2a9c6738cc734cd4d108538ce42282d905a61d343d087a5096a15a461c4e2b9c66380c7118e451556263c4e78a95150e2a847158a509c3f162432a85b50c5a216c06b81651c3d399e3cf8843108a2d0c72f4e65886e3802731c4a504421d2a730c843108a1d142a28e5f835e1a7272ece351cb71db41808e5984be395e10987469cab19542da4e339c9a38ca729c2210e8d39461d288209c9f10dc1bb4e4d8976392e3c487449c6b1df43b34e338b5a380c7118e33153e2aa45278abb152628e455f858f064638d44044e339c8a38ca724c923098d391e39b877f156539167018e369c871dfc3a24e418b3a12d42514e379c46375a71ac38f170a216c21c843b10ae200c2ef85e11c6200e424987530ab238dc46082251c6a230a71fc3090ff538d644d87971c6938f621d8439160938ee09087049c73059c57c4e258c2e389271bc1c31c6200e421c88570ab222dc69e88cf11ca38e4316870502be38da71cc3230cb6195c45883ef069e32c4051838d01b938de1dc81e7071a32c271ac0a90c6538ce4c88a09178a29da718c09701261c22717c69711422112716c9f1002a004400989109c570c8c2c386551012177c71087029c5312a4007891a9c43124c2a585b50b6603442978e209c4f0c8c4044e25874a206a706ce0d02d106260db80a9031205a2711c82f106a2a82710c4a91226247457e873b098d387e21c8e0e9c3b234c4604e1b8ca6210a70cc1e71c2f22944724e15948a1aa45214e1394fa29ec3548a789c2323840f34e0f8b121954381870500a622dc47281e7031218b2706cbd715c1382e47a850a97e31c145f8866716093826514838f147d381e1c4838514493816417882d14b1380e7018e05152e1af45454e058d5a1acc5444e0395562a543548aa09c030ca41ba4dff854e1e8a6fecaa70cb2) (ReplayFast.packedGroup 6 0x1acc35b86b9105e0c8c73889e7135e2a0c1c784371b9e38741bb8e0118b2002400580ad049a2b8440487bd0e8139c617086b30d6e1ae43118ed9130e271c21b83811b9e3b041f883ef0f9634f46fb88e11ce13b66191843704da00d401b837c84db0e3c5c2826c9bf30e34417885b087210ec76c8e6d023e37e27a8c22506993b66170882f094e3b72629c32307e2314a14cc7cb105e1a9c31182e100de261c4c48a01138e1acc54885a10d721adc57082990f720c8c3de8ab51db20fc47a783c49db32ad44e382e115c22f5c4c38623064637dc3858ed91d933d3c1e6406f81ae0e3435b86b9105e0c8c76e806f1d920d3214cc323057e0fbc5898c470c963b6c0ad82989dbb035c1c683231d2e2e141a682251dba00d4019812e9e9f0a5c3d04e17905e216c21d838f1d2e38dc5c28e169e87079c471857916050b8604b80930e1509b61c7882f05c209b271bc38f1d552ede6fb8e70805f0ecc0178b37176e29447a18e369c7f1f2c71f4f4d887610e45704e178e0a1c0c0f385331c2d3d2607e837f1c9f0ca47274f43976e00bc1d98b3714a23d0c5208a471e92375a7a5c85b087210ec41f8703094e0fd42998b049e93188c4ed89a312c61a9c35c86b70d66290c7a5866d0cde10dc42c8f4915c22f5c58183f5058a0f141e4833102d53d2e3598a430d6e1ae435389db1346258c41f83f507ee10dc42c8f411e931f646718a489e8f185477e4f4593ba004400a801312813d0e523866913b6268c4b1883f094e0fd41fb8f4310b2216c35c87cb1e813d0e4ed89a312c610ec21c8f4195c23cfe3d98b029e6739bc3ae4bb7805e2edc7998def19c13cf62b687f09e672edc0178f3d07023cca3a4c6690e913cce5db802f1e663cf65188993145d3cce5db802f1e6610dc79dca9707662cdc1f9832319c20f1c312885a9e7339b454b8439087627cc4bd89bb19c214e43328b0315c23cde3608bb29e6b197c6704f33976e0ecc0178b37086e264c78bc97713de3c5a708ce31094e1c1469e81911c213cbe2cc85ce9dff27bc4db89771dfd3bb63b9874693271964670400f8a1624a402c8993001d2ede5db8a3b07023bb20dec1bd015205aa776ceed176e3cbc0174f318976173a797ca871e0b166c7824f2b8c263caa796c1c70d622b82795c6531df93bce0df8ef29e0b338432983f3150e0c8c7824bb79dda188c1d9802f166e2edc5188437070227cc4bd8f2986460fcc67085391cda3c8c0c783c69e4719d445289309e3f0fcc4f9897b0646338458385390cea24cc7368058976f3bb401783b3166e10dc78f8a2b1e462edc42d4f27802624e25dbc37f0d6628b47038bb7146d3c8e791885a9e4b23ac1154f238d6e1ae465d899f12be275c768c3f319c219b41918cb1078a21641658ed09e3f0ecc59b83811e3d3c8600989489e3f3c74783885b1e373384329832307e61acc5c18f1b13d636f46a14f1b99760c8c78d803506ed3c1e3118ce10ca63c1c78b8dd1130d3c761c08cbb10b626bc4f3896f1e371adc35c8ce10cda39b45818eeb15c13c664f3896f0c462a0c1c78f1786460fcc6708cbb078e216c33686b91de53c5605185930bc13c3e5818f0f15c13c4e3e68aae9e2317f430b8a149e1f1adc25380531e1b19b470c87089e1723940f347958f2a0a7a784c023004200040974f0786460fcc4f3859b1e0b0d2c781c0c91e0312ec2e84eff99c219b465d843908760c8c1f98cb11cda3bcc1128b0311720f2c57088fb0d6e0a7c45988569de310e421d8ef09dfb12ec2e54efb996239b477cc22515f13bde2c980a90bc13bc67368b0315c21adc7784ef5896a172a779c3231cda0d2c45280a511ba05aa778c8e315c2014c0f387089ddb00bc7768ee515553bbe0dc87049ddb00bc1d98b37086e3b943c94eeb8f962162774c8b911f60a7a773cd3d19c219c43398e6d11611e4e19183f3078a21643c982970f721e845524ee58cd233823ccc799053d2f563628bd48ab315642ef4ee38d8a3042757c38f06460fcc6708e9719623aac1a58539044a03442d888b1116a226c40488d7118a1cf40b58965853e0f2a253c6b71d5d0a7669e84a715c100be14e802f12c93b863e18a489dbf1ef45254c7381fa31ca4b2ca4f12ca28fa76ecd3d15c23a6476e8edb0b693b7606a80cd094f22c4253890a9d8723d4570496593ba259461947978d663272017c29d005e2aa43cb8a6c92fb31ec29a85b68f2f27d44be8c3285d71ef4552402f853a1e5c0178a39157e0bac7618a209db7162c2c6890a9db307040f286ff02d616346234ed78b6e3b56252874a9d9f20bc3be8be115613b1e69e8ae11182226c4588e99094d3b0e06b838d105e280c4e583230c460d3421b8ec89d77086415b42eb94720e043118a391316280c41789cb023e0b8421b826c85c339b4755882f044a3b24761843b08722154170402f8f2e0a74175802e97a7036406888b1116a2bf44568247008a09c2175c82f14ee20bc5e9402f805e0baa651c61f17d92fc62c38a9497a728244c88c3285d728244c88c3314ed00be01782eb17a628dc6518e0897a70bac017838f1d8e29ca577c60909a617ca175caef19463b3c5e942e19d76079c5f8426d86460d3406b80d11cda3aac5c1885910b61ae435b826d1a7a2b8447088b11d32079c749426d85c20b9c175826d079a05ac46d8ed3915a)) (q (ReplayFast.packedGroup 6 0x3d4e051810c9e9f01bc55e8f1f14760e3c191854f1c063d3625d85fb165b1d342e7822116593c6616f82729d3b166c34285cc9c3f166c3428efc932710d4570479589761d32037c99300de20bc21b88590f7a2a943dc87a11d3a3b32107c20f0f292e2e67083230c4a0f1a4ccc8b911f60fcc1918e1e9327266478c89931dca28aa4c9cf19133201bc21b882f132628bc2cd899f13ae0c8c42d8bfb16f6216435386b9145a1f2c3e185fd195a2d044608a3309b203f45c5880d017e24e4101825506f93c763b987449e33266478c84371dca20bc78e4f43905e216a79dc7890e8d3ce61c68bbe9de7279c33482e09c3f2d3c7798e1e9e3f16642cd8e029e3716442ef4f1980de266437f882f086e0e0478d4f17804600941a74eff852e1ee43e5829f11f622e43d089fa9bef025c6fb4e1f8796089414f499980de00bc4cc8e1f1dfd3c461d28ef09e0f161c2ef4eff8dfe1acc549882f086e21643dc87c315623abe3c18bf69c3f22047578a6714d61ab44d589e3105e387a778c61f17693b761218e009da3124c2634ccd84423332757c82f086e216c5fd88590d4e1f0c5348a6f0b422b063038aec933326645608a9f1d4b1ab437f4e17871a314c7368b02958300bc560806e9a571ab46ec4ac1910210dc417885b0d5a29aa4ccc437133220bc5fd8a9310b61a9c42c87c31d49266621b882f10b201bc41783b30f7226642cd86851a56216c5fd86a71e22192462285cd0b9614f424c8df901da038c560817f011202047588d32933300bc0378881023e1f0c1d4899914dd1e4e70b864880df01bc3c98a3707022a9c7578ee515053abe5538a371dba264c54e479380de20bc76889bb12f627cc518838f1dfe188c7788a7d0f2610ec21c8eae9dff20bc79c8f3a9de316b41c786231e3d3b46703806f1de2267c4af89d7105e10dc42d8b7b0d7220bc65d8ed09de301bc772882f1de210dc4c98f1914f53bc6037882f0dfe1ab476e8eff1e2d3b762d6882f086e3c1a76cc74d12da1e92766c96d0e8d3b2633580d918f516be74485af0af21c0a762c1b706ed3b062dd85b70cce3a224a1c8b90f6f250c3db4e918cb63a42754c6531a9a0afc038c7050e0606dc7a1406f80de01c45548a31154e0e3c37f86a71d523b045188aa914320e3c1918615176d3aa63538aa7071e3aa4760ce03086e338c6ac8aa29d53047c2cd86850c9637e47804e9182be18b2715c50b0c6501c641780711bad385e0eb864e9c231c242988704926f24dc2e84e0f99f618ba6fcc19f016e00aa5ecc19f0ba101c603785ad1d521ab4353806f105e10dc42c80711c061f0c5ec40718d4e20bc1918685188a056c0384d59849a38025eccce315312ede2cd86850b9a24de0648c7f06951d061918d5880e331fc1e3406f905e01bc5548aa700e2375a14cc5b50b7614dc744407194fa28c44f9897b137620bc1918071152e1b043618e371d2e0a6432e862516063d345708ec510b10b9e3bf8bf685331624518838f13e625ec4dd882f06462c7440485b31c561294552874d044225b465887a50f4214143dc863107722162038ca31071e29f44f989bb105e188c71b80710ca610dc42c8b7b18fe09b6191834b078e0f1406881c117b101c63118a3114fa27cc4bd89bb105e0c8c71b8e97163a10dc42c8b7b0f721ef43e58aa500e207047644071853a2b8445b8bd7126e05ac36483cd0b0e083c404406f905e0a64037885b087610e403889d7133e28bc51585890caa311c7074071905e216c21c843b10ae09b41c6807112de279c4d78a8314f63a5c3e48c531e9a2c0c6fb86570e0501c67438df9153a19ac333807084db20bc42d885704da25bc4f389af150629ec1c787c91e9a3a5c173865b1d210b9e4d789e712de20bc42d84390876215c3e488b711ca0c8c3a08e1107e20d2a136c82f10b609b432a866b0cce25dc4db89ef153a0e3c778426d905e216c21c843b04da2a744e389ff1c1d09b67188e1680df1ab435c86b712ee26dc4f78a2f14f62a740378e971c6e09b421c8f4d116e3a644728bb685330a6417386fe9d1f1ee47a7407181ae0e34417885b087210ec42b83231d2e2e141a68e31044a3b7445c807118221f4c7448ecc9ab30fc4583474183ce37dc38446ff905e375a173c65306461a9c35986ff145628b42d0864b02b6267c4af89d70d6e1ae4417843710b20f341e382c305ce3a6457046ff8d661adc3538653105e0c8c3a0838d0dfe25bc4f389af150629e474b85a10c96056c6298e8f10b20f343dc87bd052e3562747cf4d0a722c0a37fc38d0dfe035c747809102653a3e1c686b70d72188c417806f130e271c21b88590f962b847368e988e831acc35b86b90d4e194c41783230e82279c4d78a8314f20e3c74b85a10c96056c21b8dcf1c0231641e687bd048a2b84479829e8e831acc31183230e8227fc4e989eb071e10dc2d083771c0203f41268aef13ed1d0635986b70d723b644c389c7086e0e046e78ec107de3a647474299905e375c19186b90d6e1acc14c89d712be267c51b8a2b1c0e10dc6e78b1d1c3a380462c80d7188e2b841a682051db50a6635b86b90c4620bc1918741071a0a644f389af15063a5c21b8dcf18a60ddc7008c5901fe09145708bd711e61ef40b58e71853e0f3214cc62305c201bc55d84370532373a037c6b70d723b7421c806e8e83) (ReplayFast.packedGroup 6 0x30425c5c5890c5909b6017826d000e10dc5c58f43133e257c4eb83f3064633843da86710ce62c0c41783c712a22dec0e08ae09717257c4eb86fb17163d0a160c20705820a7a71ec4c70bc52596104822a800f09b401789650dfe10dc30c8381000d2e2e1f9882f064633843da8b8b078e1ecc0c78f22800f3b3c75b8b8519c219cc41787b50ce222e447d83f30f520c8c71e83c512a2001c14f4eb7970a3adc767cecf13ee2df444289e29da7394c5a74ecf8eee1f0c4ab4eb78df620bc5c58f289c4b22147124eb585ae0c5a4b2c26d005e1bfc1c0843712ca2e2e1f9882f171525964b289ff138e261c41786fb1e5238f61f9882f06460f1c4a88b7b03823b9a4ccc7a9156925961f9882f06460e3c3bd8ce10f6a3c5c1a489510e821ecc3d4822512ca0f1477f885892cb1d0419183f31e2e20bc42a895711622664462862512c930ee33186651c7926262c38a2a84db09b401786ff131229d443f8c3b0c0625c44f8c9f114d130ee43f8b7d176f20bc71b8a6e93e31af45354989910a262430c89f09663231c36449f1886e3b3c40b4989910a3adc33b497d90ae32143e18aac92d322144b0c61917d909b61368a2904da28e4017896113b225a24bcc4a512eb03242db4957812e02543fd4951905e10e47754677805a25a2140c9570136027c1408734868b16642e6426d9d9a25f401786ff04da26245008c3b157509b6353882f005e1dec136843710b22dec3dc87bd0f861f2c55b8ab10cee28841a281fb0c362a4c39984d30afe16042f685a10b462cc2136c02f04da25424b8c67f1085254601786a712a218044ab8971005b00b475a497192d200ba4abc09b013e1cca4a8c97513da25a2136c6fb0d7a09b44b84919807200d42f1426d905e0e3c191858710123aac35e891912ae09b44a889b684db20bc21b826d0f7a21624abc95713dd09b635e86c50d8e0e3c1918b830ef620bc21b88590f9609b2498c8a9008924662c380d7189a16dc2468535095219e448c893092e30e3c191897913d225c46198a7a92f32edc4bc89f112d125f601786ff12fa3b32136c8c11da609b2766c437105e21643dc87bd0f8629c45e98a6e9ce3166477e4bb78c1a2eda4bec82f11062aec1c7877b086e2dec42c87b90f7a1f0c3e58ab10cee0d1454984d31dba1dc21a2ca210c36262c50189cb105e1b1c35e88c1153e22b4022826d1d9a2a12136cae111e62f5c74b838f0646161c755826d10122c0c4be8323068a0344138816b041a39c233bc67705ce2a4a33bc38f18a6262c50189cb0df61b1c35e88a715c224cc70b8f4f0a6a2c6433b4f5b81ae16da7acc30708f13d3e35e8a9f189a2a14782c60d1d9b19ec2cd8efc95db18045764ec18eb6200c2ef4ea98f6a3a2c3d988b09d1719bc1fb883e9c6f10dc5f0402f805e294471b8dce9c8f1cec123875c9c6f1ee43de87c3149629245e9c77f13233b343d049439d1a292249ac64b1bf2174202ac7c3159e2922017c06f005e28ec1c0805485331ea455c4055955601547728a8680ab28ec14c8abd169e08843c4805485333384555838f1dca2a1c7828dee805f01bc0178abf05321b364408a768b5f22b445a454f8e0606ec385429980de2afc2a785af155628ec55e8a871c6e3a5c503898f064600bc44789910ca60a643ff883312690a6651d877b071e250c14c86cd1c8d0a661c78a07139e263c14c834c928728ec503898f1d161b3449ac5b30a6e250a366c0d714461a9c50389cf131e161440185870b12162c54a8ea90d9a15e45e98ec08d9b2a5451186a70e1606ec0f388e1126a1b342ab855b0eb63b06559860915d93aa61128e891cfe15e44708ea89d170d3474585ba93232afc4c88a3a9c8f20242d98737094a390c5594991871e28244c883231c8d3aa638581bb03cd16be03785af005d23962c485b28b5f2aac51d8abd150e16bc71b8e97071e28244c883230766223c75488e50ca619544258aa107da107445085a106920d2c11280d11d8220cc55c85170f4a1e7c324864f05fa075c3708013056d3b0650389cf131e3b0455c85170f4a193c14b815b07952396503898f00e21c143818579114a23940f381b906ed3b0676087030af222c473f8afd1e9b1cf44044ec18cce16c445a88090e7a226a754c88f155628ec55e8a870b5e38dc74b838f1412281c4c7899106462a5464e80710ca6391e42583ed11422cb61a4822109721d322d7ce37071e281c4e7898f0646035c79c834d07da3b042d78c6b188d153e0378abf0a9e01bc55e802f165a21047a74b2d80de28ec1c784bb1e3e0c8c49b454f80de2af4017888f157e153c0378a3b071e2aac7238e2315423d3425d8a230c2a26445048a07131e0c8c7548a950b322cb2754c58f1d223aa42f04f4d80de28ec723838f1d2e3d327abc4bb1ea93d360378aa11c46288c51d8aab1e9a2a542cc85ff1df93d3650389cf131e0c8c2c78e91101217842ef849300e2195c42583ed06963c5477d4e9f8212226a723c38f14122644191868510961a142cd83ed11420d2c25e80c90ba1153e0378abd14760e3c19184bb1d3e01bc5558a3b157a0e3c504811f00963a5c55f854f131e281c62984bb0646212c32987030aee15e402c89291c8e2a542cc8f4c9c8f1c0c2b988350b1e177c4048629097e124c27e8e470a153d562cc85fb0b95153e55f854f1541))) (q (q (ReplayFast.packedGroup 6 0x10f43e5885c85df10f43e5830904920bba69dc15702b202d408e4b7f9a7627e404f80990efe2dfc280850313d212fc2528587013e026c2ef86a70d6627d439686530b6534ee2ea8995013e0264047895520f241dc83d89e90b0e32742ef84bf0982130c69d8501094a1e342db89d91e2a1f0c42b885d0ffa070c799507b897634ec3e18ec0a0ef175483b90798ea2027c04c807f0ee63df283bc6b313ea01ec03e807f0d7a38b404d86a7013e1cb433d89e90b0e19fc50288230ca61b143638995011e25542d984a51a7616d441f81970a6e0b345818ae10fb21d841748d60a0eb03bc2e64f7d8a023df42814d5b813a026c6ad507389661e7c2b684a2a0e309dc23c506f882236322edc8070bb541b642986ca98d31ff4634506b94ca347c52f5069803203d2833c33306c24196206840f00cd418e41386590d5a18ba830c44d0fc621c216fc2df1dd5417e41f87b307ee22c282ec39d073e012a73bc5991ced416e2d486e502f2192a73bc5fd0b9516562ca8e76a0b30ccc7c05057833a060282ac8431a96414e20988449c1b18cc31481bf031e3832828c25b0ed1413e225886ca09b21dc825c7e7089221aa824cfe90656226a60fc4371b9e0dd43dc8c1e9f13166c7c48c44a08f27540098015002224fa822c5790cce4072821c0bb01ed41060d5802aa07f1eec525503da0760dd41bb824d020e286a81dca8d1ab2295a78dc365017635125a6c4871e3500b60168b4c9cd300b47344f7f805a3dfa767c02d1d9d2f160168bc4982700b46094ead805a3ab2600c02d180138ce0168e32810700b40414dd3805a374a040c02d010100f6016803c810b00b4042403f805a00fa6f1c02d1bc501060168040934b00b44d24d4d805a35326a5c02d1a9535160168d44986700b461948a1805a2282589c02d16252c6e0168b1a80cf00b40335039844e2c0a81bc1af03460f9a81ac82d0d7a215a819c61500553e1e016803d00823e1c5b1801c9f0f00b47c3868f1296021434b80f30d0a2444329803d008200a42c786a90e0a07848159031190224fa818c61502a13e1e4258f8712b140be29e85209f3f0b4c7cf502d85ae0c62814c1a102fd3f2625e85d09b1700b45ab8877128e106c0418fc9124e362c81390291cf22512815c1ad0d3a17242e384faa05300b442580850f4a14fc8148520a04f0b4415b501f805a407a6c5c02d16ae21dc44189471f92249c417841b204e252c01e804106c2202c60b8dd71b1600727e4d02716ae21dc4a388831296106c1998c071f920d8a814c02d011a08fc5894fc9805a03241998081011a212c0d69029086240ac5fd885b1f920072815c6530ffe20b448886850b6a2572814c02d06662f441f1818105a22c4a813cb571106252c43b894708360e5c2329029124e212c016833317a202040469027034606041f18b1305a20d9a814c02d007e010441784371b9e2f843dc87711279409e0168081035a03d43428911030220b43568bd11bae249a812c1a30301408e1c2832106913d762a68f5ca0431f6c3b8501f8f721f0c4d2893ca03b1acc381501b8bc6155c2f05019820a17840dd812ca02f041c09650158c322df2809c7df1f2d40463ed886aa01f1af4642500d8b1e1aa42ef40d387f6034c1a8500b8cbe16ca804c88708f9400e2c79002a00f1f3468950058ae613f2801c6bd0bc140064038c469fff20b435e885a9ffb163c35485e09ff719a46444ff9910220627fbc5870bc53fd639c873b11353fce3248ff18ade1e7a7f7c7e10dce21c27f6c1b90376216a7f5c1f30e593fa6196858d10113f9e20883669fcb20945b44d058cbe34127f1c5890cbe16d2797c5ff1e5d3f865bd8e1c9fbf155c3ad4fdd85661e9a7edc30308b13f66159844d07d53f5e43f89709df308a477c4fd590ea25c27e9c7bd1a253f463c2881c9f9f216c5bd8b309f9b16844884fcb8c32205a7e4c6ad197224427e3c25f0ee11f4e3e98d3c9f8b0b342014fc3887e0ddc0e2885a9f8302940b44fbf887e040c1bb4fbd8d0a3eee2cd85d09f731ab4416885b0c5a10c40ad83e49f6f100c452890688bb0d9422e83668a1312242844eef8d6a3bba7dac10b0bc10ff6452890707f93ece37486489f63112c43e86df10d93aa64148ea89f5f111c7d6c40b07c53eae223886c9f5310141f14fa785ee0c5a5a4c82f08762d22602c7c918093e96441884496b7220c5ad45318a5e14c46444fa38336065c63d4fa18c1217c27cfc3d5056d3e76223887d1a4d3e6e63585b49f3310f462c88589f2f0acc3d04f9583f612027c9c1dd03ae0f9a7c8c24d04dd3e3e04584509f1b111c43d886c9f170bb45824f898ace193a7c3c41b08160cf27c2c1d103fd0d162fc83449f07093439c8e9f06f13e06077836295cb13042618ae49eff10842118066969b2114421842108462d32609c84510861d1c0d78c129cd3104c7344f7d892e13727bdc6b11be53de61d18a769eef0f9416983ea9eeb20141a44f73908e20d452d4f7190523dbe4238a5a9edb27d4009801112953dae01c8b031ebd3da6404837706ea1ce407f810315cd3d9e1f9834a9ecb0e5c6034f6390fa343a7b0c1d3022d3d7e2ab8f5d838e2b827a7c37705d20de2794ccbb10022c7a78bc0cb064e0d2a77fc78d009213fa57fc73715fd3b9e3a185469dbb12dc7aa4ecf8026005401e4eb78d82) (ReplayFast.packedGroup 6 0x2fa4502824d0bce2754304839702ae429c07e89e10ec70ca41bc45e78f6a1ecc0ca89f50cd2179c7238cab10061ce463185b48bcf1ed40ca89f50cd2265404789550f8a1f1c3fa87030e1606ec0f28f40893f2794046809f0efe27e403e805d13da127c3dc87bb13fa1e842f384bb0e9a08dc15b8447080a356c6288cf506ba1d8a2f3c9ed093e1ee44f2808d032a27d404f877f13f21eec4fe87a10f8e1f143c689d9132a023c4aa89e90b0e09342f3839713aa320408386b50bc60de446084c10ea6200482445e780fa017485382b7043a08dc6a2874d09e241da24fc9e5011a1dcc04f877f13f21e344ec8995011e2554723824d19561d844028f8309860de41ba81c3020e23044ea8433072e429c4f0409f8efe27e40ca89f50f1a27643b9807d00fe28243f887c3013e127c86789ed1a4a34244fe8a05210a42da24fc9f914121f0c500819513ea027404d849f13da1acc5bf8d0910ba18845028431072e106c23c449f80f601f403f819513ea27e450487c319fe38b465585a1182a27e450487c30ffa1cdc42b90bd13f9027e3bf89f914121f0c03f807d0fe206544fa807b09e22dfc4f68ca519fe421c7168a05093e3312046c9e5032a027c4f690b114122dfc3a284bb095e27a42f3862118ca161c0468397046e25e2858c745013e27b44f28cd517d2420e8648a0499ab12ec02fc4a5032a016c02f90830d49179e4f489ed13ca06544fa809b01322dfc310839701c242c40a7409f813e12bc6328cd51019027e04f80990bcd433e2ea8ca51ead43361948fe4a19703241b14cd5983242822f3c50309fa179c2658cd4a1931d1486484bb13d125e63a5897906c943260ca89f51a5f19a46974d45802e08dc6a24c7f98fe0d22863c339101943162cc880c893f168424f50838ca632948429082a1870e141a550c181960d3285fc221204542f603e807f14121fc43d0909d0f3d42ee00b802aa1730fb481150b780fa01743d0884b0e9a085420582b6a16b182428150b390ee102c62850b181fa1e5a857c0d707060d2a856c6b7182142ae077839b06c942a610d825ea14f111c6ad47638ec6174247cc5a111f1429600b80f8a11706544fa807d00f601fc3348659211627a27bdcd3d09863dea851c44710d52fa643b8be8a14316942d1808ca0c70c841bc4dd78816212a24fc8230f3e1e8424f909d10b6375c2188af113c1127e0ad819513ea01f403d807f0a0a418c24f8e2c961f0c84587509f803200aa84ec19513ea01f403d807f0d4e1ab4716849f0c953a4e29c8e92893f147c24f508b8b3638b2799c6550e0939c60ca802e99d731fc811449f80f6016c24f8017056a05fa24fc07d00ba02340be82b6854716944064195854627a4306849f0136027c396819500fe01ec504908b1ce21be20cacceb032933d603f805f0b36167c2ce852116760232624c6650cc62c0a44ac2b705031fc43d0419593ca33d4502809f0136127c39888950da6282441182a313d20a042fc89ed0d4e18444ea885b0862188c37d809d011e2554624848106fe1ecc3da8f230332065480b4895854627a414085f913da18444ea809f0136127c39886a700fa01ec03f8c8d1c59127e15189e90cf6127a151c8950546027c04d807d00f601fc2c3858913da329471686050d9e1cb244ac2a30c362252717c85b0386178267dc3851e893126411809d013620fc624885a912b33ec4f2889514120a8c67a8a05013e026c04c807d00f601fc5bf8ca50e5a422c3538e2d0cbe16d4064815910462654047807d00f6255403f837f072e3d141908fc3107e1ed431488571e660fec7174cfb99ea1ecc5024c9b8ce620fa463c15902ae02d407c489599d60a8c30d82808aab33ec31442a38546027c04d8c9b0d4e1cc444a8cf5140a0a8c64d86a7013e026c3988653093e15542c389d50b66041c2f184870b6a035431186fb011e2554500838b118e20fc29b82cd2137016484cc91b0951326e64d8554a12f16cc3bf88bca0db1df440c4d0388b208641f542a38546340a46cc5a710190a8e4ea838b19ea281446c86710ce615542c382a313a927763e582ef887a3582151c1070bc6320467a8a05011e25544f282a31e9e2c843da8f6a85470ca44f0832113ba0cac083901b19ea28144ca808f12aa21f450487a90f6a41b445c8b03188223ec57089d905460bba365c8a712761b2a84ac7b5160541b608286c70bc115662ad8558964b16a45924d07846e0d9a463c801132a023c46348d999ea281468388d8918f041c6408f4f1642406c0e388c720d93e2e3ec8d6091b315542c389d519ea281404789550b6a16cc41f80d5094a14dc166805912361d146758a090ee612a43bf848d090e23622aaccf5140a3e2c2aa8d079046341a2aac9d5194a27b467a8a05132a027c04d808f00fa01ec4aa807f0c021cb435386d90d9e2824716865f0b1216d406a85b31a0a2e2c314885710b614ac2aa4f8b93da18041404555859a06fc2aa8f8aa11b03d41b34cf599ea4232849c51f0c9142462d5880ca11f126c406508da11a210a845c09f0136422c396508d8cfe127a845c6cf16fe27b2844c1e30e09421e20d884aa10b1a1424f5083991227a2840c17d07d141fe0be864e98a3027404d8c50a0fb36ec12f4b0d81822c3283dc6530b6941e61ae8746a0ef026c04c807b1a753d461928f509e67)) (q (ReplayFast.packedGroup 6 0x21dc47750ef953e3ffc55f50ed80b601fc0088015002601043b750eb8e221a6a874c05b0d0e1a0c0334f2180b600547904d3f80b61b9c3748d3ea1cf093455150e58b4a045a832c05b20c9438e2c385b50e0a3c540c8812103ce036c46588e2a1c31acc2c386691a12208c65d8705188e129c42d8fed05da27e286fcdbf013943762f685f70c12045a86dc05b082a104c1e980671626145c3264f2780b6005479350d98ad2435e2d0865111f2192486ac1a319e9434e05a81169b0307746c050d18eda1d9c867c30104bd432602d868d0d22019a5aec80116b942f6341864ea16f42cc2d485a7129e208c4a350b3a1622afc4138aa0a163208c4168a9ea14f1e943cf82fd056d428602d801300220054493509d85f60ada845c05b0d123dfc422508580b622046195083874635e283bc565093a1482839c01b0a360ae2824c05b0a2e019c340816f0c950576581890b019e05740594b6f8f0e2dba81fc2311bd9409e19d8339128140063f3887099eb074c67a4fc183ba3d727cfc77f0ed13d9e0ba83e89ec30ab43d04f5f899e17b27aec1d50c953d0602484fc9e1f07041e64f0383f61cca767c7a914953aee318862903823f0275bc44b08923d12756c58718bd3a4608a80809d1707640634e898f3a194273ac43706520df2738c10f010102be05781689cdf09641484e218c0617b26f3c2d907c5356e1948a3c9aab14fc2914d2d8ca219240d1817e99f701843524cf5817a05fa60ac05b10da30544344cf180b600447674ce7a07e29223a4c74914fa197c54b4cd5822203e40ac4cc59986194432481a30a861a92661c55d0a7603ca653c1130be132960d5842e98ef0bec3d04c658dd6318e3f0886898a31f8c4354c2b86061fb260fc05b00260054008894e982b07645744bf580920a525f4c30100ff016c03f4be78652307a5dfc8031c41001e13380068fd70e445df426d909e09b2037c33f00dd1fa602d819f00cd1a7e3f4808b0fd51a6e34d80630d3d2dfe4118f0e80e338c40384b5d900a4122003c84f000d2cfe3bc8caa95cb00e45724a0986463d9a136c33f04d928160128e8880df213c0374a0190562da24fec0371cdd1436286907293f3024c67849f592fe330a4f6c8291d1527a641a8e9093cb20c473a49e18ade379a4ecc73718ed275604b8f5c933b20b475b499580723d7a162c82f1aa9083e162820e93230be475d4979843a3e7a4aac215204d179e05e8f608abf1ea4556449f89fe157c281442d80b6004c0088015127909fe02d8013002200544ac41959856027602d8011002a004c4d2408d80b62fd203fc0131d59017e334805e80fb2a1455f8797152501ee120874c80bf20fc3ff85b280b701fc03e807b011a3d1402f805b0706275202dc05f06fe016c5ce8a0080bf01fc03e807b011a3d1402d8a011a5a27a43c489e500be0e944ea832101371d1c1108cae8133102c424405f80b628043c489e500be3fe4502405f996627b43c490c880b7016c4ec878d00be2b2c4f4405f80fe01f403d808d1e8a0e144f2805b13b21e3402f8a050132194c729807f00fa01ec0468f45064231fa04cc78d00fe01f403d808d1e8a027404c809b04420a543a583a1094a345c4ea409b80fe01f403d808d1e8a0c8404e809b093e0d341a489d501920fb41d08d6519ce11e202fc19513ea1e3403f807d00f602347a2809d01360264334805f064210b44ea83a1052a0a4c1108243069a032413f8d64885b01fc03e807b011a3d1406b8caf1cc616ea02fc07f00fa01ec0468cfa80b7016c02f842d1409127e03f807d00f602347a29001195d10b60ca89f5159627a4334808d04ce1d1c3a28ca7094a2cfc2d9405f80b6279402f89e104ce10b43a28cd5170d10b60468e7080bf2794859840b00b610b44258745159e017a216ca0900b6099c046807d00fe27e43f8809f132227f204fc7c3011f1dec02ec7371955016e03f807d011a099c4f281950efe27e402d8a090fe200bc3e189e1011e2814205805d194a212a047c19513ea1ea4684882313fa27b465288570f421e7c84e82b5214101760ca89f5011a34945bf89fd09e2267202dc05b00fe01f403d808d1e8a0e3c3bf89f9032a27d4133880f13ca265404e809b0132023c4aa83af049a0c841bc837501fa10c40e1805d140a21dc859847f13c20fb4736843320460d2c11280c901460544818860913d227b406c8ebd0b0e2b9435885de80bb01fc03e807b011a3d141c7877f13f206544fa8321049a0de41ba81c3109e1dcc4ca808f12aa1ed402e87b312a6391c65587610ffa1ce465d8059116a2c0c4918f831212131403b844080bb01fc03e807b011a3d14191819513ea0fcc6708ee50696194c8458f0313d1016e4f2809f00fe01f403d808d1e8a0e3c3bf89f90ee6265404e809b0132023c02e805b12aa0934190837906ea03f421881c308f212041f6887706960d24502842d0192028c11482250766053c3d9895313aa32ac58f873915f1027e046877f13f206543b98267101e282401787c313c2027c21888590ffa32aa04fc195013a026c23c8be70901023624f8a01013e02343c685e6811b127c04645e78712276224fc09f06fe1e2465989ed13ca2d74841409f93ca027c5ae87890732281465990c913d9027e4f2809b0132280404687730f1a1dfc4ec89f9013e127c8678c1513d2) (ReplayFast.packedGroup 6 0x4786540873714fd476e00b821f057601840bf864b0b0a476a8efcabb156e28e455891dd8f76023a8edcd7d237e47663d48aa4a3af439c51851d58b4217b28e6d1a9011602248e6845aa3a7228442551d194ae161c52a51cf89e2138c2f651cd8e8646a40458089002e1b9c8e5864902fe202c03084e309da1dfc3c685710fc20aec8d951cb8dce19328e4c82310562ada7c0c3971f013c4e7898ab4a38f2afc54391bf1555438655889bf154629fc52490e11519471655f8a930d662aa28e0caa30d662a328d4c789235146ee3d48a1ca367098c10f51ada3822a52412c823104a2ae28d4c33919ba46b421884a523521b842b386d11a6246d43bf91c2a35346b421884a5236646ec27884e309da1dfc8de851d2352470e8e18abf15262adc6928aa8a38744248e088231ac22fec4e651c195563fec54351bf8cd216ca8decd310d3e15c28ddc339197146e610f878d04c546a6395872d08d646a28dbca910d662a9a8dac84b1086102c44751ad8dce46cc3c491aca36746c42879100a36319341e9884aa35b0ce466e87430dce0ce404591ad17f21e34131821f07be19342b48868a35f3b3c52751ad8e861b9c22383390116218c448880d0b0a168427884e309da1dfc3c684b90e5a15c413181e10a3a087c1e882a900ce06940fb8367147e29d48d68aaf156a0c847f251ad9c12299c5348a1101ae405a8d5c66914d946a628791a78f12440444451a5882a019a8d1c6d5039e1cb27b4c5c31df93a867b48809087a3a828d0c24d18ad467e223827ea33b2b9c1ba519b859a2c128ccc5170f3d3d9e8328f66a32f07640e983eaa32b074c05e811ca3272ac432f8a98a127169c84949938866264a8c8c23d072a0da28c7c24b0fa21d728c6c6db0dae454e00991529fcf0ccc7f3518b8b363e24699864e9b7b36f42e8518980ce448c8945187845e39ba8c2c2ab0f49460e2a2912286630cc440451818fb621c28bfc80d066a0cdc020517d8ece1dc43c0825ea2f7169408a85f6a2f312946455177847a45d63c08746a2e708e41b45171832227e28b7c0ef1e5d38e63c0876882bf057c71c516d8ef628c28b5c7a914bd45a63da91678f6627d28b2c8d702d1458e3d48ab09ebf17ec7af51618b9e26f4015515f8e2a1c442e5515d8f52293a504c0d714a6282453a515b89b201028accbe90ed9455e3c0876ca2ab1ea455f5153802200544a351518ade07741818012a29f1f7c3ee8cf0a29b23ac45a514b8f5228d28a4c51f214d451e3d48944a28b005400880130039450e3d48a92a2831dec519513f9152011a89ec89110d944ee2af8ab0a2731f8c2af431985260a4416a8318a26f2f7c033513585aa0c5a899d109152544c630890c90b9944be11b8364a25b08fc3a64dfb9bf6168c2fb50498daa4122895c337066a251a3e9c7d50fa544a60758362a24f197c318512586360b6a891c419082e019a72ac5891ca9447e88f864aa243166c622911f8c9205d428b8066a23b169c2d4893c995b17f4656511b882635a288bc38b14210f26419883114b10cbe1e683c9065e0cc41fb83f515f12dd643f8b74a22b09b45214c49846e0d825b0c8811789260611b874c8b8716642e18a9513022a4c5b08a570b362a244f589b312e630ee41a895118923cdc21d87b5106a30ec888cd3d20bd31264a887b5106a216c5bd86c31a7a2b84624905e8b8744542cc859b15122d8452b88350b3e167400e8585222e112422580130652170c545887d22221f943f09119951a2da454745c38b322604549859b15122d8452b859f0b3a007440585c2a22f44542cc89811526166c5448b6114ae20d42cf859d003a202c2c283291012445c54585c38cb22e4467083ed148608dc3a685c306cd445e43e911110da15bc36f80130fc6441c5478737151944562cc8a68a227012c27d42b18562004a888c86910d6077436e84490025443e43b8bc4a21b211443b802ea2170e145214c019096118442149818b322d8452b859f0b3a00746008237148608c4516838f044208d46a6898110953006600884b0b7e1d32883c7e710d530062cc8c01083e29a2600c599180210745344faf9f5e10842118c009f5f202c1b385c11095313e1f481d503012d86405859b0b3e16642ce801d189e2d845498faf0e9a12f488391098f522a3a883c2b50f4234c43f08520a20b102420380669f5f088410a8237148629a422390b907c52d86627859910162d847d78a68a2071dfc0ca5101909643fe20a90fd8826019a5b0c5990b3e167400e8215055235345b04c4f8b322a546278a8f190a43f478f4b6196c2300287ec5990f522a4c33b8a68989f166454a859b151220b42cf859d003a202c15a90fd0862313c42c50fd803a0ad41f183eb07da06840c080891a6240bc3a68221046e408c52150fb908a104c6a650f986c21c341b3505d85520f8a5c8c623136a2e4202dc05b20b9419e02d9066a0ab016c82a402d80b600b2734c05b1cd13dfe02d8f7e978b016c5e24c1380b6304a600c05b180138ce02d8e328027016c009401180b6004200ac05b002937ee02d8dfa9a9b016c6a64d4b80b6352a619c05b186519de02d8676986f016c61b48a180b62282589c05b16252cf602d8b3c8097016c0254ae980b62ba2033c05b00cd43de16683fca04b0fa41f181d5204943d62c38808a1e7162c2c68ae6a1e3))))) (q (q (q (ReplayFast.packedGroup 6 0x15a4045845124f721f443452538a8a475493c868100ce48443298431094a477c93d8585101649fc41f83ed06ce494a93fca61156a2abc93ec32916d149ee9359211086212948ef927b08a221f4399846303f6117c1b4927d152229345878a1ea4fb494c41f527ba4220bec17a8ca905b549e690885450ca610c425286a523de06b40d181af23be20fc929836710160cd419b92250ca1494e703903b1912494c1f98a54a3cf0cdc22e51e3802e087c08e831f066a05448f191d123ce35f26d6c2ab1b5a004a93bc3f3147d49d67048a72a4e72c5c513527194c62ac46ac8a38a4df448c1b151f5a4de17d469981d923e949be2fa8cf50ca149b624c8456a4d702240ea92699a66194222bc4570ca12f8e5428c891525115e0d181d502fd0f4e1e9845707a22f8a920c7f124ce1e821e8c84b082610541e880670a7a1e925f1c3d323f2115c5f18431248249a40ee9229095e251c4a7882324c949a692083d323f2115c5f1843121262c949138085128e253c3bf8d9f0859490622b83d32482219c3cf87a10c82499e1ed880ca4bf41941b3524197c60f4c22b8b252126111c4ac44578976115a6e0c01124c9115e1e991f917c612946e081dd13c212e49208c1f1086474c22b524183ba004400a90a10d4e10c4414925f23f7004400a895d0dc61b4c00e8ffb1ed937061e991f917c6129484984f109c613b425c92271b8200f42fa91fb23a625626e0c5a91b820042913c1d5010216a432551fb92ba253c042801d0b0e16cc3348f6d0e5a1cac2358958a363424c4ae8085228a161c252864b02fe13c4276819d0e5a490222bc86508ad3006181879e87a72f8c3a191fb18020f4c91388431096104c20a840b00ce14f48d8886508b1489e60092270b36498c8c55265981e251a931c3dd101949864a38945200e24f2927c015247b451c60f522797c61d0c60083d323f610c49138825247a1a9c927525f90b6251a91ec825164a48e42d39219128e25140208859200e1ee48be842ca4732c949128648a44f111c91343d381160bec17a91a91a6641fc327808307a605d42599238a45300442b3907f8b5241fa913d1fb094a113491e844d23f62c94912921b04fd30069148c01244d497642d9200a4b72adc5588d1f1471496641f86691af9495692a9257a4a6290a92ac32104da297c8e88b6914b9494e51e8a4b1482483c5245227a44e47ec22d808b1a662f8c8d484310c921a9c928d211249f216c926c299157d41ae52e906b144d480653283292401492e3f7809c9dbf3b7c52852498f862972923cab715fe2ac291fca61157a09b45265227a4522f8c25d844923f648fc913503ba07628b2922caa3154a487c5185243a2460d9a91fc5851016169c2d49219244a253c014803d124e257419484a5247e1b4c920d1bf1ed948fe9088743094a19348e6817f034206741b384f109da1dfc0a8872d23c5489e8fd84a5244e48f6373923b8da61b8c00a8011183e3db48a28ffb12b948a69148452a4730b6c033511594c62afc1368a4e9e13445452b495b9e12256a914d1fb17c648a425a859b23162034061808308a148de2d385a9246b451c4a75229a45247ec37386d31a6621944218be3094a48c4406864f018611442578082a467474452b8c81141d48c62c285a70b5248be4a7895d237e252a8fdc0891a6647ea916c02f14c92e165c28966a45729c48038a6ea4532f8c91485a70b5246a40408450a453192c32481d51f1e34ca913c80d0c96192406192259a6612640425223870a2942910c39b06c53f1e3c28fc6a43f093457f521d958629ca90dc6e70c9248662d385a90109485e0ee845aa42b068467a5213a42620bc4158a5ea42729944198ab8a39b02dc8e652119bca298c4198ab6a41f0ca4906c58716d146a62d385a901052f8e25d91a917c61d0c8d19207002605ec0ee864d1a660ad43d0877f0fe1481e19c82ff23930abc10f51a3889a113c0094825904a47225f1d1a909da138c27984f1094a1d0c3bf878d09721e245f18d3323f2004c8d181dd23f2004c0ea81d9086217d43258585240e114c8e991c72412482e59b882f14c5482642d88590f864702903c80b0b0a47e400981cf03b210c42258263043e0aac3ce806710d222444258f7f07da06ac51f8151240b480c5418f5b143d480e1908e09069629bc8ff80d7162e28aa8ffcb17141547f65308a550fd6283a8fcc30318ed2f8e21891f923fe1a9c0ee9151002602343cf82fb043e202c18f83350c9e056c0d0819d10962f8c8fe885b240328ec55e8a51071e28ec58b8ab297c7077421884490da61b8c1d58d3b23be28fc6f291e317c647428ffc64d02de004c04682fb043e202c32451fd966e47268e48abea3f347e48fdc1dd03aa19328fcc017002602340bf82fb0c9e202c10f51f7811247d6045845aa39b067c0bf51a9a39a166c8d48089002e3e240bf819f09e217328f9c32317c5476e10d880ca39b46a40458089094a1d0c8e685650a3a15a42ae85671e7613c4279877f0f1a116c8ea91db0e5621f422851f18f5229c28f7cab523db1ea455d51dba3b62e1c22851eb82aa055c0d280f8a3d31cdc3ae51db802e114408e826323be37948ed880b063e0cd432588691b6e11940aa91e3100647448f38a81150629fc51587bb167d479e2c38a8b23cb3b9452151e3901247848df8b2b0b6d) (q (ReplayFast.packedGroup 6 0x1932965c79f05fa1e92964c7c3258f1bfc52e52c5a416215a44ac013112937fe3f18dfea5874ab4041422d845a087a818d03102aa0e840ff52c1810e1fc495152bf810e1fc295ec7e3054e1e8295dc871256e192295cc23906c14ade2b48d32a56b00bc52952b394ca2afc5288b3725630fcc1e552af8be602d46f152ad85621e82951c16f02f24a8c03352ab805e298c5328b3710ad4aa6324928b0c9d4a8e7588080a51b2a9c54186692519356e1908d5aa517075c8e65275886e298a933c4f109da1caa931c01102fd49866c1847ea4bf1f0c3de8aaca4a30e641b142bd857a1d0c79d42bd895e0af2920c2fb05ea0b6a90bc67f111e2112900d2630ca147fe15687a4a3ef203419d83391bc547562f385f4857b12ec15e51c38dc60f4c5748868a0a72a4c5278b0f1441118e19d833912b1116e37387e11b4d0f4e37191d4879f0ccc92f42bd87a613c415e8545094a1d0c27984e309da1dfc3c6845b079e1a040338463118f47e415687a10f4a14743f844638cfe1a043298431104a414c91891df1c0e4804767883f25160a6442d86a708c6470c0fd88c6a38716ec1a080d723fe286a829c67f06664194833926106ce118c44491f707610f3e2a284a520a60f3c40585a10b5218f431d8635238647e4698879f010a1fc28e1c65308621a7c8e185711626104c42283e9111e0bec154844525450f3e1e791f9250a485c28e87a507be194290bd1f924810f3e90b8b13082621144478469079e203290bc4312462381c32986a5110e477c03081ad035206bc9009217088603f418b8151075e120a918cabd156a401c5575217a51616cc4038376a40348ac14c50538a8a0ccc94490670d4a00b4232888e90cf414c589445b87a61e343bf8743057a1514252844d088e0c6c5d6845b10ce1a0403382ad079e1e9431d880c90cf1134223831b10ce485c900863b1a6248c290bcb1321b60ab416d5201889e111c22686530d4a05d4328851d234600448a2895d0b0e49e21e7c3db079e0b6a8fbc1490e65116e2238653094a116c2c2927888b71134223831b086212945a3845b1626104c93382da88b7194c22d4bad8dc64a4a22dd27523be49e440387a914de2c5c51a42bd87a60af48fc8bad0f12116a5d6c45713c2077400a445b975a0af48fc83d308b618ec3cf877f23ee1fc222dc3d3175a0af48fc845b0cf6485c928445b87a613c45d682bd23f2194c21884a509c61dfc3c6928508b607642fa92952402494c6448f08a537322494ccf0915294a1631b879f0ade1fc2928cbad057a47e41e984bb0ca6129427884e30f1a116c0ec85f5252a4a125d6c2bd0e860f4c4338f3b17592fbe43d8bee90cf18dc433879e975b0af43a183d30a8a194c252929308ae4a64340867b00ce13c4276877f0f1a2eb42c285a90c761e9415585b312b92eb603391f908624a6c5d6844b24a14a9e6708a40a53f29846708a4c975b47e45d6529ba52a1144781912308c60d841b4833701e94a661e982bd08ae12ec94c4bad9b5a203419e8d11175a004222bc5a708ad4a6694982bd23f21d0c1e985450ca612943bf878d25324a7c2d4863b0f3e1f8494d844b254b004c951d145254332244ae529fa3f21514329929b089649fc35281a30ca2147400980111e8a428494ecf6d183e3b944ae529b88621294928ca6724ea494294cc4312532202c31d92890f3e1e94352806710c60b4c4225299901a272418f8337127a252449c929787122c5a94ac80d13920cdc04044578032147c22b529389e2138c8ea42bd895e0af2947ca3b14a23ce4511526d8d02019a928cc8920750af625d82bc90cb4a448b542bd857a07741e987430a8a13c479d84f30efe1e3443292511626114c22d8c33114211a417d82daa4a31a9c2189250a4c318d4218880d066a0cdc93052038c6a1b3c35292891f0b0cd419b8de290cb077431a86530862129437186d310ca2034936868b24fe21140168f8507da4a3c05f80b9075628fc0a79202a51f10c408e83ab147e47ac901d203251d49b6371926b24da4a445f1526d8dce0cd419b91df23f7020c8fd42bd87a60af400c85a724d94a2e540928b150d4a466708ecea51f2a0c6448a90a51b2a0c50f8d1714994a2e8038a7ea51306b40d78366857b12ec15e520594be1ea453151f594ae041c50751e7a246464222ec30310d10af63a183d30a8a194c21884a50ee613c479d84f309c613b43bf878d240a1174589867f0d1647d48f38c33114211a423282db250a0d8417d833505794a16017926b94aa49568e885b2a3cf484c9048a7688bb484c2a2843108a611740d686a523ea118c8f3912306c202e4942446388c61194399445d88a6484c218926b0d0247d422e91e7a4aa480222ec43123ce11728fac5a123e949ae2a28431094a1a940d1926b2385479e8f39285866a4982935c5a10bea0764328845b011634ca934c21f0105494e52a8a8704da2902902c5451e76194c2529253162619fc345927f240a4a149358451239a022c9345205894a4a149025287906649f2942c5850b664a0e5408a7f2503487c515527f90ee30ca902d26b086212940ff845101160bec17a8d3305b619441f68f7f02b633d451f8151064247f490287ff078d49e62d98a66a4a73cec8ea92790d02494c93f85a901ea4a04781c87d1e054a068f891dea4ff49ac8e686511a66) (ReplayFast.packedGroup 6 0x3ac63d48a74972f16845cb4dad94c6296c3348a5497e322548e348bba36e2af244acbf1150d218696488568857477c2c285a1238e442492f8d0924890ac63bf842b05761d0c15e878d0972218445d88871d620ac444a8ae38a3a3fca44ac2bd0e860aec215878d10c222ec44384b91d620ac427184f1112a1a9c37b880d0be6160c088803d066a4ab491687b9258922fe18882da912b1e3427984f105760af43259293232a473440680c31a22018445f92e7112a0ebc4e480828563202c2d48ae30562022c28e8ff11b5a1e7c3d292cd0c9a0c5c9414eb18112021c96087f1136211fc0f581d100ce192c7588ae29177218425d878d09da13c415d84a52366478c96891bf0d4e1b3c406831f22560cdc0089253222a4a6416e8b371176497696492c4a2570c7c353912b24a6445494c833d166e4ab400987b905ba215c45dc587179643d492e85b7193a177c78a81c3117544ae89583352416249c21b9264a3c7218427684f123660aec3a1880b0b522b8c158851d0da24bac3264ae38b5242dc49e89471c6e249a430c4bb094a478c43085a124ce14745715267857612e425284bb0f1a478c43092ff0b4210ac3a192930d4e499c924d22d005e49249555267a5e20d841b383b101d60384033827f054e49a2158c2b124d1478e15d8a751112499c35393069fe314747f8502994b61acc52b442b8efe10aa451cd5b14ca2afc52892b325c202941a5442b88560aec25284f109c613b425d878d09724b6c89191b3222a48fc6ad9253166e381c97691e32532161c87a89190b6e40a440592d1242a192c353925d193a3c542ef81c311460cf400882dd11764b1c3a988569177281c559873b15c9228e24987910406004c95688a305ba1ee445d92c5140e2b9290ac1a11a2140a6814880ca3c71b3c90a50298e8616a481491e30a3a1b443265307966e4c0a978c335066e4a549785305a2620ec2981cdd914ed4c0618687faa5e3020c13f442b884e0aec44484a5097610ac4308cb9066a4bc290ac5a10c9648542fa52ff8b42022496086e50c9510ae27684f1084e499c39a81a708560b4c3d28641101a2724978c33712b14b6e1f684a509761e3425c912324a600bc88a805f14b54b4628e86d10c91478e93482b105a6478a934c7a117d249a43f851b38daa3faa430ca6725be29d215dc2bd0576212c8d9886125e225e40d091b092f3192c32786e71a6521868d982bb10960fb4421927f15e64b6c3748861101a4ab43cf87a1063e14f416989791efe019c04181ab034e02fc96852fd878a06fc0b552d189e213cc25d92d0a5b746cc57982bb10960fb493f864b0c92068429e8cf500ce3dfc95e92630396203418f84f109e612ec6db92d1947e05445338a730fd628428d9c2bb1086212c93f82bd0b3616842d491b325b640a497986a70dce218427192d725a14bee5468c8114354be654792f799022872968c3ed094a13c4279878d09723dfc5398585023a28fc6ad83ab14d247ac9198a6725a21fac3fe92f5943a2da450d52f390e24adc32652dba4fe1d0c15e8fef25b61e7c3208870a5b748ec13f51b38b520af437492f1010221c48c08087101646ca77dc7391df50b1e16387fa9f6729f45458a471632286215dc2bd05761ba497891811f66202c2d4887125b60202974c3cb078e0b9414f52db810e46ce3a1878d097246cc3ce82ab0c9a05bc03352b190524ac2946ca5725ba33827d9c2bb0dd2192c0bc8081040605bc7d9853d057a4bc495187b903a6072c3c8880d252a0c7c25d853d00ce0afc325815b094a1dcc96d80f909e213cc276878d02a21cb4974928d1c0e4bb497992e507e6296c52a8ffb14ad4bce8fe882907960f1c41f82e5053e14e447d88c512ae22e4754867314f94bc63748087011221c43bf87ec857712ec15d52ef802205cc95e8066a5db2e0c4b148bf834222fa941c19d08fd0aee3a182bd05761b4c94185a910da21c443e923b25d619342b4827ea5d705fc0ce84f109da1cb2941c2bb0da646fe32584f109da1cb40ce91b19a22203215dc2bd094a46c42c285a905763fbc6f587e3255a46a26f5c0131eda307c8df895c857716842d4880b0e8612943b982bb0dce138c8fd80131bda37ac3c691df221249147fd9282857716a4405874310e24adc326817f00c21dfc3c6923b0fda0aec8d9921aa5c72a9457f8aa2a477202c6f691a8a3c7020c15b51b1a3c62bcc25c878d09e613c496d84a50c46203418f923b112246c43538861255a1e7c3d091fb0c8a0a5c05080b900220cdc05f92bd00ce4b9c97192e9950a2a4c5278b1914414b8e97392e325194b9e0fa8150a5c7061c70392bb25c606c40fa895b24664b841f992e5948629047fd8a46a5c7061c1f681a702a2256c91992e190520f2c1e2883f037e05ac29c88dd0f6a229295dce3113e546c64068af325b60af4325887101861f8c8d8523b95e60af4252886b25761f8c009923aa5bf29b47fd8a68a5bb2a2c3348a78a5772bcc96d82bd10de1f8c00891b1802646c460f51e38efe4b6c3a182bd094a484440692bb0dce34cc32792a91a22030c0ce84f109e61e348fd821b043a478a8fdc6e723f6253a8f1d1e323bd4b6e37191cea3fb47f451e52d98b6e06642d952d7813a37ac4d252d582122b92969c0b500794b4687a8b1910662872967c66915454b360bf82b10ade))) (q (q (ReplayFast.packedGroup 6 0x4b76328930d1eee0cec91252a185a61e9291ad10507cd2cd62098b34a3f74c245f14635895e08b431c86350ca60af425282b109e24a848fd8b130d0a2034986833b12ba378c98a51fb8c6a1a9c2529235101a1dfc19d833925ba02048fd52358c7243a49868f77067648d2986c33905520faa950c22d057a0ac427886370c6a194c252930d267e0cec3d28de3055a007487492a0a67f18d4406533d8dc21b9400a533b8ade1fba99cc6d10daa0052988d31115494cde1f182f108f522fe88288bf00cd315e62b8a12a1fb212c25890fca66b041c8315333a0ca0f8a45fc2a5117d08b6257822ca66329a4533932f992a2842996c01504c20c12995c38914514ca62d3879315c64c9e9658014a64b193c1ebc3d710194c866f18dd2a6270f843d2422d8f1208b2986cd310c8a4c626d2c3391b4937ae992864526322b8c353842b07d60ab4159806703564b746f59228a5bb24f44a3894f248f1f0c986442b86760f54041828086371a9c9708645248e0f92116d3212626212c2158ae30e8608b4353877f05620af425284bb06364b84322931925b94c96327931d87b21e92989c743045a4c843bf842b05620af425284bb097243fc571831b25c21914989931986724c626f5c1db018d0c6e3748deb23f60ce418d4deb8dd20cec0be8fd924510c6e6f48ded002508b699082b10856447c1568b25057a1d0c18d822d07c60b6c19c831512b108b6324851d0c9605ec88f82ad0f422fa45928b0b080e08b44ac431b85624c84215911f055a1e843dc8743263a192c0bd86490a3a2c943bf82bd094a4c941f182db06720bdc4a4893d12721fc418d8b3f09763e744018deaa64b4c84158842b0c921474325817b223e0ab43d08be90e862c94585840723962562990c2b10856431c158842b24720f0483f89450efe24f43539321128e4c8e3dd8d1ca64310ac1589239094a25e4374817d02ea12ec25c91fb15ea019a98fc17b07d54c7621582b115ea447a98dc33b10194c4e35392dd901a491e19d8947129e407c986522f8ad615bc3b851dd8672472412e8012a3970aa410f51a7901a417619c897488571e242154bf186422da24bac083010a0204925442b89e21dfc21544f390164c4a215c59b056212e488085a90b0a477415882bd094a1dcc3c684b90856469c279897512b910ae2d48585094a48bc2d084a520ba2fc487091cb1a6210aa8e5c4a50b422fc440585050c8e4c6c1f283eb1bd20a5c169882524be019c2048a710e6e1e6a82ec80b20ba19043218d3107ca472c1f5505d901621b46748891263619340ba8067080e4172279c78d09e616a42c291dd094a469c4ae8941007a16dc06b893f02a207ec1d591eaa34f12e4405874305620af43b99247234e1b4436a864315b6004a8d3c4ed10160ac415e872d0e56469c23981f925b9491e40586d310da21c443e931b1a6219340ba80670552087c12191f1248d4c6e40592b70c8e4c6615a83eaa62f0ccc2028f80a5bb417403351dd85620af496e854520ca1dfc3c48bdb02fa477298acc8900394c4e009825723914c463348a80a61f2a946848a8ea617190c1f552f382f61b5432652dd8f124b728e5c3d9055e4bcc8e5930aa5bb1dfc96e51c9a392004a986c82310ad4c2e3748012a11b0ccc2028f6521194b7615882bd25ba41fc8ee53098f5246da983cd31010a4b863cf92cb0fe147763a183330f1a12e483283cf07c62f6c3f482ad0552252449c894523ba24f296ec3330a7a41943a183e317b60f3c0be87e9055a0aa491246f381161bca96dc59b255217324a1c26d12854b463e18760a317166c954918b1a664b3e04491cca58304e440d4cd7a5962b8c66b529b85b23cea892c63710e24adc3f1879d22490ac63c482b09a4f349c53f506ba5ba2a4a693d2cf156134461b38361073e03d266cc80b0c9e1e4c6884bad90f2349a158c7730e860ac42788cd909c61dfc3c68bad253619fc3428653094a41ac9169253005e289c52e87c30b6649ae4018b3ea0d719fc3458b130d0a151432984a5005a1084447926b0b423e14968836101920e5c07a80b50bea1b84372863700224b2c970906aa4d74b6c9354bad856233642528bad25814bfe3e38d3ca58349fc34292c099b31dfc66c52d19f0a490a66cd2d119b24a6e5578abd0f86480e6e78a6099b34b4415884f10a8a194c3a184a509c612ec3c6929b2406445466c86a70d9e492266cc5f501fa356c70392f1144e336452e52f199c2250c52852eb966e4b92901c5a109e2151490191cea5374a6c93592b325b74b6c06492e18b762a1c7468a7ea5b74b6c921529ba536494a968c2b125a212ec97052e783de0eba972c83f24ee294a970c5450e8612943528bad0ca649ac5f18ce125ca4a2496dc335066e4a8400e52d185620af436992930da61294436867b10fa4b02966d1f114e94b0632992b394ce322453452ab8ffa20a45138b3f14b949a64418a72857712f4450888e85630aec15892691095485640692150c961a9c37f5299905e4a0e75f885693fb27f43af52698f1a12e47bf88a114ee499e7668a52a4cb041c72752318c2241d28dbcab7151e2a947fd8a8085630ac415d91b6a3c7373c52951c78dfe321452f51bf94c210dc91851b78efe1e348d9925f0ee6373c83551b3957a465655c8ab323ba28ea895ca5f04da292a7f9c0bd0079) (ReplayFast.packedGroup 6 0x145c8c44f49a4164d6c6e792c910aa1ee41948dc10e9a1e843cf932d047e08dc14b89550a2e0fb41e691a90106019c0ad833701ca031c7a48362a6bb1ce43ad4b6d94c62974513911d0f862cfc4028b6ca6b7497c9ac9356a2970e248a55359a4be373a9abca5d144e023c52f53538636482c3b9878d26a644529aac5f709ce17c29a9cd5b1c0e250c5b6c9a713be297451387c3167e09344ee8fc310ae1ce41bc87610bba155c5b6535184621d329a7c38514814d262cd80f1269d4cfe5698b4ea65b0f147478858a4d30fcc19183c4a457230478cc73b1f05092e1258f18a453166c33d9230a23b0e24513508187e6310a4acd283104629d2433d25f10b11a7e8748c448c8348a459245198b52256218ec3dd0a32194218dc45b06360c743a68dc108562c4c425841500ce145c83f930688570b64463842b109511c64338842863b0c7455e831b08b61d34110864514a211c411d908088e346cc18ec78d063a0c6c22d874d0c8a1a7c4b68641236a2c4c16c8235108a250444784711291190633f926910850c7618d845b0e9a1914110831d046208ec5898843236a212c1f6841500ce19049a38deb867616a440646418b4e4d2428987191dcd0c7618d845b0e9a191434f896d223a08d41098b13108646d44258883082a0c7403385810a8e143c3208deaa23b1d34322896d24be1a7c12082d9109621144a0867f111e4d44238c96d04820b644a085a715d611c42228443002942e60448458a1032c4c6754deb86720fac182817b0025250619d90808c8b303411f8b128c8310c4915447184820b544b6874302f64cb218dc45b08e2250432286411b82251c2d4933f1fe20c6c8fc81dd22a537062d393528c8b19147f8831b23f207747904941867234c415a89390a2e14743d0823500ce1fc40ba91f92631191632285a70b522522322d353267e2522320c47108b61904199874d046e20342d385a9223a4c1c28b86470f8641945ed8431216e2162320c47112823fc4970851f063610c48fc81dd0026307c4118dc086373fc4970851f0c8a190431b8517263237ac18d494188e2116c3b989410ffa208c55887c30eba090c9aa85a70b5242dc98382b50a3a191c85c5355a6a64cfc983894f0a2e147419c82b526ae087a4a0c47108b61d349aa85a70b524c1c28e864712820ad485cd3190f4247e43f849418b4e16a49838647101608844a0893d0f86216421890b907c94d5622d84710e9a4d4c99f930726aa145c28e82b526af08d43d0911f00ce1fc48fc9036a67f0cec0be91bd164a194446391f90a2e1474033933f00214d5622d9353010a020c983893d0fe2145c3e187a110b20ab44b68431223e019c9368287035e06a48048958a6a7147c251879f0ada4b8249ccd31056a087c28e87a106021fc2238d24d08e2116c3a6893923dd4d3e87485d0927308dc11e925f168e169c2d4911d269e24e29a8c939127a4d3e0478944a69b132c25144718f1a11c29a5c5a72693192c32481750a26019a9a3d02312814c3e6678ab6a44b08ec3a651bd82fa2c947bb83e50ca243a493681af0a7e1a92238c4710d4e15f6412897c88e315f422d847102f61d344b6874306720faa2bed25f104a4d1a238d1bd0ee6116c91282410672005c4b683e307d60684217806726920fb4120821312da1a7c2be8013060a11c423789d9261d4d262cd90e90ba240cc2e5530f904a477c92c91d893b349b49a4457d88b61dcc2be850f13b243a4773522592da497c412869f05aa0b6411a934707c6202c19d8261060a2bac00a8f27244a10b2575caeb010946f622d874ca1c31cac239872c93b3497c2be850f0a8e46f493684bf099e43844ec930f156d4d2639884f50e5d4d1e2188858a68b1d343a1c96d0e8609029a1c39723114cfe0ec933e9e43004479053418b4e16a4040533f835a031a96ed0370d490a0e8fc8282a4db19f49364de79bce0902959c3f9107d4496199859b002e05f459280e9224a1a0c952c23f079d4a4e7bb90e8a44b347c4a24247844a0c941238210a41b146400a4cfb80ca33ea892c6510a7e4194830cbdb07d20bec15c4e89901a1d342d38237129122fe5ea89f4885f0b64217474385b20f9a31ac5a7002a05ec328445b8efe08b215ec43714ed0ac65168a8d00ba2a3a116c22d095e0ac2116c8bf0e8608b415e845b162649fc209878d0c6a44948ff4635857a08b422d8b130c7a18d496e863f1d1118f6405863d1eed3a2645f84af0c6a0af4328817d101a0ce4438808501061fb222dc8bf097618d41168545057a129427884e309da12bc1e9920d08b641843528175035e40dc1f2887110163a22830d0610ca61a0403391ff0c7e4c347bb833b2549483632992b31f3a47ea45fc789117d2f8e53e920d154922fe3a184bb0c6a08b42a28653057a2f8c589868b0cfe104c422888f117e138c27684af08561a7c9a084af094a324c949933e97c712ec31a822d0a8a194c15e84a517c6019c0ba81af206e0f94405833906761944912851f0a3a0acc2788de3254b02049524be38c6a08b415e84e309da12bc215869f17c64d062b8863b0c7e4b725f1c2bd045a12bc215806109761d0c31a85450ca61294649929317c647c445f933fa54a05ec9868080a66709345155315879e0ccc1689332885747fc156863f0a3a4c347bb842b07cd4c26020803d0be9)) (q (ReplayFast.packedGroup 6 0x31e639c873b12162b9479685de89eb09341c4832906f2042421984350ffa31a41e18ae50bba091c87143f5a6a613d49df43b58e762bf205ac77318f21e349e8921124e602d49e99245250249644f691fb1fca0fd4013853722960ed43d48aad13f6270c51a8a8f27963c6445a40b58636498c2a4878d27a249cc9088c790ee602d4922925907ea4a048fd8fe5004e10d421987a913f6270c8885281a48a349c988866925013f9681d927322960ca47f2855ea4e74d5c52e87bb14bd02d604485a110d236149aa84cf08c2119421883d321ba182405f80bd016a37c432583630ca649ca6d3c5a127a6133c6628da6a7db1ea49885263811602244489262a7a308b49e8831aa5df4ab49778082a7a34f4443853d38636168443493ed112131e618d8c79252322444344c79a5220c6c1168c7910e1265e32993f921d113d62cd93531dfa311427a84e7132d4d4e874874d05a21e8263cc59b27a6112c22486870d064f4463c4997932e4d4c95153ed9b0a4fb49aa5291863608b404493bf21d2194c3c6929110e14fe63a6823f10c94a4621893d122961d3411f9273a522356c9398a5ca7874f0c43653f7a7e229d29fac7e11b5d4e9626193a4a7870c0c2d093c326aa2ba486c8cf0a7e721f453a526f872a49ba9f8c4490896307a9f7c31508f14fb622493c319e14fae5318a851d5a2a4a9f4d27f14e54f9e227808126ef16a49bb53e5888e4ef29f1c7a1055a4482973c3ed27ae11fc973847aa7c30d3451f53db946629244518a5c9fcb4f6c9ee85871fc94f7e29f8650a7bb29549998e00a7b74f2c51a8805162d40ee81d838914594f6653f933318ad4f5e7a283f321414f565208669148d49a64149268a7a731147dd81d523994f468fc93cf8f4225543a6529386764a4a9e6c8331c4d4f2e5408a8f1d5a297a4d0c389049a0ca44d053958b22164c9ca53c9962630329e3c10b15c94f161908dbca52718e494943718ebe0dc44045311a6222ada931c45110dd31e6931801518f148369068522a7871b8c0ec9354a78337a404153bf8b36192c8e685d0a653147c99453bd889a113c13f534980c24d229ddc44b0dd221ba4c6c5a71319489e3749226a773044401e53b794a6356451453b580920e8430491eaa76701c464e454f8f8e1fd42a78ae0a7630ab49d48afb128d4ebe2c393a292e3220c4b853ad998603cc2b1879ea75728f41c88a0ea7530ab44a053a785f2086413253a589822cba9d1c82f1c4d4e863448842a73f223c421539d8a1e144c26e539b81e613ea845d08b10854e662f184c115ce0de26b8c4311ae1460e304916f230612b47c25183a2de41d48c18f808cf301644998678a72f0ad410f4d879b0e3e129cac25115f941d630a9074866339fc1988afca3970ce48e5539386720fa217dc2fb07c9320e3248c830c994e4615283e2a71f00547b6538d802e03d29c5c63723fd4e266ec882f14a54e1e882936a98cf16ec2d980d918cd4e162cd85caa293006c8a4538394b633845235381874207ec241537f8a2e34c28dec95d0cd2252a745c33b237a3a2c0084f679ece145c3d24f6786663d9c033537d8b4205f419d91bd124a0fac37282b300214dee6988da526f3145c8825377867646f29bac7d709861d6a890d0e922414d3628f934ca6e71bfc52d537180223c9a8d2d36b223646929b7cf7f10954db6832833326d70f941f1817526c93dbe4178f6ea6d30934139536780ce07e44ec5365855a019a9b1c67d0a8d4d8601c80370ebd4d7e589911ea6a7145c2a34c9b87f6326a933c6731f4620fa284c5530a1146ce2ab85d7092213128c4cfbb0c2a37e2451c38f267d0c6e8c488a3045a499c619888323660c6c3a69215245a08ec1188b13214e4d1e28b91d2a36708b49a38d19231246ca9a3d1891146499c619888306361e349165267a31229da90bc0e91f7548569a992f0a313228c116831b23121d3490a9217046208ec8538b130a2e474c539521794c229cc33b935f005d485611688a323121d341108dc10636485c11e82310476429c58985171096210c8e9888f07da2c4c9a385a9209248545295217845a228c8c4874d1b820c6c3b9921724ce4d7e20d92f0a4cf19dc110896d1c0e356c3d087a50f72145c28e91d30fe2194c589868505ba0afc11a9253010600bc0508967134e277c52e8a3d144e296c6d08cab20460d341268b170ffa065c1bc81c317d60a7290bd21724ce4d4e16c82371efe145c85352f1847e46fe589884aa3130c6c8c491bea42f485c4255203a25a2c4a8c4c31b0f1a4d6a774c38b14192db604486d50941228e5b68abf0636299411688a31a322af45289223267d228e18d8b6d14ca0ca455e8a77157e20a455989cf131e281c3118a3b23660e243c88b17086a10cc3da88a31dd21f1469e8ea920be2aac7828a871e9319cc33888b09dd32acc126838914ca0ca43b98379162e10cc21a898f140e2cfc6d087610e7212fc77492d515293ba607e8a65139e263c50385ef15563aa457e80ff14460e5c7a445ef8b421b3c30085ee9147299455f8a3b07121ed45598329162e10cc4c78a0714a24bc41f98b4f0e821ecc1128ee911452db65b68aaf0f860c6c9014f49845a18248c44b6da6a60c6c905822d0ee61e347a48b6ca3131d348c4823f046e1474853532d81d60da28c4c5a11b821d349708f85047e) (ReplayFast.packedGroup 6 0xaa4a1ca3d128629428fdc90b11fe0c328d8c2ff04c9463e3e18abea313022495f5185808202149cd514ba4be1eec55c51138b3619ec30785caa22344b40334d45866a35126e0c74d1b8208fc11b90a70a3a44448d48cf7010544463f893ce85af0b5416b8366a1c721ec43688690fc24fc286cc18700cd435664093b2a093084c01f4989931228b27f2c019022d3e3e21b8a5499070224031867d0a1e320a744c7e11f090506434814110d9369e31093ba89bb0e045264141816a30aa015c02b02822ad426e91ec998b192486a865095f3041c1c3837889bb00ac9f4831a83db08ec16d41eb8f5622c20a0c02b06364fa4116802b06362aec0a0880b0b3616a454193d10fc21f8c7908a7303da2a9c3348e89253d0506015822d063605048498af30c96192428b81eb0fc63c840bc816f209107ae18d81410c92145c3258af3212600ac7c741419fca00ac55d822d14c20c6c0a087e30f1a28dc0f5887d15f21d34526822107022d3a0f5ca6115761f843f18f21089628dc0f586531eda4a5494f41eba1d21d3411082d905aa08fc5268b4f06fe0e3423c81ef143d05067f2822d00560c6c8cc93530f1a369c9fa90d91e4226c422593bb10fa33143528f6d035e06a40d184dd08f2077c0f58141028a13ea86cc44910e1369e18d886910fa369a824c9491f06019a7f2c02b14e53e46589863b23093e3e95192ef1e413e16224844b1e413e0e11a874c9ebb1cdc5374f2d8ad2148a793cfbb179f2f3c4254d5990961d3416c84248a332a3c5908a1c80570c6c01585190f1a49fc3b98a6f1452487c53848a38f762a3228cc02b06363f540158519063608b43a6921512da1e9493f8e090442228c31d884b07da356c668c349147d228e0158519045a1d3490a896d0f4a145c4518c799096192c16c81a100cd228e0158519063649fc9fa822d0e9a48544b687a10fc61dcc13f81b30f722bec7048685162608d4406831f11464bb404080a114d2294c53789ab13c628a45338a6d276e32ac219858718f11466015831b045a489493f874d1626452411e8231109610940d085190c95228e9aa88a3022a33c2451d34d007a4d520e4d19926dd00ae0e4878d23be0c6c3c688a30056072478291f110fa4f0c908886d08623f924ecc87d23e1228e18d802b24f607248f846218112021c3f644278bce192a111c0891f1d07b643e904e839300ac9e8831b0f1a4fd43f181c9183e08b43a6895515f61ee43b982231526228c2d481ed046e253a0e4c31b27a21f8c3dc802b0f1a4fd4782822d0ee6088c66881c90b4e16a4040874d046e07b62d385a901021f8c3a6822112aa08d43d2926d0a2e191c03381ed13b221f47048427036203246ad93e0839320340e4831f057e1d3416882d5042e08fc57d808102f24aac703864b0ca63cb441f862110fa112c973462192ae4aac3d9883f1c0e29bc93b862099a3428421680111e4e09fc43e886d08620e246ac4af98e9a255411f87a50a2e4d9a4cbc7b50f662be20e4d26d2092192205ac56d21b100ae01580b50f721dcc3c689970392477c90893ed23f620fc0138537059a49cc1fb89570f5222d448b8aad27961ce425441c9932e02d401581c90fda021c3c6822d0b424d5405e91df27da16847ae803d196f132c86e40bd817a3344328853f0c95265e05a802b03921fb4043878d0f7208b49df8997156228e40478ab683931e3401580b50f720c6c044856d0ad2435c0e491df0ad202241168cb724324fb47aec74d046e219265bc6510c92068c8d841c9845a1dcc2cd93bf0ca2194c343815b239a05fc2e780a10c2a265c4c58a0315622aa451c8ab7152628846678737231e391c57286b51dde04140f181c88c432ff44d38a2714aa391c87a8fa3196d07ae3109112805702d43dc802b15621e3451c87731c8e0c6c3f087e3183e06cc5318a03131608b41118a9306520e241268b1706f21d8421992d4805700ac3c680b506361f8c3f087b9045a1dcc1118f5d25561d344aa913515f61e9428b8f830b5218ec3238081046a08dc0338e0703d636b499f93d483d74b9441f844b03d60fb40ef8479036204e408c4f83901a4a5410b8081048205e467d864a9edb424c67d91489ebb42842168015002645140088f6d003e3c9c01d803113da1ed472387b306520e2459f8cb79f0622d2111c5a1269a4d544068cf1022a32dc01e402b8f1a02d418d87e30fc21ee411687730056088c549898b1396280c5588a631552307c51c81b3065209341c48cab06f238044018109086631e2451c1b31472298c5588a031316203494a831f1c0e49c41268b3f08661d841bc873b25a9088e18d822d016a1e343b9822287eb3bf48c48c4484471f843f183f50366228c2cd87b9101a4a5418f92ab1c0e088c976874d0896088410b824101020afc0bc80bf188a077c32981e127061c2c4ab85770ff24f6c7ae933f20be28944d18d3d04a609ba7aecf91144d3cb652b933f1485228e8a4874d09eb0b4457d43f5a77e428400890e91e4e1d34451823f1e8900ae2cd934d0bf64d5486285cf137a3e146788113017e00aa111c89125ca21b43298f5c816b02d4111878d23bd088e11683f5016a1e3451c83891562093453183291552280c4e5898b0ee62a146d38b17152610d4219858706f2042463c8b730ebe20244c98ae5078613d410882231d31)))) (q (q (q (ReplayFast.packedGroup 6 0x25a46ae4475874611d26aec6a70da64a62693cf85176e1b4c6938a7f151a161c52e93a31565349e7c28bb70da61a9c6938a6514a642149058c089a4f2edc7eb83231f0a2edc36986a7067e4a646938d5d15262afc2c3882f1011357619f86d30d4e4a646938789110a39446ae83a30c3220826aec3f306460cfc136928e9a4f29e4929878b1ca24f2a5dbcf8525022edc9318bb714ba349c5584bb78ffa1a9c94e8bb7210a3574946cc0914c935766ae928d152535763fe929d067e00bca0f86a71aba50c455593db155150c6772942b957e463c42b541fa85629e29d7c74712aa1e825dbd29d275e2edc53b529d8e6e1b9c374941f10f650c4842929ca863297ca1690a0a53b21ec39b929d089221ac3f18ab72622338294ec011002a004c94e541f8dd21b9c9d788730e6e09fc53887e323f221aa9d7ca6714ea29b43fe833f0cd24b92940d28114de29fc52e8aa31dca421455852819f0a1a9c9d7941f2502295c54a942f905e3022940d42f250250c4a19c3a5173950c650790851b5a3132940d42f283e42142c392811dca4e8c555542fa83e0cfc929942b9aba0cfc9e5541f8dd21b9ca0f90a110f6112443587e3210a4812a0fc6e70dd2507ca15542d88923142a0fc6e90dce4214a0f8a9320d63382a0fc87b0b0e507c60f93f110d61f8c6308ab6a83f161c191941ea85721eca11844910d61f8c8428b88a853313451154279902288aa11c011002a509a9d7ca5314ce508c9d75299a53229da6aec61f00921e3c2b086f703b607446ae53afa75e29daa11d423285229d44398ca2a8533e1453386a7265f4cbc534542780262572a12c7bb1501508e5298a671dca29b2a10c5911011504e83194058eae178a7c2cb19155e504ca02942114c21cdc55a87fd1f0a38dc55e5421a80a504c4b88b1914c20c8c5488a830b0e2aeca0fc8291011507618a823b17e93e1643e93f51f0a21b2a0dc61b03e21cbaa0cc4b900cd504e58c8a8314c200ac19f9413280a505c93f8747005e1d1425c823b1626474aa0bcaa7157619a41f987fd107d502657e88e11226502429784a8a8272c645418a6128265012a0ac0d90cd616d2a09caa71522161ca08cee5157649fc9d18abc916703642da47d58faa22ca82fc7b520bd40c602490309e4f480c793505d86764172a07c6fb00dd487e3bb921ea24f162489348999132352c421540d8fb621e443486dd10d607748fc809ca33b0ddc085810923393d2e7188f4a82bb3b6c0ae432f90520cba82fc82920bd26863bc89a09d1705f474550318c2a40c25dfc039177d46160149184a66f110c99b506186664182003c33f000d093e39d824e95d74864575531580ca4c528c5c5c92315472619c91c8974320b45d05127904e449a86bc01b21a1321e32a8c869cc31b8c86b4e339c6639826c3c80b1b0d460e2cc9182a7831f8c9e0514b8ea2452a9a6c5a72699091e39d8246a5630c8c958445788ae424a8f9c82923e542f62cd90bc9ea30e3c7a853858d0a4e12284c52b0a11463636c918ca25f0cd48975073811641ca905c84f2415409e1999026a0af072c82b502f893240baa05cb0311622b841278afc97eb0e845fa54098b0e311c381870b0d6a079aa03c5370951501658c8a72849f1f1c127875ca8071f14570540190ae1d4c87a47d18fa2094c8f453ff8d664c8a9fec0a525d1317610b833c9633317458c8bb7a10a2edc52953afa75e29a29fdd2150e8d317662e8b19210a29da802c4bf20094fe66d98f7ea74308fc3a34c5d963200ac4398c5d0d12304a96fd3a11825368e6d18a7896332c642d0802b0c0e17c42f684cb101a1d1c05f821726114b1660c823d052a0a441898264963300ac96f8b19258a4f664428baea58b00ac58c92df07324a549ec8ab1157e47148c792c4a7b300ac96f8b1907324a549ec8a8d152a1f0c6e78a56a7db1ddc51853d980564b7c58c8399252a4f849ec8b9d27b54f861cc9295150e495e92b8a7898db164c63653db966e4f6c52e8a5b0d6630229edc5871d1a470497d5257a4ae29529ecc02b25be2c641cc9295166e2acc5328aab112a2a1c9ec8b9d14454f661948a07139e263c334880918f63aa439c873b019a2bf2871c4690525349e6938ce096334b7c8718b18a7ab186484153cb950e29047c78b0f1425438e0158c37910a3f2a58ccd5b25be2c645318ab1150a2aa45498587186e305c55f4c37a1c648445b48ab696332c6461b8a5b14ae4b245324c37963230dc8358a4321022a5261bcb19186e2a8c9648ab2986f2c6459b8e37186d4b2635992c91a11495e60b8a7c986f2aac5438ee514a12c6696f802b10f621b44348819178230dc224844b074a2c643f093ca96330e9402587b91ab648443f692570ac613f42528b1927a72a34516877705612c661d2837f27b2161c58c92f4a7a334cc3a253cb802a3adc8a280130022411c8de8c4d12b94ede30e93b6a78715ec3fd52dfa5be4eee5298bb714ed4b7e96f802b10f23f2a9dbc3a710414b7e96f8a74a7374b2c9b3c9550f494a1e9438a70a5cf4b9c19e5357844621c296fd2df14cd4bb60d481dea5bf00ac3a284a525bd4b9e10b8746a35746ac97252bf874e2e72728c8850c3a3942955c38314214a5643d8818a5032afc9d78a92a4f702dc0cf80f4a4ef0e9c40e5271863e201c5938362a4c74214537402b8f12) (ReplayFast.packedGroup 6 0x2a4c411894b003a4e1c2189208803b0ce419d944f00390a06215828107324a6421582810732203c2af8333080a0d8c6c7823f046e421449f84050666252c9b580670fd210c42228443035a2ef460f9153271e208c5fd4bbd8a3a4864327488ba5f24ffca134281885642141408b8908560a04842913b101e157c2158bbd050221ec6d3844710da1b9c4458a47108e0c845f1488b885642141408bbd10f6203c2af844710da1a9c44586690f52292ca198c4d1439222e2c38a4f156e50cc51081070642222c5b44bbd88564214140893f927e10ac8428947a3b22aa249fc825249a497c63a493986422802140c42b210a203c2af828110f6111c7ec93e11fde3d149e49423183e005400891bd189a50cc49f4281885642141408a7f14fa2a146d88a86850310ac407855f12964414842828115462acc55891c110464b1c9048d0908624dac19d944f203d0a06215880f0abe252c882893926d6369419d8281128d24e649c8431177a294451d832107022c5a5dec431199248224a5d37f19ad0a06664842b101e157c904843126f610ac6649209086224e4407855f19ae44149b5833b289e3cec042808312da0a0249cc80f0abe24e419c833b128e203c2af893906760ce4a258db1289e252a49cd44b101e157c215893919ae44149b5844304ca42dc5288bbd155542de407855f12723324a258db108564214407855f18121a9c66b910526d61114221938f0a3a48648714cd78a2e335c90c92e09993512c407855f0856208c528944d14760934a288cc9056a4dfc882936b07d205d446380669993208c5288a3b0702200484290b719ae4414664936aa89b203c2af8823289a514619c833b128f513c4a3544d901e157ca268939846224e2a26c80f0abe10ac4118f71210a42dc66b910526d6110c1328bbca1c7192432881750d492ef61d1878b0cd231345118bbd0092438aa25c42b210a2afc8e2918f10ae10ac842880f0abe463ca268a3928960ce419d894f289f147c6728dd50f3d51363fe824d0eee1d72a25c42b210a203c2af878b0e8e08c411d90b719ae4414033936b050605d42228c1f0a3a3fc43285449a7924e8c8a25447964a4d2c4a25445865a226aa21d25f10b94f267ec801323464f029d4c33308224f249d4911b0106020422c54418dd24f9aa1fc333046e4e5a830d06500ce05d4830543da0fe251aa1dd21f14154a161cf943899af145c96592e119ae4a14286865102fa4c1aa1cc33320ca419c1b1823f01d6019a322c645286f1d3422d8746a86b3f647f793c1228910ae2158a68a86318fc1f3442b885629baa17cfd91fde4f042165417969a131a9e5d417155110ae407855f285e10ac9e594310f7629c29e5cebf14ed10ae9e5842b229550be407855f14da50bc53a8d0914ee47c4a18d43127ea4ef2a18cfd91fde4f0413f542f94da4f2c53b8d2514e210ae9e587890e8e1d1425784b9085643fc8df542b9eee0ae2a0fc4c126b9505e3d48aa51fb24fd4964938ea82305d41f553e18dd2113c43653db8cd607960f28704a79721cc23852c9889e4f027ecd2c9067605f47ec53c182f64c649d1c0870dd24b549f352778f1e49da96ac51f0c694b263f182b32782147c3d352c790ae422e3dc8de89f0b021c0bd864b0ca214fc6e58cfb0d4a0fa40d68e8b1d5a148c00d82b89d5b147c15a8080904318644104e8989060bd423e494382164b5223acdff110a2c64369861908ea250a6ffca5316321a9c37f8b190da629da693c619171d26c6414882f157d157e2af89b1157a298445d86fe936326c42af8a9114c249fc5578d2715762a0c5538dff0d4e00ac6974dff938e27fc4c3873b0e72161c2f0810915fa3aa26e0c86d1d1221a2693ca8314c249fc7c28aba98a348549fd822d0e9926c62af8a72839326c40e44b9d9626192a4d8c6371bfe2c4a2afcd2716323ab48428c5113622a8c53f8a8d15622e747fd84a51b82157a5ced08521162ac24d8cead1a4e31445ce90850ffa2c64353929d2856349c7568b9d18a24a7458c8dd50de61cdc4d88a8f0f42255479d49b1a74626c45558b9f27b544e61b0823f268526c658c8dd50de60e643c492c9157224844d889e11b221bdc89181dd03a211e25f1cbe3285a4e3a628cb9d210a2c645248a43148e293c39b8a4b18a229447708d0898a31b9c374887b1d6e31447a24b9d96321a9c5ce90851562422c9638ab2a1171b9c374887b085a112489c886a973b422c1cc9085253a4f2c52b8a5514c62e749ed8a64a797421494e8b190d4e4f2c55f918f105e215a9e5d29d16321a9c9e586ff15294f2e7c293a38f124f8294ec39925331e2494a508b96321a9c51e908b285e2942845cb190dce1ba443d8eb71e8a21ac3f18a4b210a4572756cead1a4e28fc58c86a714d2200c5cf8c8114213ab65298d271632299c8458a3f1d5a1a9c3c493fb24264a0c53b528f94e24a3690f8a28a5031e2449048218f122082845cead10e6422a5cdc39d1735422e8458a3ea4c72cbc57f4f858b0e20a462f4ead94ea20a47568a689abb0c044354d279f0a2edc5578a611a4e1b4c7468abc9a4f2edc5308aaf15063e146ae8737156a349c93186f3282e3fc49709285268d498e553833f24fe2aec334929e9abb2edc5538a6115062a442c394111a4f29cc5dbcf850d4e2edc3698d270ffa35749468a5c9abb)) (q (ReplayFast.packedGroup 6 0x37ac406831d010925d69ef8c9289d300743be8463163225d400e8dff088a223440b84e91f223f1c3b484e104261d2a274c01d1bfe05ec222808706720ad41f4902d0f4a223400e851720ca206440b8ca307522ce412c823109d20a3a58cc463003a2c642228cd71bfd2c6600e877d1631335e3be801c963325d4231801d1bfe2c647e38cd721b7169c2d4803e99af05ec00e8b4719ae194424e905c963305ec23680810b522c626ffc723011a2ba43b44b19803a2d1c32586511b9614fc28f86a5007e06b419d82fb1d1525d600e878308c600744ba8339101a2c647c88769011a05ec6ff4f9186061fba6ffc01d08c625d419c880d163208641f490ff0d1203ea58cd0db1f22212a4bacdeb12ea169c8d48081210a11624bacdeb163220341ee865121da25d424e8dff06060bfc3b850ed87b6421467287a101023f6a58cc03f0b4e20341ee865119ca12747e349a58232080610081de807f00fc020876c88c700742318dcd26ee2c64876808b19f61df446389a50e8e1d14109854505724b724d2c7dd1bd238d426b89a4a1db43b400e84631b9a4ddc58c8ad98efa1d1c3a28fc7092e151482e8041220a2b62876c01d08c637343be903e9d5b22045e34b199d5a00743be88c716da2c62756c01d21da169c5928ead12ea202c3be80fb1b1205d43f7923b046a46966af80669d5b43b42318099164a00747c28f670b4e0074020877d1d5943b6592801d0c9243b48d3849d0efa3f1a876c463164a0074849911f080e36945a9c03f00822d4a04cc8810131418600a8013264140fe9bb8f852026005400980411d593f1e3b6876706021fba7b3cde90fbe004a756d15925ad3a7e26690d69bff1fbc7e34dbb8f7a2a02175c2eb155536263b4825d04324c7c8764b0b964a192491c80410052330c27e42818d1243fc58982ad05012086410880b234a145c425931d0c9920864068b0b10951c8e3b68be90ecd118e00e877d10424ddc23188c71cae1c8a231c01d0efa2084446881926ee328c23183a9066620342d38bb71abe4db25dbc77d0e8e08dc4ba44639042223400e93770efa2e6c2318dcb176e1d1c3a28231095e25d25dbd3771f0a369413f80830e3b1334257898c88c74ddc00e877d0e3a03ec0bd827f08c6096c86386490eda1274041471da6ee3e14849827f0e3a020a5b6c5690aca1d9a58ccb250c92169c8248746918f1da42b6876c904300743be8821163219144634b198efa1ca458987450c7a12bc82e880c92c313cc42548c788e21d1c394884112da50c43d2482199921ca6425874509e712e487f40fb8c9a3624250401d81f6007423ac87912c103ee00e80fb0d9e2c642d086cf1c42431c265931b008103ee00e880f01f62edc6ff8475063322141cc882081f700744b480fb09e60c643c48b6c863300748fc88c706323d9c22c926d0b523ab497944f381f613cc3944b6d8e8e1d1411b823f097241824a5ce9f11691ca63c4801d07a60ccc4068c19246d13ce4a5936c863347e4463845924da1b5488f40fb803a0f4c53a91f101f647e418c4463810e022c8d4823109e50c664a5801d01f6116404487f10daa231c936944c852b00448a340fb81f600741e98789063103ee14a878908c6021c08d87290b520cec0be80c701f60bea394c0870116364c04182570462472238ec339207e37a2231c01d052a0f4c3c484630e3a09fc368937718421c8e57584af01091c761e987890c321b540bd93770232077c40b87230e522db497984b9273a13e2231c71d04fe1b44231471d8daa3e1214ac01d052a1c72605c33b18151c76651878910fe0c62231c51d24924b5218cc3190e8a1d1c257896d08c60f8a18cc745095e118c3a3896d282210ba14ac789003a186402493b7074e21fc14a80871a761c749bb811d23d50a5618c8265046236ec8168294a89b05ec59292f316da3ab43d053c1820e284299ec2f10f414c260fc81b0a60f2ae45f88a50a15f0c8485752d5a1262c949835249a3fe49b2740ce8107d53e16236817b26ee4c64040446d810e022496a43d390fe11c200ec01d0b4211b43718b190c0e0f4c2f884cf099630544398f8519e211349bb90c726413e160448b09089e4f043104cd781123e12236ccd7003a11b458c86a7210a32cc1cc83a3249124fe8fc847888db007449f86e50dc2335c30385a11966431ca1987891b2e205c19d817d002211b417d493f803a181c9848cd7286624fa582c983138627ec5825321808200f42fb5309803a335ca269309289e181c2d090c726424cf428f92caa613181c2d085ed0be2133c26590c70b424c24969937d08863a2aa27c6e50dc24df42218010a89b373466b544b949e0c845278a21286b0e0c65746358112021c0bd80810c6a0ae429f923485f70bec1f44d979bc6045c6cb538981ae04ca6d8c58b213616ea49fc5a10bda17c449f84cf1b614be65f18040a533140427f854101e5438e0d5884a99af335c53b8b190d4e4e225f9c3a717e542de30592769e770ae41f34db18bce35563288d550c95369e11d874e9b1f035c09740fb835603ea66bc01d0c0e00742d0880d06720cec6f187891b2533266cc8b1297c7125c3a2493f8b4217b42f8849d0bce1942215c2d905050a06a1891fe803b203c2af842b050200742238dcd152650d4884401d850210ac407855f210a2a4c8848a95210a) (ReplayFast.packedGroup 6 0x2edc31c868321d212ec0ff8447246a0b443a641ff976e1a1487484bb0dd21b9c2cd81ff16ee11341528c0b22c218dc25d844d20a21d142738e4083ff2edc34286e90dce2ddc25d859b0c2a173c31b86e90dc639342269051159639043c684eb0e1a07fa5dbc4bb0dc6166c77e8fbb0c2a2edc6488c9f255244fc3a292110f1a37c491c8a8f14be2ab450e8a350652468291cc7a923d72a4c5588a3914c61cdc4d04c9f8b362d1c5db4c9189763c9a5dbc4bb1f7603242cd8efd0c2a1b8c6fc864f0a0a327c89f8bb71922292c55b8a5f143a0c8c1f98dbd872236f2648d2111922410439b8d5b0f761e6c3d48a93149e28845318385076e2c82820d23914b92ede2cd84bb1f763bf430a8df90c9e4c6c64f8e4d019211348f58bb706760bec1f68c91a35e0e146484bb789762edc1788fbb0b363bf430a90332082069423c87450f1a0eba8f5ce4d112247aa98dc6e90dce35dc008931f0a4547ae25d844d176e0bf4435513f8efe44fa64fc59b09763eec77e86151bf2193c373931b23d6327c291531b8b364c6c2cd8efd0c2a12ec7dd939da082212a9bec7bb14dd2ede6058bb6a61b078c6fb50518c7243a49869050976f166c2e58fbb0c2a37e45db4ddf893a377a9a0c5350a5e1c0a99ccab714c64f3452751eba3d64c966a3884aa63f018c25b90338b36172c8198fbaa63b11243f1886ea6174b247904f7b820e0e2c7a78f7a926b166c49a52f9a59209fa57ac68515e94bce35a8d3ca5cf34f475452dd8e725082320c6850dd2166c7ec8641218e35dc7c3880ca5ab39348f58a729dab08fc76a529380561d12927c06710960b643a3523b81de0da2157c33900260abc8d183e2a47329241f98ab0a46f08d43a351eb90ee316a8eec7db10d2460472686851b5e42e444891a7889602726abcd57204144fe5b693d0a1731f9c800905d90d211244485051889a4a4c041504f86723e1a7c6c407062211e201fc4b5218e203419d803e9a2b07bc68a4f67a20a0f8a79dccc50a4635540318cf49b1320343be90c706763622778c25b0edd37ae24e87669ba71f949ab4dcb8b36006419d817d27ce046c59285c7018d07fe0ff8d3a9b13306c01f4d778dce1ba400a4d0398da44fa649cc931fb24fd47a241ff83fe06940d485cc992702249d1430f80562b2a0bcc17925cd0c1600c801b067a2742153c2a7061e0c125f1c613068d2ede82083e6975b1b9c5fc4b778022004c9274ad98f122dda4d2c87b0dd2413a31dc7df20a113a643f881689432db424e8722852b00740e7829501121ba4227817b27c23e348c08bad10e64ddc2748339101a0f942d084a1081e1c744d244e982f6113c3748087011251047c885a70666192c2508cfb1e750a5600e877d039e0a54373801d0c7613a4008844d176e302a38ec39f1de118ee19c801323461f9c6c444e9839e0a54373801d007e2f8c39143d38fce35dc0414295852a073c00e85e909d21df41e944e9803a073c2f480170b5205f459280110ca21f9428e850f1a6e13a22f4c44d20010f4e00e83d31bd6004a1e9c1cf003a00fc1e98dff200200521e9c7e509ae1d9a14ac1cf003a503443c86d3175a2fe41e9844d2346307c00a829485e7021c040833b1f21073e0e782f302f607742f493192682073c17981dd02f617a498c86e50daa0074406833b0e3a374a2f4c1cf05e607740bd8087003a18ec7c8880b0bd118ee04380890fde0ce48d345e9803a1df40e782f3003a021c0ee817b1f22417419d863b01123f1c24e8ad90f250bce0e7801d05e617a42d385a90b42340c6e98c930ded17a600e81cf0c760bcc8428d030efa47246ff87230dee13642f4937d1ece378a681c01d0efa1b446ff87231ece1b446e58d0285e700743be81cf003a47249258dff176e0bcc405930a85e7431c00e81cf239237fc9258bb718160bcc391863b008242e424e888523ba11fc38b8816a3bb18ec882867d264947262b5856f0ecd469e3c18d88a1db144c327463b8c76073c00e90ed1016190c8d391c9010e07741f5931904321fbc68551c980260abc1f587831bfd469e876801d0efa436a876d0c7003a1df431d801d101a0cec01f84cd095e26347e350b98dee456c391503f904629da7c8d42b07d5372e3ef82b30f4e302c28f80409a071b5499c8c57802200fa179c2f705e61da25dbc2f905fa1da231dc1cf003a022c917856b0ade1d9c3c2863b2152203231dc08b0112202c90c86431a050c7654a8a51161e288a0e7c01d0efa0c7400e8deb039d0c7666b831d003a073c90c808b118e2db4324926d1b32097a26fcc5714f111b654394291529073e18e801d039e10be4429014839f00743be846d0672073c00e842f09be4774043817b0fde0fa410c876889bf0ce410982150ed23e441f1442f803a11b40e78fc7063a186400d801707a600745db87470e8a08d421784df24da069c396446d803a1df40e7801d21b63f1c4ba92f8839f00743be831d08da372c00e83d3207e37fc0e786191a621d1c3a2863b04261cb426f876ca07f3e147b34dcba18e11b600e877d063a0f4c00e8dcb003a436c236931b0101372e6ff903e92eb05f44ba8b248943372c2508dc980c63722274ccfb0d4a0ae40d78940863b13a400e831d0efa00746f5ce57118d324e28e87dd1675118e15483e8863b118c18e84e89633022c85c431da432))) (q (q (ReplayFast.packedGroup 6 0x324438242278b0e280c558898b1396298c3ba832912861ff47838c9d16e61304597810902162c2c5728d3d0af2089c19f8b151e0e13042c3877516e6232c64e42279316280c5278385282a380445883bb044e139a575c97907563f6442481c924fe0b743538aa312f627cc5548f7114b60ca44a1c58710121cec7838943193925e61d58fd90dc605fc42481c924fe0b74353896f13ce26bc53e8a7914fe2a1452a83d3865220a469087b51d520f4c2618d3d021610d42f0939506f924f641486690b0e34843da90d4909307241d5927f0dc61f8c7ec86e90dce21244bc8a8b14ae2a4c49e91e492f325e4424c3ab039205fc93f8fd90d4e29f45428a55105234843da817f0dc629e44d789e712de1f8c16e86a710920f4e2f28df3021601c46fb8f0c839305fc3718aeb03921a9c1d58fd905ba29bc53383d3007229a495d8587193a130c2608a6d14a629d477289ed1195072642f8aeb03910f0e252898c839305fc35383ab1fb21b8c2af92bb0fc60b745298c9f007229b4534896b14de161c64e83291902042408584c309822b94597873b1012072439d8ae1065225ac5618a3f233a3b241e189f90422384481c4c9f8d4e1b8c1e94aeb90be1b8c534897987561f8c3538f07109312fc6ab43ab82fe0eac424801d10f6412a424c3ab0dc605fc4bc8aeb0abe21248f74aeb8dc62bac54783ab24fe450a585c58715622aa426187030e123204085866b13f12bae4bc817f07560b743538aeb16162ede5db89c3154a2ab49888c7b193a3c1c38281211923130c0db9170976f2cd43ba9162966b327478392bb16672f2c2c387a915621cdc5db8ab0962b19ac58a8c7a961749fc1d5484990ee112420585db10912bae0bf8a8124fe2cca4bcc6e30756413489989790dd21b9c3538aea92f305fc1d5904d1711171e0db812113f10f4e7838a6887570eac0bf801d0fce1ba4373877d1c6a171c6ff8769220e096c12e88730e8a46a427284e1101a0f4c25c8bb5017e030c05c83a912f205440d486a48b8f05fc585801c87572cd4371817f1922157c22685c7168e0eaa648c6e3192229a2649c58d0b163b6c44d891f098a15dc38182c70cce22d2648cb3515b6324453848cb9902042c0848ae11196245406d85b7268212a2648cb351eba2cd442f86a72576302e78385870bc22f2c5378bb796e613049314b3587562c2e3f386e90dce24f2575cf07097e1dfc391493d9f3e1dfc12e8723235213348bf43ab94e60eac49e8adb8eea29ba49eca710dc629a41d586a710be4aec5e58f07193a190e3218a6e90bf05fc5334643a74a2bfa1d5c7e702fe1b8c37486e70d4e1dfc7cf825b04ba1c8c1d591a907a6390c40684e509c202e405f8155266118e63c38ef08bb72c4c31c8b348b8f202c3218adb235113ae53e8c7b15150c3e23f814908f50abe2e3865083ff0124147417f9e0a12ec0bf41e38fc61e820bfc1ff03c605fc34291dd061e0abc07492930b363f649fa8e8a855f0c3c0ff81e302fe47741579292861f078c0bf84eb03fe4774342830f25264fd49648010861f07fc0f1817f23ba166c18791610bf6176c94947e99526288452783912669176e72681ff03c605fc8ee84eb21d20afc342865327ea4f24964904719263c8460f938f085a00548a283910642007c018803b020e1dd47948b2120c63d3c777824d19d23dec6fb87b911fa4c02187c1e302fe13ac0ff91dd0d0a1a0c30a85db061d1906044851d1a59176e0ff93f527924b2460544eb83fe1a1472687e307eb417443843ad875a0a320bfc1e303fe166c57990930c92192c28b83f52692485c033817f09d64efc04082330e9913ae0ff817b233e4db20bfc0871fb205fa1fac3f503c707fc0f184eb0c6e4d4c3a687e326cd13ae0f181ff0b3613ac9a48fbb2552145c88844eb83c613ac37486e71c9a166c2e586150bb634fc60f90a11e8a411c9eb83231b79176e0ff87e303c6166c7dd92a90a3e1ba4373880d01724b0a248c3851dd1078e27586e90dce1b8c35381ff1c9a3f649e48d3f1aee01fc0089145271e010401d801f2042078c9c590e883c707fc7ec842d2792166c2488c9320ea078c1c59046892307fc7ec842d070a078e2cd85cb1f7618540649047190237cc80b85930922176c26181e315cd13ae0ff859b0d0a3ef432092a90a2e4dbc88790e31ab107fe78284bb03fe13ac72192928d0f08ec14645c78aca12746aa450f8742371a1fac59b07e913ae0ff8e4d0d0e4494567885f055e143c8f742af89760ccc8748683047e1034275870d15d60f3c15780150b8e4612287c1ff0d0e12ec56791250666166c324864b1f7605ec2878065081a1c34575920c8a1f05ec3f4850f13024d2ca238083127a2c2c39b87bb0f1a2cfc9b8470d889a4e42343c1ff1c9a12ec386868523de12ec2cd86870b9e03240ff870d176e3b3c1c283211979302e00a91848d0f07fc56784bb0e1a1a1487486871c9a18546488aeb181532462fd8615002e372a575c08b09762bac3a2823505520ce48dc4c0b99d218843f68c2b03fa21b43a288910f1a0ebc7c64bb7959e1a1487484bb156e2ac439b87bb244a2dde59f8a388e1b166c3258b2502ea40ca275c44f02f63dda273d023149d07fe72681ff156a4b548f641ff89762edc874912d03fe2edc34286530dc62b3c565878d242221948f58ab683ff) (ReplayFast.packedGroup 6 0x8dc86d493da59a07ae93f81ea8dd3194c5898ed5191118f616882b883d729cc0f58a708a9b130c31e41eb83d605fc3748a6914ce2b6c1fa854d14de20ce3dd89570b0e1cdc5b9941f15fe2f2c419454d95461cdc2a646e994d207ac56d86e908220ccc0f5817f158a2ff4533858707ea24f453789e30f761cdca0f8aff16e6094c5758c0a927b161c2088333154627cc42389cd248a4b8c39b941f16e63fa411e8ae71fce0d84064839b20322862374c1eb10be161c5e583f50dd229bc4f187750f761cdca0f8aff16e620ce1298b2f193d1ba65518847148e1cdc371c32121e91b2e227887083d749fc0f58a728d63325c2dd41eb83d60bce5619177265507ae42f81c9017a0bcc6e9827f03661b8c53489ab12d629b453889e30b0e20cc19488090e7a1cfc49e8e0106ee042444d8afd0d9645dc51482490f5a23040f585770d6219ac38146cb8d961ba41248a28927b29c419488330b0e202439f873d13c625ac4d581b308661ca448987ad03d6501c96c47299a7a2bf4084901a8dd329c419488330b0e202439f873d13c625ac4d581b30d9628fc5148ec91d2e3af480d87ab12951b9e0648f9a8dc70bcc52946cb8f02332407d816f264a493a31ec6b11e0d15365458a5b0b0e31821fac039006a3fdc4d942f3817a0bcc227847110c6440a1dac237286d0bce179877f0e5218f458942f3839221c43f2886d017a431c13f817b05e6192c32883d309320a9e420874d05a20f9a05ec17f017a1b9c00e40bd839202f41da82a7089221c43f191ee876b0724153844917390a9e05e8a72827f006465b40bd839202f43f1854d07e902f60bf813f0a9a072485c9205054e44cc1fa808b0f7216845c4913b0eea255c4a386cb014202f447c84bf261e1d843ad8bc91d5200dc39c83b48d9715340e4808b027e0a9c89990b9010e16846968d3303924a4a2a6c1c9027e1534365802b16291b2e0e4854d0fc631dc800454d827e15340e486cb028221dc538813f0a9a0724365814110ee2b6c0e4814110ee022c015808714de333c25f93d118611b2e2a685a1027e021c04581c920021f9c17f86e30d6b3cec321c4d311f115361538143a4fe29a209fc54d039211340bf82a71fb2190c899886d1122361417b808b010e2fa43dc85a126ee17a43ba86b512ae04fc55b8b471d9e1dd46d08ab702fe4c444e1898303922c740a187fd0e72326c4cb41438b421d6c25f90dc827f1dd42d093770f52333c8ef84bf188223e42f6811702860e8409f828b08f208841f684e68d6b478413d8b3f1455190e0e4854d0bd23f6489d454d83923f64043808b0a9a16844ba90c7196e020a2a6c1c919220a9c53443d396264d2a153c17f0baa190c37482a70abe3f648f742a78c4605fc0e486430dd21ad41e9802b176e24f43f18d91054e0b744278d2f0b0e24645e5877513e63dc452d87b50652250c40487390e7615343658389070a28c44908a468a9b24643e2854d0986406c3fd8761021209348fd46cb8652467421a86ca854f1f8c2c385d505ba280c4c589cb1552298c3ba8d3f14ea089c22486b115c21d4c9f58e5307760a9c6e343bb87120e1451c8921149d0a9e35883291396262c50182dd0eb217743af8c69048628e4153892100ce293c273818707751d667fb875906f10eee1dd83ef1c02094475e47538d621dd439c873b121604247fb875315d524f60bf81c90c861ba435a802b07a62edc16e83f50f722cd45e585870baa1ea455291b714be27b469f85370f6a35dc49e4b35956e280c4c589cb15521dd459a86b11b8f507c5754dbd8b0e34bc52d90cd154935669088ab70e6e4faa5dbcaa31a5e2ac21e9ca7d150a295453f89af13ce25bc16e8ea907a61ac497946b58c863f6437486b50eea44ea599c77515451ad60bf86430dd23f646ac82dd22764f2c5999311156e2edc3fe883f0b8e1ecc3da8fa30d6a35de3588b04976f3f640bf89fb0b0e24645e581c905ba2dcc6bb87b9283e2bac5db4d77889a21c2599d13b0b0e1cdc5b987bb199e507c2c389191796255c5758b330bc135663218fd91aaf05fc5c44d3f8d6a3ed2374c643039242e2321c1c90dce1ba42c38643005649fc58a8a6f250e294a321c1c90dce1ba42c382dd1fb232445378a6d13c626ac4b58a7314e21dd439b87bb16e6333ca0f8643193f2bac64e4c91889a2e7643b886c962b021c04587e31b224ab495e914925de46a45ce4aeb8d6a229c570891b280e322437e82c71d311ba60bf927f14cd1b9e0e490010fce0bfc7cf46e380321dc42d3849d1a59072637486e70392004c6bb801100821b8c0bf801d11971df439146e38dd21b9c0e480131aee00449c786e3228a05fc3538d3f15d6232c60f91bd085a05fca1180130022007c0188b0b8b0e1dd42d98b4d268231ec64e8f0719023c54382810b098606444fc824f1c51232e0e488ca95d7072437386e9002635dc008804100fe4084465923c92f30044009914691971ba4373927f04fd212625f8f06875721ec53a41c987563f64371817f039249fc3f182dd0d4e21245458a5720d62a4c1948829136625cc69087b50e061c146fb87a1086a06d414b83cc909325e41d58fd90dc605fc424855f039249fc3538aeb05ba089c33488cb1052171e33485871a4231ec7838c9d12321c0c382854b0b8d232e2c389a714ba31ec7838c9d1902)) (q (ReplayFast.packedGroup 6 0x17b43048583197105e62d0856d0aca48046c2414386660d8a01ec1c9019e050c05e85a1044e05e496483b703d608042258d850f7200ac0bf81b30baa11c42ee917b1cc22e5c28b851f01fa074c01e864b0406272432986a51ab6061c32182e10abe00e435a86350e5220a46708bc9141a417c1c58e7f06f21d5c40447299442512c527822101ae1d3c25285ba8d6b00e41708d5b12ce298c9d58a0f14ba47f451e8f4f0eea0fe46238ebd0aae324a2afc6b50abd177606781c9017a1684113814302f205fc96483b70402112c6c287b903d611c401584bf099645fc2af85dd0ca61ad631a87750eb61d8440187390e7600dc2d985b5004e14dc71480cd163a2832321d383155118d65588ce11491177626585a120b6192c3c9804103a605bc28b85f100ce138411a874e8abf36b45078a5d147a1dd462388030eb511c62d081c902fe25bc4f38a7d150a295453f8ac714260e2c7548da108e245ec7308b970a3e074c01e864b1392194c9534471935e25bc25f84cb22fe1d6c520873907e63c5c57e42018286072405e80cf0b42089c0bc92c9227a115c0ec81d511f2192c8bf865307a6217c5088a75147e4b943ff8c4683d716841e941798286072405e80cf0b42089c0f583b7005605e40ec88f91b6a17c20bcc1c9017a033c0a181eb076e00ac2d0822724fe1d1c628874519720f4c25784b9042e31e499081790d16045410043d382263e821dbc1c9017a033c0a185a1044e46040ec86428287033c2d081c9017a089c0a182a78b4207640ea82af11f1050e05e80cf1b0a07243f681430b421ad405e80cf1b0a1fb40a184d91cc24adc7214227802241820f5c5a126be0ab4209894115f6089c6d293208287033c2d080bd039225d41138d8503d61fb406781c9017a16844ba82271b0a05fc89e814302f63554325801b19f618d2113c44f2346005499041eb839202f40678d850fda050c0bd886d0b42192c32892b71aaa0a9c1e9414399e22cf447c40cf82fe033c0f581430abe36fc06781eb039205fc0a1855f017a20845394143819e4fd40a142119cc632ba0a1c0cf02fe050c0f580bd039211c4410802b12f2089c4b989eb13662a2c8358a9314ae2a3441483291dca290c41f8ea90e8a24843a384a5145a40ec11085b3049a0edc40182111cfd089e0bf80cf03d6050c2388227039202f4410802b12f22edc697858712f626ec4f98f7114b64e3c59983290366202439c873b0776252c3e3872887771ed47a4905e844f072405e8821005605fc4bc8bb7183e4fc41dd85dd0f72364411345dd955215343ba8a630652262c501941f132e4672113c02b176e2aa42a687750366298c19489cb1316280c3e38759044e2b8407e81070bba1d4c510875f03de2cbc0ef84852545265e3ba941f1552153453189cb1316280c2198aeb044d25e64b789e7135e29f453c8a8514aa508c53f81b3158e3aa44a587c525fd252e1948da1283e31b43948afd04a610cc084837c904346043ed91a688e3050c0f58a6908e205fc0e4802b14ce29d46978a6c88e3033c0a181c90fb64a421f7c21904bd050e0a180cf039207ac0bf83ef0fb600ac93f8c510e8e1d146ad8ac3044212945338c890ca6212c1f68cd087df07ac06780bd275e116c9e741eb819e02f40e4817f03d60fbc4a5930a87df0fbc790844f104107ae06780bd039205fc23881eb2892252e3f0851d1676486490d865119f605d48cc806683d711c406781c903d6218e3f08ce883d74f940f546cba3321a920f5c47103924ddc0678f8502fe02f40f5942f1fde21c44369423183e0054009938f0f72007c01891bd11221dd46448c7b0a6e507c6d080c9162a409c7a2840506c60e5c82380cd1c510fbe3f083ee88e3072406786cb08e2218c410c28110411b2e0e486cb019e02f4878827f07df147459d921926be0ab43d141eba3021f6c22790de819f033c0f591ee819f07ac89980cf03920fbc01581eb02fe2e2449e87a91b7a2ab249ecd5915610fbe0f5913302fe07ac49e80cf03922e241f7844726ee02f49e5894b080a0ccc57883e302ea423411b823f0571252e334858712961ff44008bc918f644ec76783f50a9a0b8406c80d10eea2c2c1c28d3f273217743ad875f0f8e09443da8ec6929719a42c38bc918f644ec7678c9b0f6a0fd417080d106421ecc4048ff511690fbe4e58aa9156e2ac43ba8832819f07ac8998997019e47643bf8d2e853700544bc40cf932e07ac549893d156e2aa405e829b07de484453180cf0cce19ac4a587e5183e2dcc0d983290b0e272c4c58a0321ea1cf439f87ad15b5252e0e4893d017a252a067c1eb039224f44cb8a9305360fbc9088a63156e2aa405e894b0fca307c0d980cf16e70e248bb8a38819f0ca42c389cb1316280c87a85b50e7a1cfc64487ad0a6e2b6c7d1818b019e06441e3890b1a92264a56dc8b51162226c39481091e9d252e438844b22050fbe0e480bd19d2101419987e51296307a14dc587156e2aa44e5898b1406188c527838506423b2469f8adb2422298c99c873d0e7e2c54333829b021203440598e831a350a6e57e889b1162236c14d83ef166b05ac1e54b159d922c74a048c8895b705fc0e480bd088e33a49bb87e5183e05ec56d865319f6322431a84a506723a0256dc64b01f6202c22d8e811f21265e0f58d56929705ec22783e4928f) (ReplayFast.packedGroup 6 0x322a238c6a916150bce32a86a905e5118602483a108af1e34962408d8116021c1898293011a11e2228c3a10092358c28084ff03ea1504891917300cd0ede00c811c865f0e4419390c085e732248068703094a401210ec5891541080643f889882c31a4c7bf415d843a1e820a0c80b1de904563a6823f046e429c29f8066822313d48a440cf819e28ec559873722962cfa067d25f1b9e29740478a26817b04dc2fa4005800a00ac55e86a7190a2ad2002c0bd0d4e00ac002897102b90016353802b02ba050405e80050eea044435381610d4e3214067411180560edc55940058222001435391c7190a310451a80cf24be25f455687fd167d033e1008a80800b044420d802b139e2ae45558a8705e6033c18d8ab30e6e2cfc3ae88331476090c54a80050dca1b841899152819f00ac543841b0efe033c08a42f380561ee48a58ab30efe0b9c08aca950dd2212a088c1150d4e00ac8e38c8525762a044c1820124be25f4a218aad0ffa10c40888a8f0dca1b841c985db23690806353802b0efe033c3798a8f2676161c19741158d4e00ac4c789cf140e2ae45558a87244629441908201076e2acc39b875d1b421d6c3e88833022a1c0c382857702fe0bcc8798c46822b00ac329866b192604545b443b780561a9c3bf80cf0de6225454a933b065f36a42ef40cf8056033a179c32102fe27e4146c0d903260d2a100c3211572281c4e787b922961efc3e08ab30efe0b9c44a8a951a7e177c45388b7097e248c486876f098e090c39e8375279a11020bfc1b91d890506353802b0282057655f8c85156d05060a086a7159e05743ba8161990a2ab20aed25f12ae25f464287fd13062ab470f81110bf62a3a0a0c6a700562aac567802b1566452c3ba8ab90e6e1a142cd875b0eba0504911838b20ea288a0a0c02b15722acc39b914b167e1dd40a085fb1c3d05060158ab31b42281c4e7898f152a387c25d941f098618547de8b2f1446222c0648d03025d04568da921282233b046b384c309822cbc3ae40cf8dc2134c7e340bd94e21a9c0158c8514ed02d68e38ab8807b0fb49e2402b807a00ac43c817f202a0072015c02b017a00f436980b51b8229ca05ec02b007a21f4539402b816a00f4369802b18c602d4015817f007a1b4c66380bd076e033c0ae81110f2221a4436942d0abe3ec43dc843108ae11c42c390a10022004c21688290076007c01887750652202439c873b0f6a0eec3d988c512962bf40398161053e0cba088c03d0da60edc0a040cf807a1b4c2d08d0f0402089c0ec82f2817b0edc01e8f9d017900ae05a93f5016a033c0bf803d0da621f443a80bd005605742d08451198a147c07e8a7514a629bc194811519e21f8c6c28431011a0bd494b8a2906ee0dfc561911705260a34088822f005104562d0803d0da6074c08a864b2642194c67089c9147d114601e82f38c022d520aeca7514d2294c4f18a67135625ac537858710520ca440487b507761ecc39c873b15fa04247fb815d203618d20e4c5370a723222067c03d016a21f443a80bd0da6460421887db14a60bcc70082431f3d02f67ec92f8816b00f436981c908c2033c05e80b510d102f623081c9019e2eb42a480bd106e48440bf845115022a3c52f8aad0652161c4fd89c3130620241dd87b50f661ce439d8afd02123fdc0ae86358eae264c1be40cf819e00f422883931f6229c22eeca0f215e28f22afd1451f6229a2238d4231f62299a230c1c9007a1b4c2288fab14e111463d480bc87270054008801312890a9e51483931421072605e89d9007902f6067803d0da602f40e485a11a1e21a4153822715d215a48e188f90ca218142f341c9817a0edc0bf81c9127a02f41db803d0da63eac53a41c9807a1b4c5d68141a7ee21b2067c03d0da607241008141019e2662100c45d1a1d033e0a082011bca05fc41b803d0da6072422882dd019e112443787b908c22a044c189c313f6297c5478aad0652161c3ba894310121ed41dd873b118a252c14f84351e1d11863d48141807a1b4c0e4845104020edc558803d0da605fc0a08d5888a31f9c43443b79faa00f2100c1c9007a1b4c226886c839300f443e8a71007a21f443a8eb0819f47c449e40bd807a21d49f9403d82fe00f414a80bd0392007410091810fb621a443d80cf08a2115c3c1876908c20edc913446199f626443d043b784321e82100c17f007a007406781c9017a08041db89a525990ede3be8195167a232a100c17f052a00745d6887b1ba507ae3c28c7c82f34a2468840cf82fe00f400e88730efa4b7a01ec0bd039205fc06785a1007a2a9c541817914c207ac55d88290cd208049fa8f2108c239848bd851f129227241db4461807a05e45308aa702fe2a0c0f58abb0cd220a406785a1099645fc1dbccdf1499080601e8ab523da07ae01e93e882f300f405e81c902f207ac431930a83d705e401e91ee82f300f48788a72807b072401e80cf02f202d410085a102fe07ac4928af30c8205cc36541eb8392033c01e8179016a21a40f58d8508c211940bf8201011216841db88f90bda11c401586090bce434c2c1864b0ca62e241b188650e5111c606781c90b420edc47c80fd02f2080401e80b51b0a10c405e917d1392346c8d743b7819e133c01e4201a4fe00f406781c902f207ae05a82231b0905e601e80cf039202242d0817911f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5480f42efa08e17bc9c7814b22a63d1400980150022010401d803119e2208c177843110b22fec42d8b7b0f72451435386b90bea027419083751c3a17fc21687551fd22572177c14b22a6208c2f7938f1e8a00540098011007600c41908fc305de249c9eb84691b9e10dc60b834b014a3f82177c33d208e0e8400a8013002200a403f83e305de0ae4238c31505a20a2a234c0150026004449393d705890bbe009801500220cf47a284571222052c8a985ef26d614a428b938f002a004c0088cdd0642208c7e18cbb0076007c01891bd107e0fe43cf8b7f0f720bba19ec011002600547a28457122217bc9c7814b22a600ec00f803110160c7c234833d125a208c65d84771f8610f42388227228a1acc68485c70f721f544ae93e3072524b65798015002600444a78467072600146928227228911a62f7938f15e6052c8a980150026004421884771046253c7c38c3312ba11a414788938f02096a23bc80b002a004c0088bfb10b64514353932088e3208c823938f002600540088041006233c435384ff10ae216c5d582ed237a07f2233c2811095115e2f7938f0296454c00a8013002220b458541fd894e27e4382414b96e624b40158af31e42004422b9057029607f408784711e8a0324190838515d20d2a0fec80b005638b42f7938f15e63c8400a80130022411c0fe8cf300c606942e1926f12ba3a1c7a244578ea233c40158e2d0bde4e3c0098015002201040148467208e33cc8a28b6312ba3a1c7a2839508ad119e678802b1c5a17bc9c7801500260044014850f0742053c3048615019245144ae865518f5052e03f802b1c5a17bc9c7826715e63c8400a8013002200ec014801f006207845759047021e0e847a28321070a11c4064814b069a0d2c6f182210592451427f828b201a3ff45b3846708ee13040848b2f10de224c6374aeb805638b49c78013002a00440208cf119e6451486e8b630d4e3ccc4ae447199e200ac71685ef271e2bcc79080150026004400f8031021e07d481893b512ba451432a847095d30054009801107da2ba49eb8003129d2ba64058ae8925b0a4c21645ef925a4514009801500220104678807f0c0217bc2fa8e2d0d4e46345b7882d181210b2496caf31e4200540098011007600a400f8cf1125a454c0158e2d0b1e2c547a28321070a2bac4048293085a1cec5a98221172e411c0838c81065e178c7a786bf15c92e5e30d8c2e96e72bcc7908013002a0044020807f0ee61dd43b6842c95d700ac7168015002600445754b559a9621325a9c92d22a62c547a2801300220054190802b1c5a163c5a9880915d7209c5754b5395e63c841c2858f002a004c008802900fe1e3414883a1208e041ca094b158026004400a807f00520e5411e878d05210a6e020807f20420a6a496c013002a0044575882305360a4c4968ee3085924b64118293085a24b45618e2c925b10b43c68af31e42213c37d80150026004401d801f1e0a25741478307062a1fc43ba87c30f661fec6c8857b00ce1ed4496818716050a4e3c68013002a315a147c01500260044014807f05260a3c1bf8395074208847a29047064232ba579c27f162a2bcc9c7888517d92c565798619271d2bce5799145162a00ac71686fb00260054008804100521e2494c861f0c26411c4ae827f0caa21ec5d78c4d1e892c560098011002a454c5a9842d0f860044009801516a610b457991530df613fc3a88b15002a004c0088823105a20ac417894f12220e4c493801d0b361a1457a911e962b2bcc63a91449617407c67e4af38c0e09fc579887b17d92bce00a80110026378c2d08e2d008233c42fa86a722a6407c6864aeb8cee253a574c44707c92b6e34785cc958f20b4561c6bd18112766306868f1df92696381870515c215e45eb88f50312142c31549978b223d324c1c5cf0a8a350a4bcc60109a617d24baca870cd22afa4a5c32914c525262f581db0e45251606a85b49287134c65a8eaf0ac63f1a4a0ce35219e1db249ec80707220d2a47cc54506ce4a242e4869c9197032407785b5150d22662e185cc912b06bc2a284992542019a445d329287921e64f7802b140d2196413800b014a449c5c588638aa6142a42fc0610d4120ce6f78abe904329d432c8a6a8fdb2a2c2c38a7c8fa32254015813a8f7f0fa41f181d51fb504ee3df813b14f10af615e8a528f83271454447bf827635b23b7ca750cbe299a3accf77194a0f923a9c823107e14b40c690f68e531e2c2fe85990e5212f425a87491a861d1c11d823100ce039c6f147499b323532394c78b1cee369c6a64641a1fe19041f246f1905620b454d44638672118a374d2b900cd1b4e7b091308d9719dc53b46b59566093483146438c1e13a2320c33b209d079632d81e48c6b121c26245db8e922a7c55486551509157e43f90548a471cfc40444f596da148a230c1db09fd08e6a0e9418821f043c11c806709ea118211cc4610f0e08e22a0c80b0945043e08783a101d607d46b245018972140a11cc239062a2fd2264c4cb099213fe378802b0ded11460fa8d6284b700ac18d413b8b12161c544410f88c204ec1d080490f0e461c12d810f19e2134422884ff095e4b4a087c787074201248c3813b021e07640f780811ac61334075850109fe150489193ef00cd04ee09d855f08c1096e12d83130525157e8f384f58972) (q (ReplayFast.packedGroup 6 0x1db422b8d6104fe0a7c21e8857038e1a9c218833f0076007c0188d09206a1b149c7891115c20dc49c3880b08ce257433d845b126a18442e544678f6a326c0e48b0286e300ec00f80650a5244845818c9b12b902760148c1f10460a4c216809d0052307c41183710f72215c35380111e8a004c00a8431087e10f413f829f080a409c427803b003e00c43f78af107c60ab43da880d07262b8479f8015002600440c38181224216844ae926722890e4e00a801300221b143608fcd22890a7e00a80130022249c21b8029183e208c149842d013b21643dc809c85030d341a48197059a3eda014c29f07260044234814b002a004c13f8d8b1e8a213c0148cf10cee4e3c01789270816212c422865319fe244414086850d1610c4232846b12ba03e442c814f0ffe311c823429f88d2004400a801304fe20ac42b86a70cee4e3c35986ad053d115e3dc8371802200540098293085a010496b42efa68216ca149c27f05170a2c8a9814b26e22bcc7908779002a004c0088293129e362c7a2838f05de1ff44008cab10a22c5a177c011002a004c149894f0516454c33b938f06e20bbc42b437185161f0c8a942ef8d4e0a2c8a980150026004467f86b3053f0bbc4884293853e004c00a8011052625745798f2102964dc43bc828b22a6208c01d801f0062115c6b0885b16f61f641c4824d252e0dec18d8805065a0cac5ae8371038a121c57288a70b6624ec32f846688af0a2c8a9882318120a7c009801500220a4c4ae8af31e42052c9b887790516454c411803b003e00c442a81c71c8e115c1c4824d063632ac125846f100a1ce44538379113624ec0518fe30b6a119e33486c888af0a2c21e9152853f0a2c8a988231b3e0a2c8a9814b26e22bcc7908779002a004c008803b0062093421e843f08de2302149caf31e42052c9b887790516454c41180150026004401d801f00620e24126846f053e20141908329065a0cac6558f45124e1f6498b90470526226c460843f02060dea149c0150022004c14f8af31e42052c9b8824d0ef220143af804119e21304149429f95e63c840a593710ef20a2c8a98823049a11bc1c4829f002a004c008803b003e00c440492971f861cec39c843d08ae2304233889a88df30443eb85570ec1119e8a2814b26e22bcc79080150022004c126838906f2010467880ff1756411a22bcfc31e323b8c460431b900e200c3bc8cab10aa4a5a14fc80315e63c840a593710ef20a2c8a98823002a004c008803b003e0a7c8a28ee30b26164418d86c70bae27f218dc28b248e454a14fc013002a00440208cf116c5058643a812702c22112145c0150026004414f894f0516362c13f428b80260054008828b12ba00ac716858902960c6c9c786550b6612947a2832107b20e4c76c874d0a42019412043d990622da218dc31b00260054008829f129e21d482a431b805638b400a80110026249c41a829f129e0a2c4ae8589065209fc40488770e6e30e41c98845083a429a14fcaf31e42052c9b88013002a0044145895d005638b42c4803b003e00c4413865f1fc634142d98197059a14dc581829f124e0e241268e010772264c89385530c590a7e009801500220a2c4ae802b1c5a34147f18197104e197c166801f007616242d985371162235c45a891707663aec24484a8851700ac716814b26e22bcc79080150026004401d801f00620a2c60f83d907660c6c13f887d271e26a490f829f201a3ff42c78b670496042c35484c10f8e26921ecc0150022004c4938af31e4200ac716882702964dc4020803b003e00c46788293067b0e241268e01086610d41948b672456268218dcaf31e420a2c60f802b1c5a209c0a593710ef2005400980110076007c0188389049a0a7c2c7824b0f721f1c4358431252e0dec402832b065a4f1c1b8429f80260054008804119e20a4e5b19144849709341c487790eba20141bc837503861ce43b08e47020e04245728afd1262092a147c58f0d7e3ed2145d10f04fd08b62c786bd1c1a177c247850a829709fc2f7938f0296454c008801500260a2c1ca8029051e249c6e784370f722e84488809d1a3208b4962428f98820a2e5798f211e8a0e147a285ef271e052c8a980150026004401d801f0062115c488832105163efc14f8927051e101c205910507da307c2948349215e208c65d895d059622c414983930faa344c42b843d0d6e34f2149d0e90b36145c890864f0d4e0f6442b87b90f450a3e00a80110026052c8a98f4508ae0a2c14f892712220c8423b846f07260a4c579814b22a60054009801106360cf45908d6110ba45144a786a70b424d7c18a8af5051d0cf60a59153002a004c0088431067a215c4118467129d0cf60a591530bde0cf49c7428f851e2572237c477002a004400985ef271e052c8a98457122220ac42b833d8d4e1acc177d1450b42089a14fc3211f7e00540098011007600c44178dcf1c9e10dc6298e010f7231645bd8ae1013a2f5c479842d037a401c12883cd058a0b0c14f428b9e8a0c840088013002a00a4678807f208e0bbc1d083ed06920d2c11080c9051611bc0a742ef8026005400882ef129e0cf482383a108ae24440a59153005201fc3aa84771b9e249c1f18471237d1d560a584310022004c00a8457122217bc9c7915308ee217435386b3228a168499044778296454c234c0110026) (ReplayFast.packedGroup 6 0xcee0d582d906be1092020c0410676462c3098e9c8677010462d859b270a3ef4408874b1e4e203405c8c5c80831a140208def10fe2c9419d86f7270a3ef430b939c8def1a1437b4b258d0a1bdc73b433b8d0a005c19d407f9bc600ac412921300fe026437946f7897a4402379ca71105629da19dc59b005605f419d8b251f121bcc37b8fc11f2137be62d82949bc7378c6d44ddd8efa088a6d4cddd1b522ada6f1c3c91b9a378c5384de590e6374a6f1c3c91b9a20c45354dd3a1f6210a378c6f1157220c45504dbd947e0c846de4dcb85fe098a6e3c7a91535371615a8b109b832c440094dbf8026044c2fa4dbd96d229c26d4c831153d28266d48a671422282451f4da797e22a926cbd2ad0b49362e3f087e3002530ce6198a8697e7168c00d80190c0e132c2f685f303b6365a105c20b18a9052e662878b029629b43c58bf3198a1e0c6cf8d8b0e5200746d34da9a55628fa6d3ca11147e3a1c5354d9f873a35ea6c5c729198a299a59cc25916dd1e0e2698e35167216943c14d8594b229545078e8714790cde19b915b21a135de53a8b372356299a6b6c6931141340e4228d471a05356651785891455355e54a858f154135567c78a86818f031c04045dd8bba29526a4c86b03ba21a2560c44b08fd0f261e48a5f106a2a6a10ec21d150d05e60bc88428f07181c3c184d3158215bc4a44d4190f6428a69cc86d0896004a69ac827107e18b41f6815b07cd1cd60fd861b0e6923e63a6943711f1329619a8ca487370e6c9964d2d8e0a4c343814c9794863854359802b14a1324e6498c969a23007c94c85ed0bea02248724cb58c0e1e2465a84d305ce158c94c4d0f89b245fa686c35509661d32681c8431cbe211267ec33519ef0cdc04048f991f2212a678c02b10ea1a7263ecda30bc504563568c84805b2dc44218845005a06bc08a40e581ca020236ec6dd18f933a630e8bb499bb21cc310c86d10d61884668c56f09fd33164408bc0903f207c4214cb78b4a2d1a652c333066e429c24c8080993f11f424182f5062d325e4228843035e4a6c0334c9390862d0c2a28ed899231e248d24c7d8dbe004a63cc33b010131de4428a7698eb40bc2b487a098df0ad43a28b11205e34c2636d0c7101a1d1419d84b501011d9600d801720921d943a34c6998d219dc5554c698baa16b48428aa1110219543c49433175e11b45284c638b4a203262bc33307d12c4658887a098a31f746e245a58b4a168c0404c4f8bbe178c35489c498730e9444e4c338caa2a82605c87f1f952ede14a869b00622edc51f8295176e29ac3298bb7181630cc2c48bec986742dc14a869b176e00c43298c31a57e30bc533445987d20f8c0ea8458985f29a451f8c4d1421307e19c90909827291c5458c4d1431302e5db8a6697eb1bb4009481f976e299c5db82950d3600c4329881f17ea16245354bf5947e2fb66238a10976f0a546e6869a975b183c4d485cd1dea039e07380809757172c2e684b71bf244141f24b9d803a29fc62686530132464a5cbc32128692dce35c92e696bb424c59280808f9f169c3e74b53856a4e4a3ecc7d90872216258ac7391ce50a2e225844905152c2e2cf859d010212ec9a84af58db63faa575c25d1bda1da2574c4d913fb17b436b89498be625242f649a9a19244da4d2c7470e8a08fc25e806692bb03c434885cc929f288c3de8a1c92771dfc391d1c90e4524d64058f1a9263076c69d492d888a0f8a493c7dd12231f7c0094851888a004a409c5a90b4e0202374c4d30bed020e4408bae810302040414085872a37d489186e88107021404180128eab26cc4f5897315262a5452b8c3b15111d3e218831c8d934414222847e8bdf07ec30d850e8baf2a1c32f8aa08b232a0c32f8a9c8aa71af454f43ad90fa412a0ffc1ff07590b3e16783168a070ca452b44778c1a3bf2238c7b910b111a63dc8dce88cf1bfc2ec8e4e88af43a483a442d905e20d41c9ca77005629aa1b8c90b1db60bb624385b6854700ac3d0879f213a019483b42938dda1bac149429f806a00dc831429b90ae0bb442d427f8f164a52113c78d1595016e3c4898509762b6402d85030e4234e42e9422390861d140bcc5451825052e30184e881eb088c435856f10d902763e1885c806300c419982a316e222045348b7110e601040188881082229dc5358cf7018a2f6c2188ffe808300c400c801716e221cc44081cf00fe2c9483f921727520f02018cc0d16e221cc43f80310666104403f902500823534168836111f2204c3a7404182f208541688041013a06b41b18813211e1d1204ec0f500ce0d8c2a288130e8901fe34281ce80631044422833308220e7c1b180eb20b20a54070803106c20854168888110e601fc04382b90082019c6068545011214543cf87f11a6a2ed203fc33303020bec22c8bda80830214041808115e500c61998411006100ee3298c0c8063313c837401f8ac24a6200ac87b285a3194579844b1a81004e13f8011802600540088029129e007c8a9814b1b1621dc4218845114210742a2807a80530a4c2168015003e454c00880130535007e427801f0526492c216401f813a2bcc7908029183e208c00a8013002200ec00f803108ae358442b86a7038e10f43da8041228a089c1c985c315c2257464d8f3e808300a460f809d1046004c0088015052610b43da807f0082))) (q (q (ReplayFast.packedGroup 6 0x5ec5944fed87f20b2c7ba49ad872e26b21c9c6a90d660e4a7f5c0dd00124ff27efc6bb0d7e230279bc82d1e6d2f3e5e784219a9a10847ef4bcf9fda3fac5e74fed9dd217447f5c4bd26dd3f7e6a6823f1fbe0d9c7f0cad119f93f7e6a6823f0b921d3271dc6a91c763ff27ecc659256515d635586570aea1c0a7eac4d31fa901ee032807a9fab1dfc3b691db21a13f465778609022624ec2f64fcd90d221ac22682e09f8f090c6284fc1805e0a544b44e0da13e42ec7064fbd99fa20327ddcdc71f6f197c6be4fb588ea3ebe4b48ecd14ed3e863e394029f3b4a3c5374f9b90d621a422686dc9f1f0cd48484c93805a324a7c6c32907b13e1e50b80d714f52fd66fc85ce820b163c35f81050bc102ae3548659107e0b3405542e18dd62fd2055c58f0bc2066c38282e1101218b40db80ab11620ef48b24f7b8cca31c27b8c6e50dc2004a291c32b0a453d7e56b85f29e9b2b5c2f985ed02261c8a56bcad70b4938be3638e2e9e971b744374f499e92074c00b4f499fe6074c0c04e2b8bf2136c2f64ac183e62b02116c58f045a3bdc0058e2a836b06d40b44c1198221f5c7ef4f459fda07a2794c38506423f0a790c321070a2c1e1fd8b07107d0a4e145829310d9386e3d9909a92d325a43be8a531c363d245d74e1b9e4229547948a0f1e8a295c70d8c4d14793d267948f4523ea295c5298f2114aa21ec4428a650f2e296a7a2ca531e5225a479fcbbb1e7732cc65a83a300953c864b48f198efa2b2a5cac60f1729386e70d8f211e313cce4e480809e3325a478c8a551c36183c5be4f2b8c2e427a70dca531e56298c4408e1a9e57296c78c8a550cb229642cd8f191e56295278cc5ad1e661bec32a8f191b5922f63be88bc980718746014f3394b625a42178a5297671b145d94af789a6168457b496992d2294a796c7771b0b2c5c4028caa92d325a47948e4d003a296c79683991b093cb67268789003a296452e9295196629945638a569e5350cc5294f2784422e5a4c2c39913093c864428a529e3329648428a529873187c61c4f059e0a298a3abc8050eae0de274ecf191e350f2674e83c89e37298c3c2802b13690aee417920b0576296c78cc67714a50aee702920b0d0a166c4279213101e1bec15d8fbd2552145c787c6851e1d0aee342880f10960aec4214f0fa3a64e7a786cd3f0ffe2e4a782c9670b1219542da8827107e065c2d9853713be0b34458842911ae18a424487a91de31624413862d0c5221940b480750a153bbe11d8d4a9dd33ebc771c23701d13b5636d811312f13b1633989449d8319c429b8c889d671ae47f687049d631ae48444e9d8056484a74cc32701a20d32745c4a90b713a0e43e87349d03134c60c90d09b9718442e680f701c535766e58d5d04c539ce439886a9cc703a44064e61a6c2502a72fc8231e951e4e41187929c8350047834e1f900a3c622bec84f0af9222e015888a9c2b00ac9d84e1180564b825d6c0e917591f6641787d8827f168c09f4e0d8b4a4aba65cc33519712ba62d18ae888af166c22b4dff8b323d7a672cce50ded167e3ed879e81ef167477a40e98b3a03da040c0e9010105c60b8808082ef05dc04040df81be0202071c0e301010386070808082fb05f404040b981720202062c0c5010102fe05f8080817702ec04040f78b3e020205bc0b7010103060608080814302840404019803203da07cc01901f1060600c8180830b00640c24017802e060208bc017022d047600b811c9beb28bc32f8a2a9be71dbc5354def8c1217d26f5c5f50be61bb43758d969bc708dc2d24d47963a0c8458a8e288a5f162432e852f0b650cf641a833c99ef2a7c55486a91525336637b880c99af512c5424b0d90f650b4434886d0fc2112c5794119961a04625d6c691175932fe5088387145132e611b821e937326e44e8808098f30ccc15a82371b4a481c22c4c5da32629fa17ac48305ea11f262dc43108f92cde257934c92eb25d45554b25957e463c42c4aeb9972272467b416f9fa205bc5be49478056251c4d8ceb31e2222324a3c02b247d231e31d81949023090c71c479398121adc4a88b7282e705cc040478593622cdc5314783a632454459d47298b0e2f5237bc33918f1171e1cb94388b5307ec30d872c832b004c3ee81948a9710f462c885c83cf3c1c64487050e062d340f3854b11c2247426342f585ea44d227ac29b0b8d066e0c9819b0e0912861fc8cbe884b021c22c4337888e11f210dc01b09b225020e7c1dd1bfd067e39485fd173220740b7c3a31119030e19a8336808342140618b1302de010400e877d274105be061867f0082007401581cf256a1e1466440fb9fa629c2061c0fb0b52010400e880d0186193c32583c11d4503ee8428041003a109401581cf0efa03ec66c924f10961d1c40689471a8d03ee020801d0efa109401581cf094213d400d80fb2392231c7eb864d043641240cf81a106ce4ad207dc02b0082109400e84f50dee1df425081cf0f06192407d880b02de004c575823725691e0e020802b039e01fc35393028def007443f901489eb1df404090db0c9e1e4c32481a10e46472442284d909e91286020801d0efa1e0c25090db0c9e1e4c32481a12392211427ac87f09fd12863be8c20884b010400e802b0942109429e8ea28943010466b4425884a37ac27a44258ad21fbc79680870941) (ReplayFast.packedGroup 6 0x306423845718f120d6c05d839918320074238c47117690d6e05d871d0c86250c40c804b017605bc2b8835b085e2e6403f8e508ae3190c4a1807f0ae22a1454f8ab10b1226c22b8c643017615c4442894302de35f48d78b9900fe215c4e68a970b1213824e6c6ad1b8d15c63218943103205bc05d8ba90ae23b3c1368969027601fc19092f522320c8403f8b9d020e400c5b48a9a9363293c5f88ab6928702ec49c89430e3b007414a871d12d1250e05d86cd12731e2460c87470e8a08fc25c84af194a448c63480668e3b00bc4e690148d9b1e2463a4571953e2a4c8078ab6817702ec3c4816f147e09b44b4829518ea15c205dc0bb0ae3190c966435b8f12250a0f8ca9b0cbe2a0205dc7890c8602ec025816f03e2369c1ad888d196a205c1da8e4512d2307c238cdb512810ed61da8e3486b71e2460c878908e202ec02586190a0207c46938da71c6a250483b835b20f2369c9cd836688e31e2405d804b0c32140432181f102de0a545a3906518f2250426680c508e114062c0850088e342cc6d3906505f60f9412f843108e23e7a272cd9d14f107c63c487470e8a08fc11b84e50972019c2578b1903e241940b88bda83e3190c00e90b303e205ba272c01d205e4b820f8c2bd02a33afc42c40bb8c861e2440c80bb0e3a00743a38745097212bc942894727362554045902e8177190c40c87890d9a26c405d857f23922db426887dd0ae102ee3668643181620643c480bb1a161d140b78939052a307c8178fdd04bd02ee36687890c86206460589b11cba133430f87df002607c47d7829519b216ac05d87451ce213940a84c0b90321e245d4888d1d5e134c76a87dd22b11b3632188190f12007463a46438f121b346488c0b1bb631d47398643075232ca739c16f0f121b346488c75173201fc6058e5098eb1d1c4b6874518ea1e92728ce0310ad376e6e68dda9827304c53e4ddb8d9a25a40178c0b8f12302a648c6cd1fae3f02366c78900621b349fd80408d9b1e243a387891b2600c43c493a1039e08dc648842319fa0394928816f00620af407d41cf8e8e4e6c3a2902f097212bc0458955128d05be3c4816f0d9a088a0b7c789039e1d1c1108745095e12e45c48e4d14762afc6ed8a5112da05bc511838d169e25a414a894682df073c72687890e8a12bc25c816f128d376e3c48745095e1d1c67e82371bb638d6409880c9bb72e247268a870f121d144ba84a5043a16ca6d3ce9f19f934de2a184fa99bf16742e685cb01da43f263bc9690f0a337a634c0e524a130e66708a5083ab075400b4b898f1231dc7e549cd910a00ba4a3c7a10f4a15a429047bf8eda086486842ff87c61efc22c82ff0ed124e676689688df3022c04386f8903324e42d68819139a187c54f801d052a1c7493b9114927339345c44819839e16244a386fb103226c44e68ab712722ac24e6d43323e1251e4a387890f522aa47288a74928f1e245528e5114e120665cf91ae82df187c407801d052a1c740b789468c870104651888114d6328c4408a6d039e1ab4041807f10ad13866d38aa2839f073c55c915514ee220456c8a86839f2ae40e789cd22aa13842d6821d156629dc03f8881175e4c1a270ca7718d230e479f8a94839f16b403f877d1566007410e93070efa007410e924d15662ae403f803124fa25a2041cb99010611d455c87a910322e640418475152a1e2455f8643039e31a454341cf810611d45cc8a76810720640418b990f121ee40e78a9509c22a4c69b88731a92472427f41cf839e13860418b990f121ee414c87a914e238d4721887b09c2205a2f4c08b010e13fc2f441cf9732073c0158041157d073e40c8b990f12073c6ab87d10b1e184c28c8a9e839f376c0418b990f121ee471a84d1159e073c5438c6914ed073e69b81cf1ce5376e3dc8083103233dc71a8ce7897e177a5ddcdc7153d2736020924c90331ee417380828a3321cc40b408397321ee480389cd200a34dc739901919ce2eec3dd8b99200e1ee44e690051ce610c43c488731032405c04183a30a31339e5cc9007139a1e2480288730c3e205a5ddcb99200e2734802878910e6205c30f8b99200e27343c4900510e61ee440c901706fe39cc2188d370106350422483a31ab60b8481e8a32939b405c5cc9007005611d44e687890f7235045d8896919c2339a4e6c9cd1bb619643dd8a989733497c5dd8bb517320e9475c4bbb8c3e2e663c487bd17762a945cc93d91d712e667588dbb0f7a2eec5528b99156e3fe432f8a9b052a3ae44428bc122553fe675c87bd17762a9492f888516fa1ef45dd8aa5109e253c76f8eb11b76180c6268a8e9e3322148364eb18f121ef45dd8aa5172a3ae25ddc7bd17322adc4278bbb1dbe253c37d87c90f9601fc78c93111d6220fc1fd83f90f662c1278ccf1924bd2eee3c48eb90732207437d87bd1732181c3098a8f26221fd480e4b999d72010480f87bd109e1e247fc8083074a3b7c4a78b991b76409c5478bbb1d0e0baa813c5890d7a4bda5ccc7891102213c7fc83a50082407c3218b991c062a3c2c792f6a04b1af4640501f8f7a2a6a80cc2e10892405e9be8a708a33292c51a838106421462803d14b1565401655887bb156d40068c78ab09c43180c2d18e210be61b6c7f2421b8efa086a7fac3f3215d3fbe55582eb1b9d2ca659482fb0c96193c2b380129653)) (q (ReplayFast.packedGroup 6 0x187443e942c8c4f21ac22486dd10d11876015821f10520fcc41f8dfd106e176c1c28b508c07189c2ca820725610f2e3d1829719820f12165c2cb229a259210fc3cb00562cac10f8ce102de1e2c41b86030c2e288c1c18ed28c0705bc4ba93d514ed0f2e1f98b2b043e0f2c23a883719c2184c2ed43cb906e2a844f8860f0c061874543865f08d9087e10f881d06fe3b4a10fc21f165620a41f988370f161df40b789cd107e11d44108a6c843f0fcc1918b2b210605bc676837f069603245a78221170621ec5be84750056236c4148837076620fc16586530a72176c3a088b9114a173447688dd0b0a202c07488091aba259410f8297078a0f2c0df80a502d62e444dd8efb154501ce039816a965739345954c6987063faa595c3f306460cfc6338c6918ee31e4772943704420d3ca198b2a98f331dc633884f14fa20a41f9883f0ca632ec336896f003a236c191833f07661df43a3822119620d3c92c87b52652494c4528231119e02841c180dc98ef31a44428c67003a31e48364c6998ce213c41b833f076635dc00e875107e639f43a3822119620dfc6934c67906e319c6f98ce098cf31a46338c7718f30dfc6668b4e98ef3c64633cc67153231d64148e3698d320dc2ed8ce098cf20a41f9833f07663cd4533884f106e20fc92993d50bb5236e46d89e718ce27fc1f983b318d22d3c1108747286e1e2c4f7826d1722281c23a89f298d30dfc1c0838313ae274c30b8d7898cf0e1446d89e716a312ec99f48db99c219a432f89f313de21e446d89ff16a2035c4e9861d24ee09b25a8c5ad003a0fcc191834b06fe3fd467489d291b70fcc19188db0b62430a46dcb5113ae0c8c1f9865f101e27bc46d80d1069e08844498ed691b720a4191880900d601a40268c6711b623dc0b5820f2561319e41483231012013c1f988eb12ca0e146584b518cbe21e40358069009a20a41f98323071e10dc1a5926923e603442d8816b101223745a8820e8917122c7654c3991062f122a8c06500c21a8a295c48d0c523c1c2958551181712a473584c68a5b2c0c29685371d7616e25e3c4ad213e173a4d8c17d07d10b6601581e5139a0b644d88abe939b00ac12d8c3902dd0b660f282d9139a007463390e8939b00ac41b8c6885b300ac41b816f001e49b43d48ab9286e48dc110823f05b238544e641e58056079453b49b198161d120f2c02b03ca2f1c4d8917702dd2f1e6059202936300ac007926d047e50da0f2c02b1362288c5288321178e07943428e4d001d07960158a51064226c45118bc70ca631d45898c0b083a42147c1874503ca224c70a922c98eb00ac55f800f052a31da5e3c653005649b433f867b157e31d455e816f110a2f1a63ac02b150e035c3f585b507da0fcc2c28a650f52431c70a8ab8976b404c00949b1805631d40b789b1001e302c72149b18056194c936867f157e26c43d4840715722ed4a1b4c7580561e046648f1118d3003c9368c67847650da61cc78b04b5302e22d8b13246e00ac33f943719924e8416c82d102de28ec5288abd245a0c8460583e907ce10c437b9297092e435c5594c0b895e05f259bc3411a452c8e0bd8b228d5715dc355870295d7202c68385a483cb29dc0f280c9150e035c528800f0836464457585b3094a480c4254aeb8b0a1f44157c80d0efe030a0f2cabd0716047c0078a87106e31ec69185b5152a161410e8005101a1ba407e85e70b060de41578089010e090c3f78770820307940808e60935b09141bc48338c2a26b2095c0ff06f1003e55f829902562b2c5ce8833159e2acc25d874d044e2afc00785990bf63d544de86a100ca14fc575823703752bae4d882039a620902007d0b310662a8455f8aab131e2a547018d571a4218b43da87a90f6602ac39c873b1dee003a0ddc0e90bf645bc7aa85cf137a012c0408067099634da095cabf05321ed43d98abd1556281c4c789cf150e25d40958b370376080c3bf8b9d15662a8410e89f11fc61abc2d98197116a2c0c48b8fa118e9080e5438745094a12bc2d991ad0b0a2bac10e41bb957a2afc4ba8b370d4e2aac54387b50f521ecc503898f139e29444d88c3919c22fc451188b1116a06ec46b8429122e1c2c60587f5173a339463a87450b6646b42dd8c67095e1614064820302fa4ee40634b378ee61dd43bd8745156628ec25284af124246b44d884d315ae3362095caab157a2a1c4ba8abf0f6a1ecc503898f139e1c0c38287f70fea07846348a51166e288c9ed8d2d116a245c63a85b30b76201c090812b1e9d31d625294071c861234243875b15652cde53b8abf053225d4443810f072e2cdc25287450e9a2e7417a83ed13e12cde54391ad0b6616ec304821d0192054c59b912f277131a65558a870e0a281c4c78c3917e201c470c81b91a3530e606b85b517e236c260fc4432596145c9c34c0b950e2afc55090b3043a3f8c3558ebb0b6612242854bf199361ffca0a41bb914a06ec7854bb5846a38525cec77f04b52e66476822a96db1e341114ad5863e2b5258cc8a5116a237444d84891d75003e3818577001e18a24f8d0b3106620fc55f49cd947605bc5328a51247e0e3c5a749b19872299240cc01b128d1c76118823b00ce05cc34f457193e2215a238d0b3052a1e121adc16f0f1202ec4a1807f06b60e64659857108e24f64701897c88e302ec1ad83990f12) (ReplayFast.packedGroup 6 0x12fc59e89eb140e1ea45678a0313ce25c41658f06879702547cf89f6812b278c04a8093012e0f2c4ef87750ff61ee43e18a0710f2111c435887110ee21f43538a0313e6196438343cb8796280c13a89d7000e2f0c4ed43cb8abe10e41f683cb1141157e43b855f140d0f2e5a183290eea255c3dc87c30f76281c43c89fb106a0f2a21cce8d087116c63c6823d06c2309467e455f812a025c2af459181fa346a2afc7c30eea1fea29cc17100cd0e06718830d8d521acc43c42c1870a0e2c4ed89d313c609d408789d684eb0c344ff838900d201ac027806d009a014413a89f5061a27fc3bc82c0861b0c345018539140e21cc01583810abe1ee40418e67061a280c29c8a07221e278a2afc06900d6013c036804d00a209d44fa877712ad14e6133884f08db39341ad438d8d5a25f21c0c30d14060e0410089da87030c345018267069f0cfc2af86771f690c3613a8267061a276c1a789eb070211d430c805b06b50e064f9838113de393400e43818126025c32c86a90e0d0d3e034806b009e01b4026805104ea27d43bb8095012e1fec04187c3140e00544f1430d80d201ac027806d009a014413a89f50eee01a4035804f00da0134028827513ea0254048838126d10b0604a809126d109d64f182c113fe0c343bf82748583013c036805100d6013403482c1160a0d3c1c644398006281a1c6c7a91bba280a186c38913fe013c036805100d6013403482c1160a278c186834f91021ea4501430d871227fc1bf906c85971af44f742c18efe0c344f182cb127227fc04a809105821da4121838904e50b2e4f1830d0efe1dec4ff93d9059509d6729827485970b2c50189f3159e3bca186c30d0efe1d1a186c9e313b6099c4b68e4304420b2c501830d13fe099c1c6802b02d62bec1a7859b12850d3e66c834e871b1e843d287dd205d0d3e13689de861b0e3c13ac77b04e90b2e3bf8747044608843a284a513c622044ff877b0596276c1c782748597106c165884b13de194c21088e513cd0b2e322921485831ee44ab421f90b2215c0e3820f043e2b844f7903513d5087e4db90351365083e36286c11511066616f830c82d70b640b58a65106e02c4007800714a2087c12d820f016205ac532800714a2087c16c8837001e46241608e110a2e448c3f882fd17d2096c9948cb927420662160d32919fa1474368864d190647349cd9242843f0b64994816b14ca001c5288cfd043e0b04406800714a2204c3b28cb88583087c3ef816b12aa50da10fc16b14ca001c52882d90f424ca467e880d10260854a1b420f8f3e145c89187a126521d1c9d082150333019c0728173261105ae0b5833926f634c460f84450a3a454a0b5c8370162003c1078813033249b437b817d02d64de4594420f880e38520dfc6d5088a3e120ccc51f24924ca20c7c00f01632e24058416f8e8a1d1c25e823104762eb4033416b9a62222a058c16b016205bc7bc881c82d71e2c0b740b194ee05bc662816f157e1e2c058892114a102c641b86130c0e187c4ba846c80e7180457b40258c36054a003c21f11b620a41f98323107e1ea43da8539000e16b4012866500e632c41a78023114a22e446788fb1fd60e441c68227146d01ce1108795000d009600385ad10520fcc172883f0a721ed446d833f00e610e401280b104ce0e3c01787410df63c8a058c073087220a41f9883f0f6a1ea40b5407387660cfc10f82e510520fcc41f80070b5a14e43da87a911b60c8c4c38a9d247e224c3a3822119620d3c0cc88a51172233c47d8c68800f236c10f818f130e0b9454183bb118a235c4148c9b157a16441f9883f0646001c058834f0b6203440398809041e0f1a0c7c59105ca20a43da83f30f5220fc21c81bf150e001c0b5c0b1031e4ac416082071e4a23da058c02510520fcc41f85390f6a1ea446d8323114a22e416588dd11da23ec404822b058202c40b541bf8872009441483f3107e14e43da87a911b60c8c64d83bb1172235c46288ed058201cc1a5838f045600240b5c20725f901ce4148c9b07e620fc19185b101a220240b581bf00e510e641483f305ca20fc29c87b50f52236c191833f19620d3c1c880230332229445c88dd119e23ec7f585b101a220240399223041f10e421d820f166901ce93491f300e6083a2c8c82907e6087c172883f0a721ed43d488db0646188c68286650b222a1c4b789af114a22e445a88cf11f6001c3018cb1069e0e447f5460390520fcc41f86650a72236c191860310410b9641483f3106e00ac30e883f126637ca160c82907e60c8c1e392b105ca0b02499c02b0c3a24cc5a8882907e620fc41b833f1c12089c6f94933843e18745394821859620223d1c87d285a208233ac6d910fa4c7433a461d8f521872312c87d0fb6189a30ec21f03e22ad430e887d285a208430e41f18c3a21f43d483850f461b740f88cc70cea1892410c87d0c4e3ec43f080288ceb21f46328fb1002518961918b8310521ed446d83f3107e14e43a0805912660d2c5a7861d0df600ac31289b70cea2a2454c80d10dc61ce477c82ca8c4b0fcc41487b5107e1d041918b830a72236c45288cf069622e447d8d051fd63c5c08f88b5169e0a7c30188090412226c97487390c4a4bea0f8c3f310521ea41c28b4f044200ac0f847a387e620a43d48385169e088401587a303e320fc3ca81f08f47)))) (q (q (q (ReplayFast.packedGroup 6 0x13d21bec5810cfa1cb208ec61b03f60e5c1b08363047e08dc07093430b4a12ac2658581094614fc39640c183f6460c0778f811066105c0ed83b722620474060435799fa202c30a8562806b043c01a8333144e0d5c518837d0c2a18245158a2d131214b451c8b59182e28ea296ccfd090a0ccc513895f09fb013433484fc86fb0134087803506ae28c467e84850666289c4af85e514560df451d802b145e356432a8b59147213f62d989ed0f6a386a1bec10f0666289c60b86ff145a1a9c6c3435799fa0ccc405810f072e07ec30d85e514560df41f691230832106c1ab8a3902a633d46828a2f0cfa43b21bec61b0bca0df427e8fa50a59179667e880b0ac703bc566452d821e28bc30d81fb072e14b451d8e8310fa157e2a88c9e8a5b0ccc51386ff0d4e1af46c38a2c89fb33f440784af06c90df61cb81fb0c3633f4257874d0e8a0d6427b815886cb2e743a2429f9daa2bb44bc914f1b2d05360fd83970e5e158c39a86d70b02004c8918e88807721f436c872e806f1b5c36d8012806b043c01b803514560e5c407836106c608dc11f80c901c24d0c01c911d029a364c12d8a2f1ab23f8c2da803b14710536257877f099a30fc27c814d09f900e625780391476373c3e18e43146500e619483b3005628bc6ac803914660a7c1ec8a34853f14549cd40398efe13348684037806a448c087841b14721014513882907da203c25c8a2b107e194c3348df51c8628c45ce81fb0b02186c9b1872d09f21b3c6ef4035872e18540778f8106ca448c25b8ee30b9d00ce0198039159e26fa019c9ab006a0a7c4e780371cea269c019899f06fa3104296437d8066267c14f89cf06fa271c01b80351cea0e144d38c41134500ce019837d0ef6271a21cc4d305ce0f2c1fac7650ed900ce1be89c7071200cc01b8271053e273c01a8e7520c60de44d1831f0442269c4d58405006600d41b38f650bc90a7e1fa89b3007226fc26989af053e268c21c855f005626dc2c4877f21a208dc680874a853f157c4cf837d138e0e3c14f455f87ea26cc4d7837d138e00e44df8033006a157c4d1855313360e146c7460b89a61e1c56b8aec8abf00e44df9179135e10e401588e5136d154e3c384d30c123d3221cc02b136e194c32a865f1376049c4e543f5935e17541fa437d807226fc567837d07ea26ba1beccb3007226fc3be837d102e26ac44283a51e750df6659837f007226fc3be8033006a17f43058815135e266c09780d713462ebc4d54039887226cc01c855f175100e64e38553139e1dd42af8037006a00e43af8761100a1ee4435843106f91916434886b23f20b822d7c40506663eac99b82e08ac71b6ca0d455f8ac6271c4d585af10fa157a2d7c04d0c8a26ac2d78563138e00dc01a894d007226ec2a993610ec2333c4e787fd100620143dc89c3005621dc4db89cb0cb220fc3d9879f0a0a18c40c690f707720df2322c9ab0b5e268c2b189c70ee61de44cf823d072a16c430ecdb32245180e2fd8f308bcb0324097899a8b5f158c4e38385053d158e2b185af133e00dc01c87c30eee1d822b1c563139d16be21c89b313560e8c659456390f626aa296c29f134510e621c852d138e00ac2afc9cf0aa700dc01c877525a114b63a8801d0b3614b4307867b1df914b601589cf13761acc01a80390bc910e64db858f1231084e3bf84d317ee1db427c874b0426158c2d2894887030caca22430d809a1b043618d05059a197c4138ae10702326c1864381809a2f5c2c4852c861b013416685890b6616d429b819716060ff418686c30d822b82186c62d0772216a160ca93150a2afc0288f0684eb29545318d0514b1025e74e8093936a20d454f40918ffa209c3ad8a988113113c1f182ad07ca05b403385291b4a05dc242806902b636048c0802b03661e443cf88450f7221cc43a88771096194c6a68545101a16142d2808915462a6454686ab0d524034263862b1c16247a044ca671e3a369440685a50b0a0f940ad85b30b6a03240488fe706c6022411e83b0811303241b1837f0442009c40685a51e3a047c91084a9123622bc0228a6d185228b40448a2e812316cc01385b507ea02444238a97148e36846a3409194d629a4044c04d0d5215345c58f1515ce1ff43ae406d992e291a035c87710e629ca034c2b5055a05dc0b6851500cd01462a98a92809f15c414a91e28043013401085af008d01364f1804f13d6024c04b804d13e60c34384404d809a27fc13a93d513ad013e4f1827513ae01344ff83a3009a32cc4ff404d811201b4035806900a20134027809113ea1dd416089fb12ae1ee49d387a0858301a4035804f00da0134028809113ea1dd4044824315fd024613a89d722ee276c160809101262b3c4f383812712274a1c0c27513ae45dc4ed83210112096412182c1079627ac1c089f306f203f42f789e2879716940dfc4d31fa1065672b85a4812b216c42e88011995022604489f3012a27dc13a89d716de0e044f5408984ea275c04a89f70f0e01b4035806900a2013402783cb032a022404381bf160a1fbc3d48a03059721d40bc8e42837f0f2c0ca827513ae02544fb87870fb6281c5b7876d13d612fc4f1827513ae19dc56791771406279c4ed8f070d7a001c4f781bf13bd06561e5827513ae02544fb8787059627ec3ef819485970f2c4f1809513ee09d44eb915716de) (ReplayFast.packedGroup 6 0x1343d9805900e2246c16c8a7c84e7176c13a81fd19ee06f20fec9b5107d06f602680330bb604ec54f8a391526262c54282c11551050e02680330056014409d810f072e07ec30d887d028606f404b83ed2246160413a8f031d060ca43538653101220fc54f8a391526262c542833d0a5632220dec02b193e0bd423e855124821b743974143880a0cda060c4050285014607783970c2a13d4028912280870304021861508ae105c27a40438182010c01a810f072e047c13981bd078e20940fe906b26220a5c4cb830d1a4a29f2186c04d00663e646a990f50e52161c5e5873f0e6e229c46089230a06226a14bd31120d620944038bd5061a29f414b8aa8861b201c3598bfb06de178214bc04d00660cb419588071aa6047c19f8bcb0ce63f4c21e836f1a7a2b842f188c901b60dc20fec82503fa0a5c194830d07da101441f8a62878f13241f69123080a145c90583c703fa20fc4a58296878f482c3298dad065210dc37f83c70d4e056c32644c989d613dc53c8a7d150a07f43598c171046216c6d6843106662c8c963936b07ca2d740be84c90956263227bc30d0a5a032427b83628a5b203c83585870b6e12941b24503821238f2275c653061a07f2253c19103cd0c3693882970ffe482c2da833321950a5e019804d1f863e6414b8a8b155225ec3948ec1107e499c8cd4297809a00cc7cc8fc3094e34f44608ae11226234c14b8973145a0b642c68edb021a26b216cc5b30916501a14bc04d00663e647e184a71a7a244c87a901d1912123429884a883fb29e453e8a851e1a1acc41181fc837b00d402180c104e6047c20d82d9210e194c58982bf061a13ac92b804d0066106c311839724e23f0c7cc8503086e373c7278b7b0f7222dc3d088dd052e06f2281c04d0066474452b8a5b17aa16cc35988a7169a177c7208e4889d71ffc4178f6f12ce295c52a86b30b6a1c140c893b2861b0ccc7b282ad04662bec4d842d98182010c20d8273072e0b645478a81154a305c2c38a5f06661b9c61642d9806a0304021841b04e60c3463582d8861b0134019882b0c46200c40387ed1f863e646928beb0f7a3f4c73c8a79114e10c48e8858b1252363414b8c5485b3010c06082731056043c1cb880f061a0324616831f066620248e3873705b24702186c5b509d6349453c42738fa209cc281830d1571140e20d839718d6232c61684f786d20ccc0888cfc861b106c0878a3b243e2acc635810f072e203c4658c2d05b32e746d34273901e003a0fec033053634840fe422d94b229547828a5a8183010c08780c1082e08b430a84f4845b0e5c08f822d04e60b5460340c18086043c08f80c1045a09cc2028333062e110c17883e284e7380c1cb811f027609cc20d822d066630b406482d91096194c27585b51f7229ea16ccaab1866232a116c04d006604ec701822d131e28ec5558aa118662a1c54a8a65058327a469f833d03cd08b6019804d1c0a1bfc42d885705364dcc52c8a5714aa10fc3e487bd114e4114494822c84e7203c8598887001e1bfc42d843108f60fb4202827481830e5c30a80ef0bca4d0c028c4b70b9e44bc0744043806a043c0fd861b0086119c16c80650a52160402885a90d4e1be418b82730bca0302139d0b3072e0cfc13983b3080a0b0423c830d0862216c2eb42c1809a00cc8598a9f15262afc8778d5305363cdc8078ec30459014623382d90b0214a4021861b03f600d41cb833f0ca61a342a282730766014427c84bf061a0b02277c77b145913960268bcb0a590c36859830d09dd01461d990b309de0c3402888570efe4002186c04d027620fc186896f09ca29ec87b818d0c590c360268033107e158c4b98a8921ee27740c6830d171513be026898f157e2a1c54a852d107d119e4418b5685b3186c89184f5008607ec01a8397287209ce859875505b209cc07e81530192119c6aa8fff14f5119e5e5872908ce29647f18a6288cf00cc0268d5306521bfc7cc80511a7a0eea16cc04d2166263c5508abf150e299432f8d050f6632243da832907ee122c84d42739c9e400c52c40438c3607ec3af837d22462d6c91486fb006a010c23380130afe1cb4277878504e60b646a985031f8513be0fd875f0c360df42e34467a24606cc1398333164509ce019804d0f0a09cc5318a6514ae259c52a89dd0e523b045709267212909ce02680330c460e5c19482731c9e3e6421b8e6508ce373a139c707157d010e30d81fb0ebe0df48918b5b006a0e5c0438d3b00860e5c0fd861b06fa448c38492290df6043c3c2827305b216a427b84ef0e8909ce0268033072e448c38482dd0c4609cc3f783291c9e399421b8dcf1f86119e07e8b7b1f9e054c45b807908ce03ac46e88fb1012019c10682bf0f3206f61e283cd031a06f23f7c04d00660b745318a57144e29546a987291d821dec453892f0af61fbc42c8fd30f72297c99e893e8fdf10c442a8e7b08f109ce37f827310b51d7e40786a70da21b54009875f000a19dc55f86ff14c6101422182b31b191d7e1cb86d10daa004c30d81fb1a76010c3539229006a043c407870710461bfc42b885b0f7209cc8918405238e2e746c8427388621c2423c8a57144e29541838c9d0ef60dcc13947418ef628aa384c4431b1a0bc423c470782d60a622b1c04d17fa3b04296cfa321ed13d62f28f80806b0e2401a43b79046)) (q (ReplayFast.packedGroup 6 0x1341fe455f809a00cc598455b809a00cc4c9415f806601340af452d806601343e945038066013475044f9809a00cc61d44f7809a43da27ac04d21e513ae01985948993013482f44ab80662752233c0331c3d115e0268994882f013475443cd809a2b921e3c04d1ed50ee60198eda872700cc73f437d809a385a1b8c033009a3af21b7c033009a28121b4c04d1e450cf6019804d16fd0cde01989f8853b00cc026829c862300cc6fb430d8066397a178c033009a387216cc033113d0b3e019890a858b00cc44d42c380662bf2160c033009a2b8214bc033009a230213ac04d006634f2119c033009a229a116c033009a22da03cc033009a01e20fec04d1149078602688b880b3013402c41bd809a22d20c2c04d1605060e02688b0829b00cc0268952828f013401987d4827b01345974137809a2b9a09aca6d072629a208ec4051259043e698853f103103ce864834481d7163c81240cf83ae3342060c32914c102d619a823711f1025e41788608127134c3bf82e712421dfc72d40438f0e231a01acc511221007e00f8dcf14b5007e67f8dcf14b1003e0318946800b010c0028609001e3b5400f91230b0200d48708545042500d6269893a803f010c002800f09a63b5449d801e801f010c00281fb0c12003c367837d2246007a007c043000a003c2028097006a1c4400f4035800a119c0218397001e101404b887d21660ccc0fd91830c12043c049858115ea1cb435386d70026110c01a847915422afc10e85d704e634d2049c3972872003a01ac6a70db61b5c2be885b00260acc625400f8086001401a9123001e024c00f409788ce07ec3049183021e0e5c2af814c8127182438787190299007e304801e801f010c8c1800508ce025c0fd8b5f001e00d48918609021e0e5c05a80930d4e16a46c3855103c102d6007883f04ea175c71b8c5c806b00142338097008607ec8c18609021e16045af800f006a1cb43538093107e21842eb409390c228ec5508a65156608742eb862d06520ee494b40358086460c0028467012e07ec2c08b5f001e0194304810f072e194c41f83ed193e43ac00fcd870239003e5318ab11c6e2afa002c0430c12460c01a810f000a02d400783ed2246101429484b90426007c01cc0931e35007e01985db107e2a7c4c58a851552298c5588e550b120ca458a88090b66007c39d80a31c51007e0fe837914720934558400f80860e5c01c800f0996033a007c39700720da400f800f008618242f981370182033e67e8360818312ac27d853b0a820d8201cc01f001e001402191830c1200d40878397046e0f2c25c80510996128c29d851509f603041b185f3168e0c7c07e920506f244ec1268038818304dc2f9405199fa06f200fc043072e202c62485a4801f010c1cb800f101616941b082332685003e05a80430c12061400f80510182003c0f786f50ac204f42f940c1808618241cb80c080a3010c05a8185003e00143048397101e132c2678051019e07d403385f1026a4ee41198368819f0e5c0a34051872e1bd40f781dd2011007e1cb822d05c21bb406781f500ce007c26585eb19fa1c340c1805119fa0da411980c6803f18242f9813d003d033e17084490dd618241cb8479062203cc03380eb02a617ac27c8c19095e033a116c60907a604fc2f88c1927710616021800f03ea019c11683970c1208fc0c2422d89c644b20c2c369026a17ca0a1cf490be5003e05a80050086460c3048397001e03066c39138801f1a6c1cb86a7001e0b84376844908f20c4403380eb0362171c4e48185019d003e859880f001e221c62d885a816b010c30485a1016a050c06085ec83c344a40334143808618241cb880f0285051e60c80ce8287134c26580cf04b63062067c0e12772054a056c04d00660ca46e786ff086e393c7cc8fc30ab6387403c80ad015223ec40482c5079a0b0c3cc40b58086030405a85a10c1217b205ac397008602d406086090b42132c89793b90be103060218f710d4e00ac002880f110e0e5c06080cf080a0ccc99b40cf901e00ac00785a10f0a3f4443040c1800a203c443800f00860e5c26984cb19fa033c92e40b5901e16843048147026a2bbc12d80c1016a007a067c405266d03062d08aef04b618242fa80b58996014660c80e0800b010c3048397101e106c02885a1000a03040a3813515de096c05a8609003e132c4e480e08183106c9788368800b010c407800508360e5c30480b59b0e4bc41b04005883620dc1cb80051ee2421c58986370622300423c4051821e010c8c18b59083600d41cb884b00a230b41b080eb0d3a151429f8043016a132c11b80e0816b08dc2d284a301c10146304880b063e0ccc67e8d8709961a9c2f980fd02260de437a824313c248bc06780b48087010c5ac804300a2043c1cb811f028603020dec0e106c5030601585db037a0304116840506662e8c223815b07c609cc23c81e10e0a29f454b8f73171509ce17882ce8183013401585db02760cfc67b80c112e629e454485b51a0a065c3d990f6818300ac2ed833f05b216d406480c1107e1ecc27240c181823c6a0dec04d0bb604ec1d9832904e606f467b89b50f6a0fdc3d9829705b22f2c16042d994f61aa453e4297809a0b620dec04d076609cc19485db027606f44da87b507ee1ecc14b82d992e629e4160c05912360b6214bc5e117fa) (ReplayFast.packedGroup 6 0x1e240e7490b973e0052446c015253a0e9243fc015074a033c1da8b9f265d12265388f5d18c1005643f8489074a3b3c00a8a3e90ff12241d2887f10f62ea243fc87f074a00ac1118589069e19a45f6802b0446209c95f84e91b7921fe40b8a6f0912205c1d28837002a44ea244c88d10fe0ed41d2802b04460d3c244943312d5122641385890cd22fc42d987b50f661224314488d90fe0e9495f84e91d9d21fe1da887f111a3254521488d90fe0e9401582231d0e0d3a43fc87f074a0d3c334827f185d21fe40b8a1b074a00ac111882710fe1cdc2748a1c90ff00ac1118589141a0c844044817874a00ac111834f0b1219a484b47699e0e2f2c5df8c868913122430ec0592131062e052818b02d10e961d285ad06b50e9695f8837069e19a41d2888d17522e6c61743a5a57e1e3c1a780b1106e16b4238846d0746181c1da8769074a18746208860874b16b4058883708e20e923b4c6cd074a1872366c5b1191612e4891461d9a5e290a1d2c3a501ae34bc50a43a58cd20e9463d8a14874b19a46268973107e34841fc829b0c990d3e2d683a506b64afc50c8a6d08da0d3c79d8c35076a32521d2c3a504fe29b21d2c3a523b213a601586cc874b1e241d28bb114d90e963c485ad106e0d6c5cd823d073a16c430e888c869f16b400e82230cbe0d3c555887b0f122ea45d88c12869f28642d6801d0446197c427835b08da30d46268bc3148d086e10d8c19128216948bf420180fa21fc30c84e910361e3c1008c03074a0d3c51f420180fa19dc43f8619103613a43c782010751187e0bb83e48af70a6c16043ab8af60164497407380e6007203ec3ab00fa181c2368a7480fb242c5498789075628840838a75186e2aa4236861300f911b6841846c875711d4015861f14421da43c483aa8c3f1e2430f83ab8756205a3b4c6070c262a4c2ed891515090fbe3ed87690f420be617c83ee922b1e246268915149d246675a847c922b2ec453a490ba86629d226bc01b09ae45f22d1c5a3168d1c7624c87448b5f0cd468343b59216044609a86a7161a380c1da859b286e16bc088939b101a25a428b8cfd0e3a00ba1dac6a7026a2c34701829512d20ed4003806c876b1a9c09a8b0d1c0620dc48a8cfd0769245614a8f6c92271ed4488c7b30309242e3d488da8ea7034406c875291f72a8c4528a8c91b72a9454788a58d661aa4058802b044516be14a859b19ca2032228cb150b8d0c16210884a82ab0e5c91d41539c46381453240bd978a17fc8878c3916c205548da840b1a9a1a5c34282ab055a02f437b80e327720f8c235846502a502f62ff8599095a132c26a8f2f275a229405e84fa82ab17fc0aa830508a2038c15588da88a3443c53285ff08a2296461c8a5b0d5a20b42cc85cd05564ee45c08c0914b9135626a8d7282ab0ecc2288c390b5e0e84024815511b7212c76e88a082ab1a5c15593ad11b63cbc0aa84ad2771236e07184cb205516be8878c39005d1146342934725b50b468878c3916c21d1c3a284bd096a2284787894710960b446a6435190f203242e0874d109608841f6835085571a5c6a68685055620621ccc3a108a1033e1cc887b08ea2e8c7d585af019e3502337c66f0e1d232e6f48e6291031f241604223844629ac44088851c9a29ec2ed88cb11b60e8c6208a45286635ec50b8c4d151123de21e8eea91b7088c5358e4d10f60d6a45cc49d1171232e465822314d6393443d8bc306b5232e4b4822314d622047268a9f10f602c46338a44918f25b46f348c58296230672680ba8447088c53548bb8f522a7a111c8bb15b2328c5d48789142e2a245d88a45044629ec23a85db189922ee5e08ad906b522e626a92e0916f37142d245418a821bda45ac3331f511c9e045808709fd0bd6392872705e9021668c84bd010922c648a82c084ff0e8c13f48af96d60a5a453c333056a398a3dbc1e10f6d22967c986f488bb11d466e887308ba30ac6a447498f1a1d2244fc78d0e923d5a44dc0e90ba11bae3758dfe90bf019442f4893a4824e42445c4b50ded117627f801308ba21b243cc5d30b9e35347c180e88e0f0b14383486b81e24442434c98101d120ce9cd874c86770cec3a648298976089c76c458383b6160a22dc08308b520865858f00902b08a41fc90228d3f2ad41c28a4a828b051409c85ce8b930ab491a445b8f7a2ad212dc59b19b2096c57d9329055a43a212dc4b50036116c12d817b010e3e44199874511264d121b2c59b06c9116e2cd8e4b06cb12d466c425b86ca116c3a2825b06ca390c22dc17b03ba1a7c0ec859b08b612d437b9237018d0d960bd81dd188a17241b247ef870a0d223f6c81302fa193a3eac7b10f5e060a3e9caa7152222ec354802b1539137670384dd146d1e6611b8f648f2720141c4824b08ce316414b475f9c661e2c64945e58c5a18a437f85e48eab1ecc3a9c2c303051c6673c8a8e8e1f09d40c14381855a0a0e141845882030c1c882847a806700cc1c0404d809a0402386c04d1c311c26019804d16311c1e019804d1fbd1be6019804d1f9d1b9e019804d1f4119e6019804d0f2519360198d2c8c6f00cc0268b728bd701340198ef8849700cc026824a8bcb01343a94281809a0a022f0c033009a3b1a1ddc04d0775171e026919c8b5300cc7144595809a2c02198c0330661153e019804d0a9d158e026867887fb))) (q (q (ReplayFast.packedGroup 6 0x4c10f8af5215e181450b420d84463ca454e41f18cee2a7c6e381c5148a19dc54f81f1041a1c9439082a1129a1ea454d879f0aba14ec29080f7048e29ea106c677153e371c1068a9905431e7c2ae902f1c8508360f88aa104462a7433b8a9f038a25dc3038a590ae600943e187750ff61ea41838a9b0f3e1e8429d82ad220a23a403341f184462a7433b8a9f038a291443e81f11f362962012c223153a07145228385004a2504550845f153e10c40e289770c0e29646b08851203e15743cf4025804a250422f90b305422a82012c223153a2504550845f153e42cc21881c5148a1bec4bb846508d62f843038a590f6a35847e9885b16f6407c3e583211f86346c1ba82970df203f412189c50bb2202410688c3090a009479080c9043a0d3453d82211272038a150c223153a2a7c21881c5148a1bec6b0885b16f61f2c35383211f86346c37c89c503f61cc415087330c22154222fc95712822a847d288830862102c450845f02a61a4c607873092af3e944a9c5811141214622188509283111c52c867704462a740e28a4503e22a7a313c7b30e1d0a861908223153a25dc4ee885b0d4e1cc48648a7b0f6a326c68d8fc3054116e65448a170f822b721bdc431088e380452c417182e20f920e2c427129a20dc4a08aa12166189c54c85b914b2371c4a984310886111442d801312ae354c0e2837a92af1bec2138941154220dc85985b912a610c44ab8a7b13ba25dc37c858724ce1ed410e437b95123f1c1bd49578c4e25422dcc42712822a844a6883721661bec4bb83b3086e0ca472785b916f63f0c07e839703f6309c4a58a7a92a7296421389411542371c2028da50666277441b90b312ee254c5d98d5304ea1ed43d981831372499c53d4953880a109c5448dc71b4a32da313c223153a25045508427106e42cc5f087750f86215c0e386fb12ee27747468a59188228bc125824d08de157a0f4c17f03d10eb643e83ad1f62189c3f280129283250421346cd872a1b324a8cacf153116e652c8223153a16e41948f98929b088c54e838b142e23cc0028a6a928325046e3494b92a209d41dd48f384462a741c28a448faf1b744484663832e0ff2250c73b0589091e54c83210942088c54e8aa1106e42cc1908f991e52326c2d6897711e6094412382c10cc62c7414e4247929225dc1118a9d154220dc859824706423e6464d87d700a61ecc2ca87fa9293088c3ba8a9c91e725dc1118a9d154220dc85983211f323ca464d906305421dd423742a18b5a09d4160822d0306198c46a8ec1163a14dc68b810c848f0c847cc8f291936001c2d68779102a093468f846f058223cc33182a1163a091c14e4943819a16da4a0c02b02c21e8c54f493f84961f143c946cb9e962b043f080128baf00ac263c7a31b8d109e33b8a9e87f32acc0158a98863b042c1bb82ed838e3272134c5b725b2036a10ec82317aa3b04387412f8642208c7cc88091fda326c1bc8377025e285476085e3078e3272097c32101ae2e5c2da812f04d20fe20f2cacf150e08740f287d105d907960f2877f05ce134c2d0876d06023dc421385f685db288c54a810714a2035c0588abd09221d4418e84cf284e406c2f181c7052e2dac17684c6843b29445678a2301622af42488aa1043a175c49f8a95284e1b2c701493f8efe2b3c543832105ce134c3b6824306020de407e8c470caa2aac8c689788baf2b3c5438a51043a288c06b8a87157e175c2da414f8742037c0a7493986724e5a499cb3909a616942fb492f802a01f2151c77f0fb6010c71c8767089e0964151490384621e0473744b781d2172c2e684b701ce019a445c2b3002511764458ad481eb03d422e488d86221c2a41dc27307cd0c364118d210e0620fc186853309ed205e2c483d88f1728bc0158a3a8cc71e2c331865f12de06123c5c97714f619c40c243f98ce619c41a6834b04120fe430ccf25037911c61118a9d14f6035c2da8977072218642db847101ae16d433986710f6a06f448b80d70b6a19c425485b68c33200441d834a807718140fd803a8c0f001c27c8a448b73285c52c838b24ca10dc1948fbf0df1141e3f182e0899f0c847a7448980f2240a238c32109150d9687f884b1dde1d1a1a7c5070cba18a2131c5fb1ed105be00a8e4d14cd05060b78475016203e43078823067e20dc75f826d10b225a4218826323e20d1c0748e6319b2050425a869121921d3415687430f4246240c04347856a36946e4881882df03e43c5816e84c70d9488940f9802a299a039c0a306ed013e07c93b8802b20dc2d6801508ea11c40588619171e0d6c236826304460074039804f0f7238e413c943684c7005430c847508da16b41a3835b257e1e24311865f04c62fcc97587a914e2205c66c4263947e284432f8c4d14d109861308263060237a21a3c34706b500561a786a7091200543038d870f121d1c6f1880c874b009c01185b8869f223408f84890c0e00541a3804b074a0d3c067802b0446168c3c48d11099e4ef443f83330b5a0f9493d8aeb19b1242e93d8b52911b00541a783a5019e242c508481798de16921a7c90b091200541d2834f0c0e2fba1a7c34f074a00ac11186690e061aac1a7857912d2122400a881714de27b43da896b030a367c194855b197e2c5c514487f87da3412244c88d074a00ac111881710fe25a42c48489122b) (ReplayFast.packedGroup 6 0x2a6c0128a970b0a091c53d85db02aa16d469f80c915d62a22123c03d01d105562c284050666024c0ae8a99003e2a7c4a68025152e25dc53d85db0b6a03241b3836304420e5c1ca8a17145e3b14126826f04e20c2418581291119024e00f8a9f067e00944bb815514f6176c0498aa12166091c3d9883f14b213dc199880d032e16142da409384462a744a6829f1536024c13e824306f6460435380050b7109f61118a9d02aa009454b809302762a2414f8a9b204212fc0028c4e82ab0a84049829f153600f4074880d19fa0c7c3ed894d004a0aac2cf90210ece1454121912306f60de48c087c10e4e055413e90a885571f6c1df42a1853e2a6c01e80e9003e2a7c55090b3048e2d1c52c40b580d21e7a00fc01f22ee106c5ac801f04462a7451783890ea22a84012884b016a194c21082a118c616941998d0f17ce2962150ca7b1542009454b8a890276380c63d8f0d1902129c382401f96b22a8420d8223153a25dc54c815d0f86007c5178389049a36144258cab1b421d8421e865308421ff440184930eae29ec60485b508ae028c167401f96b22a8454c87c3004a310400f429f804a0a845448a970f522a7c1558a59182e0a7a155c7a9153e00941508a89152e2dc443b8d2515410a8645d841b05423f4c73c843114b20ccc5e8880d18c61664575879924f50a8645d829f883608be0018aa082bb252454c4095812a2a7c01e8dc6812b00f454d80951542088c54e80250b86349454b409594d62e1c2e085bd0b7e21e201ec03d05422a7c01e829f02ba025452c415d929a088c54e803d053e10c45678a9905ca0ca4522929706ee0cd411b8a2f218a42ac3e04095856a468c3f087a0807b0a7c2188aa102ba00f454f908b1ac100f6550829f08622b3c54c802504462a74117803d0b0a170c78f80950bbd00f60ae822f053e0c0c155884b148a0f4401e415d82ba296214fc29f067229642138a45046e1e52213ca6b221e001c54f43398036088c54e82b51b4a4c641f681a1084e043c25e81f30e9a42fc522415d82ba2a82181c2ab046e2ffc9b742f79b4a4c640eb81a1002d0bb62b791890de90a868878a6a845f088c54e838b07120e145358a17145e291420d822f02a90a7e550829f153e088c01282a114b205761768223153a009454b8c170b86057440642ed88d22a82150c339056a374c7d6888e853f009454b89771046091c52c8de91b4a4b1c5c987b907da1adc42c883f087a1ecc3da866e848f0ca44a68025152e25dc37f86b71f3218da012c02514d5087e1568d4a841f070c17641f3a0ca12f43a6823706be226a069c36706c616bc11e80e9260900a60748ef5096d009601287b900521a9c0698aa103e6220c8588856802315bc18181dd002107ce0698aa1004a00a435387b910ae054c82a90b2838b164c404402980522a84069c6770bae2a7a014c0250f72071452289770cee2a7c85887b50f660a7c63881851ac2071401287b90cee2a7c3d48a9b054242c422e81f301a61ed43d9829f048e441417b8a990fba10f43ef802903660b046d28857041e181410f42f784462a7401287b9038a29144bb877517c2215c41f81c707f606140c188ff087a12ac13a87fb08de09340cc4247853e19dc54f90b103e6034c0fd81c5148a00944a687a915361ee4150845d0f661ed4427897706d229ec64d883f1ac206141f68da505ee117c29f92cb048e087e3dc87dd002610f410f42f7804a1ee430282f688bf19dc8588a9f03e6034c0fd8db8843f087c2d28ca686d3019403186112192117c396429f8cee2a7c85881f301a607ec0e287a915360a843d987b50df625dc329829f0b5a18441b4872d01ee061c213806508bf14ec4d48d3101d1109e9b28946853f0a7c53d42f793ba087a14fc0250f7219dc8588a9f1ac225dc3da87b30ce606140f980d30f522a6c4a6884f038a291421e8247043e1f7414f40d384462a740e28a45004a25343d48a9b054211743d987b50df625dc50b82f708be0fb4882883f01a629ec3f5880708e1034e2d684bd06d21d3411080d285ef00940e28a450ca61c7c23584c71b4a432407482ad23fe0f9c2b4902f17e907ce0e28a45004a19dc8588a9f0f522a6c150845d0f661ed4213865305ee11ac26390c90d221a3415691ff07ce251c2b4902f030248943a6808703e644d436444c792ee29ec7c385b50b1616ec64d861c88d7194c65442f7884e0714012867721622a7c3d48a9b054211740fd82f7220a150c30d873285ef11fc23e82f707423e9c89a91ff0ad240bc3a644278cee42c454f842708be07ec30d872e88bf088c54e81c5148a00943d48a9b054211743d987b512ee285c22f8a7b1f0e11c464d858b127a016441e891b095216ea22fcda501d211da22ec43110a22f843ee8a98884f071433b8a9f054244140e28a450b021cac39a860d0c02285c09d847085432914143c00714b1083618181dd0ade004a0f8c3211f31009621381c5148a25dc41b8dc7098e2a84859860714b237a40f887b5004907c64a683fb193629ec074845d101900966e3883703e200940e28a4512ee42c43038a591bd21e7c3d082b3041a0a8441f83ed00d20f9437b871d0a362b7c009874d03e61d0c143828508f101a615982ad00d2004c28890730a710a864bb87b3030a20dc85886fb0ca620f41b489dd038a291416085490f92)) (q (ReplayFast.packedGroup 6 0x2964223856b006a2a7c0068a9922fa0bdc6e34035801a2a6401a813f1512054c550803d02aa027437f8a590f0207440ee840b1b021bdc26c91570e8e09dc13c8478813b00d40aa81d103ba003454c813f1512054c111801f004a00bc52c840b1f26360404e880b0dee0ebc26c8fd082ab003454c8035027e2a240a980250dea136c49d4153a09a0b8209fc025006a17543778877001a2a640a9843120222a6c00f8a45152e00f44bb87ad221e2e1c53d8653192a04fa0a9c223153a007c5228025001a2a6401a85d50dde0e1419083750486054c225922f09fd054e00f8a45004a2a5c0068a99006a17543778b0f10ee00f44bb901115361eb48878b8714f6194c09fcec9276500d601a800d12a100d601e801f148a003454c8093154200d45448025152e3c3437f8a59081629ec64a8ec91096194c0f34035801a2a640498aa1007a1bfc52c8035190a2a6a04ec27308f100f60a9800d1532009435380931c06338c0068a990d4e00940498e03154200f454d86f114f6007c5228025152e1adc35c897706423e64160829711a60274401873f0e7a50541b882cf027b034474c82c90695027647a801f148a0c8453d8025152e1adc35c86b30d4e25dc7f488090b0a162c1dc809d023e04341bb906310aa082a04eca7b001a2a6400f8a45142e1ba45cb80fd040a418a049c877209a2fe469c403d8d4e003454c8025007a024c701403d8d4e003454c803d012721dc663403d803e29140068a990d4e0094550803514b201bc6e78e650f72204201ac40b001a2a641118a9d003e29141908385007a00d426d84d9012500d66d285a5070a17dc07e906304861dc43b6803503a60f941f3879d239e1502049cda50dee0f941f18177056638b201ec43110a2370c628400d84462a7400f8a45004a2a5c4bb800d153e024c20581cf14f604f42ea803d0862111c4288aa10a920c841c28d1b06ea094c04e86b909ea0a5c469884b0ca62c74623810c813b10c404e403d801a2a7c1118a9d004a2a5c0e78a7b0126007c52289770eea00f454d87370f7647a48788aa10de2321485686b9064213d4404403d839e29ec1118a9d0eea003454f813d0126102c00f8a4502aa369455085a50f8600f4604809d0ffa1d740128a9712ee212c66c8653090a1c143818b1d037215dc09b403d954229ec0128a9704462a743a889770d4e1ae435b884b19b2194c24288b9163a17dc07e8385007904f60128093001a2a7c09e90f11542380c04e413d801a2a7c049840b045e2a240e78a7b004a2a5c1118a9d0eea083c04983b3029a507c2a68977109e1e5c09f87fd027a1d720e7c2870ffa003454f809321e22a843e18223153a1dd401289770eba1d6c25f81cf1512380c2609375027a359a0e7c287039e091c0068a9f012643c4550801f148a02f42fd828b013a10c414986f70bda2d8c0ed8fe48527446c6a68baa8517088c54e86a710a616442fa4287801a2a7c04990f115421f0c1118a9d0eea009454b813f0baa2f8442b81c70d6e10f414b8b6b04fa09341138a2e84fb1d743b087390989073e1118a9d003e29140068a9f012643c43788a9b0e6e2a843e187750766009454b897706420e1459f8d1d17c21ae435b843d00f2368447687ab0f5a08ac140415590ee3194a168292827f2a84012813e82a7007c479409382a6024c52c800d153e06a454d83c902a906a643b884511422d0c25c883282ab088c54e8a7b1292003454f8b8710ee007c522832312ee1cdc404858b0f760554517838f1d2e391c755833102bb1eac0c14155999e12fc0068a9f003e291419188450f1a007c5228223153a0fb445087eb0972150c7a08a1682a7007c5228a590646088c54e8025152e2a840a9802f0f1a073c54d87750f9a1cdc404875b26461f645a490ad115e46ca049ca59001a2a7c00f802501263d5c5c38aa102a604fe7018c08812735343a4841d2219003600f8a45001a0a1a048c3370e15017e09f93b8807b04dc831400d8f66088c54e8025152e007c5228775007a29ec3da88370bb6024c4bb800d145e017c5f88183030a20e409281551c8e0e4a02fc97704462a740128a970eea1ed44a68bf1030a024c58e875100be20fc1a481250bd6121c048400d84462a7400f8a45129a009454b803d14f61ea454d815d106e42cc22385db0ffe16cc2da826701262fc43ba875112ee06f4475800d0ea608ac242848706921bdc04883ed07ca0f8c3dc8da5016900360de8917001a12a20aec223153a009454b801f148a00f453d88370bb6024c5f8877512ee1ecc3da8185030604940aa8da10725055640485b50e761ce43a941258f8a153a049c801166e20fa01ec227076628bc1118a9d003e29144a6877512ee0c8490f824d102a0dd41bc8a9b038600f40a68da1167e1ff439c8f210f6606f416280a1014612d465e4045887a3e2a00fc0931532007c54f829f1536009454b897702aa296401c8329008a1614123880914f61ce427e404592ee007c54f894d02aa29643da8025152e27b40498a990f6606144558e8d154205744068cfd0352176c02284af0e99011652c83291532009454b8221047a28bc126826f04e20de43fc8125008906a667e829f1536024c0ae8a99129a12d489688330e9a146c28a822106a60d641aa823d0516019c2e88a2f035209347ac826e82ab2d1c202801f053e) (ReplayFast.packedGroup 6 0x1f4020800d019e29a409a816f074e3234508416f801e0104006803d019e29a42c781c514de29c40188321103621cc50080b0819f0e8c44e4083a10605ba01ac1c5040200c40a08035110a2b6201ac1a5040100c601a803104020054533860f00b628fa01ac0310402005423a80b1038a003c18c8a4b149229043078b9521061dcc68f8a248063003c0418a71147e00c401a4083801e020c01e807f0162033c0208031001a40d452140cf819e01f44c281a5802a06920eec61306b5074610a863c819f01f400a8e4d148101fe01e81c5001e21ec2238620807b01fc01e8015019d00f603f81d1007901fe0e88295001a0714007807f03aa00c45378a670b1236f20eac0f900f907460e884b51c95074637b90c4839729a46798a10838b2b3c0e5801500fa08040e88873103e07440e5801500fa21cc6e68031038907460e881cb002a190c03e41d18396005403e803104020a540068ead0296073e0888c30839700f453341c599460ea483641a5801e35f2067cdcd00f900f60078a811b9a00d63d4807c801f00d401e842f001e00d407c8200807b00f4007803508ea0d6a01ec03504020054007827b2502073a01ac035034a02c201ac03500fa0054007803d04f6033c27441a5806a01f400a800f007a09ec427835a828b1254162403d806a01f400a800f14cd00d601a803d1b9a231201ec8731f9a00f4283886c806b37340078295001a00d4088ca670caa29b201ac00f006a37345338a6914de22f46444035801e0a546e68035021f21cc3af40358ea200d201ec7e1044500d6701800d016220b4941400f806a1ee40a281a50b3600f40078b611bca02c44168570801f043c00781a501d24c642cd815b007a16140a2807d1a62044441385050c65043e00781a501d24c642cd8da50342005c0e5810f05ee183c5ba872d0e5e22141a390650a7634c20d2ccd9034a003c4e883e10f4a12640e2903717b107160d289d107c21e9424c85150a0a431c0ea833302b607440e2800d028a194c3508de50162380c416862e83a306944e883e10f4a1264199860f0b9e077484f41a5801e33644e890c703a2079c0d285cf0ba20814307820e840b08146e941a589620694033420f83aa274419985c510be2c6a0f3d0c7001e33640ea81d113a20ccc84f861703ba083c0f383e70f4a2d2c24c85ca83ab075457d420f9ba6337c102c8411b5635320f3c2ad00ce12c458d41dd93a238941008333147e36240a041d199b212d430989bc828b16640a28cd90b3217f425a89bc828b166466c8599218e051403381e703a200d44e884b10a2a0ccc73b854109aa4b2c85e909f2192136400981131682141c17641d1816e274428a9312828b166486385fd001e0ab40a285cb1a8607440d2c6f7093247fa0a2c00f0b3217f40a18413055a01940d28f770dee47fc57d8895093a1a842f985ed1c420514388881a834b003c2cc85fd07ae050e15683e307ce1bdc8ff8afb093a050a01acde901d21e8415688cb0dee00d42fe879f15be14544de8066806b1e8446583d5034a00d410541a58f42232c1f086f70666003c6f481d505660ab40748d4103ba1bbc10286170232083c84f81a503be35d4009420f9196003c6f480e90f420ab40ea86f703ba081430b81191a821bbc1f082b3041e17443cf85150a36019c9768af2841f232c56f86f6840b2d8456f85cb138214fc3cf41dd8c1e432456f85ca83ab0acc156825b224243a400985671f121fb41f088d883a3274405b83ea801f07441ee8e6303a20f744e883df218e166c00781d483a307440ee82b5103234c46f491f9162214f48d18ea30fe1043e15a810e83bb07740e880e9040a083c4e883db045e17f422a81d70f4e126424e851b1cee26f42e78cad0be6383411186f50e224b02117c20f13a20f6c11787a4848f1af4521422f841e27441ed820503a2003428d822301621e843dc903514d1088e227844d15e5083e0748cd8841705bc03e420581d2336442889d10a360f6c3d241e78bfa260a0eec1d1168e03a44538b53021e07ca0ebcd8b1fb507460e880118b36214428e8651002236ba0e8c25b00563f6c2cd8d2919b1073e0a08a40838b172c79585d0837325a453040ad81622af2014cd4d0051029e1e68327038901ce0538072812b2dec19480ad00120bc201fcd0d19f900f604a80e8806b212c3d082ad1a9900963ab85e2803f0c9c162400d94d600d454f8dc7001a2a6401e801f148a00d454f800714b204fc01a8a9f0f66009401f8a9715421ae401a8a9f003e291485987b517d632ec4bb8155830a2774160403f806a00940068a9921662a5c550803f1d662b3c2ed403f804a00d454f90b315420a6c00f8a450f6a2a5c65d8977007e0c440c2866d0e0504fe2239180807f00d40128a97154242cc5f5857a807b00d454f800d1532007c522803d010e075c0ee813f1542001c52c803f02aa4c643ed825f1f3d055601a8bba807f00d454f8dc7001a2a643c0813f003e291401a8a9f129a00f455086ed000e296454481d103ba075c04386a726321f6c8be8e39097e090c78385df0b7229ec2c283a1007e36443a5910520e104fe012884f0dde00d485886a7001a2a6442b809d8f720b9a01ec025007a1bd42b7800d1532022c881403d801a2a6401e82e10fce0b9a01ec025006a2a7c00f8a450dde1c9c66884ff000e))))) (q (q (q (ReplayFast.packedGroup 6 0x12bc007805b0162004400688271576033c85980410fb600e4558877501ea1d340078011001a209c5498a4f216601043ed8ab10f722aec4c580b5021f092c51c40b5844202d207acd8b089e1f8c3dc87fd0eb612fc2518dfb0f3a074c1f340b5801e0044006882715262aec1c290b300821f6c6c58ab10eea06cc3dc898b10020d3407c80d1044e2a12058c0cf0036004485980410072362c227880b09361d343a2878d118d016e0078011001a209c067801b216601043ed803915622aec3dc898b10020fb405a805b0b4a126c3a68a930442092c51c823d0161016e00780110072003441383ed216601043f180cf00361f6c1328ab115761ee43fe80f5149e016c0879105205a2cfc8118a3904421e340ff410f819e004402090b31b16003441387ff0a2a37242518fb1097e132c5498cf70bbd016e0678011001a209c01c84b300b503d6008800d104e00e42028a74819f004485980410072362c22786f7019e4c641f280f5021e141c2d2886d03be2d1c06384730eb1043e0078011001a209c5498039216601046c5844f019e4c6405087db15622aec3ba81b30f72262c07cc7fd0eba1d6c6d08253079903d60088039216601046c5844f019e4c647388e910231033e0088039216601046c58177001e004485980410fc200e400688271b16113c698902f1b4a0fb455d874d044208dc27340bb8dee187a05ac00f15760e1453a8405149d02c61a48a4e810702d43d04041802200344138a75002200e43d082b32166020c1708040810700448598039088e21c2020c00f002200344138a93157600e485987a100821e7c0348ba3149e0acc1c284470dba159c42384ff205e33cc510808307aa1d343a2896d050a3452041cd8107da2b4c6a7407f8386053203ec00f20221f5c8c04041802237a401c401180561e14008807d02fa0ad43d0801100561e1403e817d0dee05ec0ba80411a62191c9bf8ae300ce004c2158dec80fb00440209328802300ac00880830161004601587850dee01fc0088b5310262ca4041807c802300ac0418a7500fe00ac3c291050a2e2cec008407f80561e1437b807f0a3a1e741f58851005640fc53a407f80561e1403f86511a62204a03fc02b0f0a1bdc8ff856f0f06204c3f6865324da43a410683eb05663dc423080c700fe020e411816b14ed010631f879f00561e14041817d0c7e05ec993802b0f0a020c0be863f02ea15b402040838c7e00ac698878480fb01f40158785010605f431f8b3a810700ac3c28de9010501f6015878500fa02c600d8083802229d203ec17b02ea169c28f91ff2596019c2868012808326342a291ff00cd004601587850082020c008807c8107204c5de864f10a2145c28f86f7270d01f654280fd102600ac3c2807d0106214428e89250ca23284549408380561e1437b80fd10260fac9c382b30a7e19443538f71193a2a4a03ec51f0f9e020c0ed9326808300ac3c2807d002202c40204011a1d2004434185c88163032432987ff0b6a2a12020c81300561e14020807d0ca62a1401587850a3e1f3c05892cb1ee202ec54940b180561e1404188510f9e02c41f582b31ee102ee37b87cf0d4e3c1c64484bf078502c603e881315262a140158785018e147c3e786a7010621441f288951092128a041cff10f9d01fe5428c8f152501f6409802b0f0a193c28b851f0dee2ca402dd10514e9010637b80c6807b29dc75f8d6114e9007648c8480802b054c049400f803a00f443d84750056213c726800f28661e245d48bb10fa2356c00a807d019e010402d807f14863254506405b88ea007402d86a711b6024c5b488fa80ff00745d884750082213c3e8801500fa2e1c329802b001a304c03f8e87142901fe23a801d1762213c3e8801500fa2e1c329929506fe003c6ad8b83008209fc015800d192a282c50e805b001e25a44cb85230b6a39b41a78752808311d442787d1005629e45098e131901005600a83b514f23204509403d9c9a02c41ad800f12d200743c48c3707463314659807d076a1bfa00ec00f12d2203c0208083003a29a409a803d1422041c37f80ad00563ff4006403da57e00f202dc00f12d2203c41a882f00fd00f6460805b159e29bc10587510079016e07c807d118200ac05d403d80560074020810f0079007672680f500560074533801500b601f207ac01d0082003c4b4802f01ea01043c7819e81eb003c020801d12d200bc85b88c5141102ee00e805a80ff003401580ac806b00ac006401d803a1e241ce8be30b6208f49fc81d4803b007403f80351c9a02ec4398ba90079007603f8e4d003a033e0078914813333f46c384cb0b062d8a03fc0cf0132052c03f4099813229a43be807d002a03d41ce8bb914cd03d60ea859901862032067ca6901332b3c0ea85d5159e033c09d8083114a1df49d080f5234a108c04c887303d63e3c67390d0813302642d881dc81eb207428c8098819f00ac0588083114a003c37f8968813302c4007896906fe0e7c9e08e4e81070104536407f8efa086a02dc8730082003c681404184020054533860f0402016c5678141147d00f6007887301e900d68f8807c80632a8c9f69244801f00d4018807d001e01fc0d2861308d900c66e6800f806207140078f9c806300d4018833f007a010414a800d039e00d40208bb704f6026449740418c2600d401e800f0106) (q (ReplayFast.packedGroup 6 0x2d424a813a89cf210c42283d121fd13760e0816f016a1ddc68f446d88da079a263c24d15f111b62368acf016911b6263804109ba0d54425841b114212f42e884e708da033a273c35502de047c6fc83e10d4e4c8a26ec1a50d5a05bc3a8882b12f9131e263816e89b71e046cc44c7834a04541eb44a782ee210a210c3dd094d0d861b1836107a749ec24e41bb8b3217ec25d8f55130226f421081bb00ca115a02fc5a50be20f4c02f44398efe10e224dc3571019112e225804082bb1eb40ae449983fe3214056444b8182112c18f832101ea3d9420283970f3250e4028806303ce43c4425849b09321272225c32101ea112c263842103cd135e5688080898f030419084c701e9112e19080f50182112c263cc0d03cd116e356830c8897033c060832101ea101466d844b16b202b422d84c7206a050457585a509ab06b49c644c787ba0d6425bd38d0b5d112e09d844b06ae05040ff8c9489631a9c37444a787a2019a24ecc5705f6074224dc08703a20aaa24cc18107a112562c48a00873b0f0c1ce8012892719ac4a244818bfe17dc6fc84d91e6511d6211928b001911ce1e08d33259e0f82236c61517bd11ae5ac804088a32a4c7838a84889318ec03e42cb8efe0b2a1ecc55300920bcc5214313898a093e48f8923059e093c11942ed812628fa16ec5a5116e4f946d242498bf217b466c80f7093a47fc86441b38cbe16242aa41658e8a1d343c6896c8163195439f873d18f632241768b8b014a0a82049c093149e0c4c52380350f660044058883f059a0f642ea89630d5605943578249141a0b740c281b30e1a247c16082010e161fd43fb85531492094c13e42dd849228340b286a70126293c0088313148e00d4058883f07da3b3c1ec89ed147a111c6d288710b4a0a8e1e98d8a849305943538093149e00441898a4701ea00d4058883f07da3b3c1ec838b036627b40cb8193147a3f8c09684471b4a290407e85a517c906ce1898a47006a0594357809301621aac52787b3002220fc1668ecf12c613dc0c2855b0582380412182530492292451287db1c71059601a8313012602c452380f50d56293c3d98011107e0b3476783d912c6348438284f7030a060c2ad816504ea1c3416e838b05c23804129824914922894151918082cb00d40d981651b16383a1ecc313148e258c01a8a4300da33cc7fe80930022293c0588d21107e0b34038431388da0f6407a83130dba124475b857f0c363c0a1ecc3d9006a290c4b1809308da00445278431088e3adc6ad854908a229243128ece87b319d4525809322b90c4e100887d08920c4c235409390ee00d45c3910f0ca629042c485b3094a0f640498a4b108a1d34450840b16864e6a1ecc8ef1ab5024e01a8831221e29042c48b870ca616cc40483d91492024c00a86a70a56290a236c677149e11b452186751d9d11b643e847308da21b2239ca2510fa11cc5249011235d11ce527921f0f46292a238c10b0f2511b636e80350b1e1a9c1898471074211b2238c6dd089221f401a858f0d4e12040fd846d99022832235c37f1f2a1242234c5330ff507de0fb83af0e5911862168e2686731aa419c445f80222c92057c807015d117626c88b8876f1acc1db40998bf60262041cde901050bb641882ec85cb1f94172429b8dae0a6a22bc6230d41115631186a2889b188c34e40178c46005a0c0c6230301112e311869a885f188c2d5442b8c461492213c6230a4110963118526801b193c00644238c9200321f0c64b001905f60be800c82e705cc00643df8d0600321eec68b00190f6e31f800c82eb05d4006417b82f600321ebc68500190f56289800c87a31a2400643c38dca00321dfc6d500190ed6368800c87631b3c00643af8d0200321d4c67f00190e9e33e800c874719ec006439f8a3a00321cec6e100190dee28f800c86b7145c0064359902600321abc5a100190d562cd800c86a720dc0088cba869f20dc008883e868f006c26c90d0867319543b4402380461c2219ac65f1de102ae41380aa815f200405741f1870a07c2198c65f10c902661ab8098812f0ecc04b43278b3a2f1a18cc8271fb10c0e3f4815285ef40ec0a042f18c1a26a2176c589069d0b9604584d685b3008c3a942ab925a109211cc78d04710a8601385a884c71754131411d8666047214fc87d15810a6e2cc8e2a852b1e34a0e42938b32180a034c2b500d10a2e34b8edc850f13bc0a042859666069213fd10b028109e69a7813a84ef45b40d242659ba2067a12fcac901e9096e70381c0845f12bc77f42238ca2003210dc7750eb9083e0088c091561003e0078f1281a7003c069420d801e1a7a105c00f2439080600784dc83ff003c3e940c1801e03020f5c00f2279079e00791ee83bb003c94f41db801e43e20eac00f247d074e00791b4839f003c1d841c5801e22220e0c00f146d06960078aa6833f003c4c34177801e223a0b7c00f156905b600783ae82d7003c4434153801e2aea0a5c00f112105060078a908277003c54140f5801e2932067c00f143d02d60078aae815f18a431881c1015d02c65278659148d016e16c88d48083003c539402b80563eec41f4039801e2662008c0111b5200ac4124011801e033c008800d104e42cc02087db0072362c2278ab10f722aec3fe805b01620ccc5ed83e302da0ab403384b30e9a08f45bb40b1819e) (ReplayFast.packedGroup 6 0x38c0058acf04f1002e1c283830402038c2a98c9705da29440058a4f12c619a4186405783f6186c117400b80160fb4100838505da29441c1820b0912291c10680571b9e305c76f80bd04fd015e5288a47106e28f402b81d3120e0f5c41688f717262fac116420d84020e14105838300160fb42448a4701c609e43c383d880af0ffc02b840081c70e141068a4f04d2038c033818705da2944524800b12c61ecc74684f6841b09a40718067070a0bb45288ee100160fb410586771096291c67f83dc81c70e141768a511dc2097c524824701c60832123c38505da2944770800b07da082c12386771096291c67f83d0848f0e141768a511dc2097c524800b07da258c0088a4f1b423a34022885710b228f4218836b087e369410d876108de0a5c39c84bf058a0284259851509461694123835884d308041c182950415038e8f4836b1a2501561ad80668017002c071838505da015452840e384d21dcc0058201070a0e0c1b48011149e20fc3298c1b1842038c410436984d2002c3b983690d320f121b4c7730416212c20f83c4860f0f5c425426980160e0c1b68611041607ec1c282ed14a20dfc6e78a3d0cee0044527885710b209a435384310e5a15cc8d787fb060e11e41b4910486db002c1c282ed14a2082c5238dcf147a0db4527840b109633fc1eb436d870a08041768a51148e099c411883f1ac2215c37e82de84d30bb452886531885002e1c28541149e09e41768a51001609a4523836d1dc20f6610083850706082c1e2841f07b20f74425436d883a0e142a08a4f04160bb45288dcf147a102c1348a4700160e0c1b68cff06ae120c0ba83dd07c2037c3538c850419120e105838504020bb45288dcf147a102c1bf884b18420f44033831527de136c8d88686883b002c1c1820b03ea0f161c1820109ba082a134c20b070a150433b8a4e80170e142a08a4f04f2082c1b685d5001609a433b8a4684d30e141768a5111ee1dcc5f58b93052e2dac2418a491dc221641b5827c80170e141768a5104161ff43ff882f105a28f4205841d148e120c7708385090629243b982ed14a20e0c08f83c5180a217435c821b0eb6094c14b88cd16d61314005848704d1120e3c08200878b0e14100836b04361e04524436d870a150452782ed14a209e41058a43078a20bc4168a3d08161074523806d0f2e130c1b6885c883b220c1d4884c878b0e142a08a4f07060804105837f0a8607ec44183c5083a0c542414543870a290c1768a51148e01b42618856878b0e142a08a4f05da294410588831a9621342058d5b147a10dc73c8dcf078a3a3c10645418a821e34100454184f2153433986710706082c1c28541148e08041768a511046258c1bf89dd0f6a06142a7854304fd153e3948d530581150e0fd804f8c36358c2f78543009d15361c282ed188629422a1c52b02b115061c282ed14a2208c13c8669107d143e21e843f0679037e0ba8b5303620d6406f837b001908be0248d630a1e240c96984cd045d056630480490a7215040ac8013009e06ac0464541822614e6304850e8a6701243c690b48a5701243c6857f0c36358c2b088968a4f0e7c3cf45259096108c1ad88a08a43019c0ba83e08a3f10bc1ac80f3873e0ed421140ed935203b4079451d880e10244d4448991064e0418a8b5485bf1ae435b885310aa1fec16382df0912066228cc35b0845055e0ab89310e5d145e20f91a48a271f0c3ba875b101230242c585870b1a155c35c8312809f429402744dd852a4692261c491023e09e42c387c30ab21f2c69f8f07193a161c14b8385021223345b5941704d1053e02484af029e08e20cdc19b059a06f2087c7770eea0702026c33f159e089c007825b021e00bc4ad84dd009a063c2be87a923890136289922d155628ec5598a951446401c0e987790f5a333c3d58737283e0f5c2618ffd020a1aa40264513a4be20ac4be902903a60f5c81a93d289bb2ae45478aa52256497c81a86b31a12083c26ac3d703a5043e113800f159e19dc899810f1572497c81a838f87460d5423b410fa2c613543d4898b021d096e19f838f04b513563e690068707124407a8383019d12665248a4b14a2290c9ff8a4688db001c52f446b82fa0f82225c01b09b21694251442f874e0ebc033421782f60efc1f2880b07c105e61d48c0c80d710f413a400f8082003c01c867702a5003e00780ad0072054c217800f015a112c01a816f106201ac05a8737168a04ea037c36306ce08f40e7406b801e02b401c815300de1e043a2806b02f101be037800f015a00e40a98217085f443c0204217806a01045c38003002a22842a281718e9a01ec10b842f101901be00780ad007211ac0a9400f82de003c73c81b8801f003c07a8333109e11b40b7803902a610445b88c0d02ee01bc4068c6315d61e6426a406f834a34940a0400f82e2003c236816f109e01bc0dc803902a6074c26e849909ff0d5c27ec80d0dee1dfc1a344dd867e1dfc120c7470e8a25b40bc85451082113403081a30482085c1f4406f80de05c6007884f0f0200e40a9874502e205dc0bc417182de003c01c815302e23f4a24ac4af234a053e0fa814e82e3136c3c08745184210c43c084af234a107c21b81b90dee05c2007c041089611b426e8495001e079c205884b09df0f741e8806704762e32007c00f09d3373c0dc449582de))) (q (q (ReplayFast.packedGroup 6 0x1ee53f8a490fd6286a02ac05500f606840d382bd14ee14f40a841a78c020b9c3bf84d304261f743a38ae90aa212e4213939a834301ec02a808f057a29dc1e48866811f18043bf84d30eda06544fe407b80aa023c141821f0ab246240eb81a10a56180403d884b1b4a352c34a85a5028501ee87f8415097201ec00b9318811f29dc04781a700aa1754006925f12d6299c3798a7114de28fc5f087370eea0c8421f8b691fd2162c60883130eb5069e02a86010efe084c57484b90dee43fc0d3408f80aa104419981a71786465492f8a7114de023c51441a78efe134c17e87bf05fd06863c68d5f06c905e629883aa8233160425c854680ab29dc2a1853d08a60af40bc91e31bb21ee4353879f0f42015415d877f0e8e364438e89550116109a02ac7a10f3e0ea4293835b073e0b4c7bf806700aa05940d381a1255a08540ef8747023213b427881f68a87150c53b45599ec21e846a5896102c9155619086e3162a1cec16281090049150e0bc82830a5613ce41685428507087c3bf8e430e8e12e425790ff06ca1bdc4b6828282f300345338a771d721bcc5388a690b0e403c8f18179147e0c842798b6914dd14d629a856289e7149c2798e428aa30d5c1d885ec8a8311a42a0454786b6151a2a6c35715d90bf626986010c162ce43c386db006e2ba47af86390dee3fcc17e8fdb07d5150e5348ac314dd087e1998411181a087c1414157877e004a02ac15700aa0d640b983e08a830eac3fd453d905e3a7229cc6c70216327205dc2b5017514ae13483a90a4e09fc1ad90fe8a4f0ea442544d98cc22512256c357084511ae0068a66860b0d64235400d80820c14105800d05da12ec256874d044e05941108a290f421ee45678a6f12d6092c5d28a6901920a4a256cacf14de29c4113928c894f15948be442d850e0ac645182b086a337a47b080e91a9a0f0219dc22119d50c9667c8ea6801b003453b833b14a610b45368d2b07ae0d42065c0cb01fe04b200fc325003d0f0642590ff097a0f0220fcd8b0bda132c05d4413832e0d22200c5ed09b247da1e0c321126d0d4600684a6867700340bb8dd285773ffc4168be1151900363478127001906ae2cc85f90db2107a014c8351d3900360068611060a002c4ec84bb00510036020868f04c60032014c351147d003653b8305001a0f04306868f080220b401485cd113203a435e92c68053212c0d58413217600a2006c3c10c1a1a3c18283550b962b6c2568df9001a0f841cf86a7077e004c19d8a770576376219dc33b0dee0bea1e0c60d060a1a3c1e089d9097603dc07485d3217637e403180fb08aa1d3c32043c18d1e0d542e58adb1bf20f0228fcb11084d100615e851e81f70af407d8a7686771a3c87f84011cd10c161828f7f0d2e0cea28fcfff14d111ce1aa84730b9913765078cf314ad131619980891b163d82255c4270f4d10ae21580348397072c536442b8856159c2b49356893f40d442b86ad15150f0600683c107c111ce1aa847508e6172a240c44f03011156538900f14d10cee7bf84111dd212f419d85d0883f17c460a85ec88030d542008df9001a0f8429e915e88030d542e685d10e2a14f421140dd99f2136c25e8d4d23a501ce03980dc860f2e841aa83d708020c1c450840b083e0aec42d885917f61a9c21183e10a7a0d6c67a85cb0ba2497c240841c860f2e84183441d9fa62a3a200c3d7109e129a1edc39f08450f663bf84d321a10e0e0678e8701e90dfe72a8aa886870d6c3d24085847a3f84042427981062bc20acc40501c6404c428801302f62f6a0abc37b0f3d002e1ec800b02b202b41c1803502a609e432f801101ea0d0c7f1403b806a01240fd861b10fa358c01d81571a7606b422a86df0b023c0a01dc61b03f6358c1bf803a8707089c100415980160564007437f835a0f6a0acc00b07b2054c10081590f1a2b2c13c8669083a06920acc40107b2002c1c1820104160dfc0ac855300ae07fa0acc78d15960a540a9884f0022012407a837f016a1f0c84081b910b210c40ac81a502d607fc3568609095607d411c8067093e130e1ad92e0895711f420483da82b31e345658295009207ec30d8501061a019c563852b02b20502200c00b07b200441c182010802154c201448980ee1312241c589162a3a2a20ec38300160f640a9820104160dfc02b8227016a09e432f8c75061a06e2200c383080208041bf820b00160f6400880570807302405a44018402089c00581a502820f640a9801101ea09e42c386690b6a0d0e1a1883e87ff05f41f443d984160ffc450800b04020e0c1ec81a506fe0a5403381f510960f740d68d631aca182407e8ffd02810ffe10083f38f1a357a1edc6090092335429c43d9910612246b689530e690f1615691ff10a20f6c91a4385873e21421b6c3dd07a207b4033436b8cd6199c20181fd120d0da633385370b750c562a28833001d078e15981e283cf054c07a81b907e600d40f38b910c4a069212cc8f710ae12ac42c42318462096449c41ed862a101c15681ec861b07ec134885101be101c9f740df83f610bc13f835b220a037c033427fa59634c40098359077e108a134c39f23fe34c428f424782f6077a117c7cb110108b647b8b931102215a106c8f71726215c3e4833681c71f74293405580aa1e7a005c3850402038c1c1820b06fe002c02b8a468017) (ReplayFast.packedGroup 6 0x20b424f42079eae12ec149828b10520f5c34c8165213e147a04dc00d0efe0b4201fc00d007e106c165823d232233f4568906900c606b49b7403f84ce00a441b803f0426026c11380dd043e1ab435986b90d6e325c5478a1514f2107421e8e7910561ef406b90af172e09d411982c911ce24a41b5822b0b761cfc10385090f3503761098f6f14320bac5238a8b1f6629f424f80d7215e2e5c63d8fa3059214d204dc029007e0c1c113809b01ba0d9404b838c81bb20b4356802d18124bea04dc227001a1e0426d809b013b108428b884a8137003441686ad093e00b43dc879f1b2214144508c6b0c5100fe04e809b01ba077c11d803f032108ee2778360807f027404d889f01ba002c0ef925f171a088411d842106c2356c01f8caf1b9e283a10fc3490019037604d809d001a037410f86ad0693471c37f83d304f5087e00580290f0202743a3823b0842087c0e98190843f1d1c110849b063e31fa07dc6ad19fe1bfc1e98dba813702742ea802912f62a947b782eb148e0c8404d82851546215c39b8be116d2071c21e8da118220a5c275855e813700a452383211432002c3c080dd013629f206ec0dd00190276183809d113e087c5c68221047603ea10fca411dc2373c1ee40fb80160c841a4834d07da065c4258653084220b467f86ad043e308a04ec00d0f0233e426d80dd0e8e30841108c630b4a0c7c04e800b148203ec1eec17706ca28f204ec7ef07da212c2a2806707ba027467f4307805228645238307085a0a12183c029064228647b7897b001a23dc794842d060e2a8c74d81ed06ca074c6d08f37162a194c6a6829714fa2c74162442d801a1e0406e87471e4e29f217ec2fd07ae17fc239442b8d5a2e8437f81771aa910062ff840088231044512441586ae0e740bd41778d5a20b432a8b93045a2f5c0bb44119dc22cfc52443db8e320e321e9c213001620dc6428a1d14960c842a587eb195e4f6c164836b0c990eae1ab8b391266010c2f38e9106f6088a0bdc3db07c205ec00943a9801a106c1998c0707a630b21c6d0292465025e4178dcf012e2154904437186ae0dec22e84a286db179c11140fb8dfe1a9c07d436586c20db400643619bae0032192c00d03a60f741e8806701c60f12183ca5b1d36373a17ec029238e0b9417e902885ff471c35682e485fb10dc18342ef8052074a172cfef14b50b4e51a8cab15590b2e006841b16f102ce194858902ce03fc06680b285430a5c16082c5030a197458e40578742015a0c8ca4b1cf228f2093ca8f1cf2295a088ca791b7640d201fca811aaa3f4a016c5891afd00a633b800d8082003401f802d05da082c01486fb006a299c2c481110b6612943558b1d1d0e0644537896b106e0c843a68221069206dc0938a53106a118458a833905071cec0dac2cf0219049e01a858907665054743896b01f204344828fc481f30c843ba900d067243d426085c7029a03e2014c03f005a0bb41058035001a299c536858910ea4154422802914a60fb419188091eea08843a68cef024d0646006802d006a00fc176820b032211ac5b285890ea229b40888e87163a16cc19080a50d5612940da8a711062148c4f282cf04cb04340dbc6af02fe1c12086c8d10582043426741b5807e00b43ed83250e990646165802c82c337ac28385f4818b2c542508808814b195435585b30d5240345a682651815028619981cf06c100fe01f8040811329fc51591e1284a2cfa01fc02d006a00fc058846b0b12022406282d30caa39542d984a5130220cc2d28505101a0c7c67e848514a620d43188809014a14dc150873b14dd0226016803508d6162401f8161011229b432a8e550b661294419850514d240347fe8c870d52307424381b7014614bc314862b032212a441a816911be246a044c02d006a11ac2c4803f0162058419f83b308220ccc60681e3098a022456288f90ca6362c0098237047a16d43cf80830a36144405080c90a0a2f44033806f0862061c08f80db1192235c75d80af1ee60a0c38281b50c550a0e3548a8d162e28b2062c41105ba2d1a058c7db22ee1e8417c8f9e807f02c401f802d006a11ac538858914a63e3453740b1807e00b401a846b0b120a0c2da80c91fce08f47ce403f816211ac14182e5005a00d42c485b3094a26046318cfd089610ac29f803f109502c6058846b018a0f245388a5314d2483c53740c585a602c42358283005a00d420883331caa03247f3823d093a056c5388831179a10b2058c02d006a11ac2c4816105a603141e48a7114a604d453480b118bd03160168035018a032472a42d3805a058453640c582c2104419985e9101a3f9c2d7849d03a20314169906e85cb00b4006841106662dc44068c0d18c62bac0d689810a8a33c2169c2e527c90a0e141802d006a0034088428382c200b2132c66705dd05de2c48176835f1084425418b9b261bda0bbc5b503162e2a07dce4f00ab03f4374402d81f601540bb8a77005a06bc3dc8a6d147e33fc2738a5316da503a0d7c843108a06bc3d0879f05a62d0c033421f9d0e083438242158a6e16ca109c26512c507de5e5897281f7015453b80fb24be05dc53681df09ce478a0efc82d071903ee07d805502ee210c42290ff0a8a390a08aca4b022a291a0ebc371077250520d3c5890cc222ca0d0c17b077e0f8202ac0550081054652e826d1491)) (q (ReplayFast.packedGroup 6 0xf6454a409b97860132046cbcf009b00fc014800d009a2ae404d808d147648b4205921f15661dfc721884b0e8e062c257842112da08d41ff408d8136023401f804d1572294400683a1013a2acc3ba8aff04860a543c6804908420cec148409d801a023404d8781052a027204dc08d023e00fc0268ab914a2002c014809b044e28ec90f8acf1565026e41883211556263c54385891caa195406889e50a46202416783390d560992046c03f009a2ae40468a3b243e0794559408d805200fc5558a51144601344c78267044e2a1c85780d7172e088416491751566401c3ba8da106d208ac47388ed072650540f0404d807e00a4006808d245a05940e98653009a2a1c2c485b3094a1d3476c896d0a7e2c442268851206d013601f8029001629440468a3b245a01344c7800d017a0d4454a87b9159e092c559408d809a00fc5288321001600a4555800d044e2a1c0468295032206ba046c5890caa16cc2528d6e809b002c01f8a5100522aac0068a23009a2a1c04d822719e648b40b685c308160f046a68697055a47fc5888851084e08145688d8305aa11e2036c3ab0f0e134c1e18722807f00fc0368005001901b60148127005e0454046803f00da49cc8e381f5205101b608880bf0052049c08a808d007e0bbc3298421057e002c109817f190a3494103806d01b21dcc14392370316318a036ca2500da487c1ab81bf149103664158eb317d6349408f81d7163a05445f588f7021a0c4406c94151ea20ee2103c08914f207d61ab81be83af34947e98c85105628ac51682df11ee0d5c18881bf282a28cc27a8afe82ff002c1098a4b146a2a0458e877b02fe1acc35c86b7151e0d5c0df925f05a62ab439c824d049e09f20bfc3210e061c142a5817f051a0c420a8c3211c7e1c2c14683368223049c08a808d00522a9408880311fa610c40e984210efe062c91b88c70e8d049e08a80bf011a00fc014800d02a20a5421081d7238e1a9c359812706ae18241f084231b6e330c1cc82390a65075e046803f001a0a5421082ee82a30454046803f0052003414a842103a60b9208ac08d02ca356c00580bf007e00a408a802f24a604445138a3d12ce1dec0c8884b0ca6108458e81d702a21f0c126824b167e2c5c3b087fd0e7210fc5f5831283af1dfc7219237094a0f2c92a4191801a0fb459688a082cb00341b0842107a208ea08ac00d052a1e3404e4111948e09b452d40bf811a026c014803f09aa0bf204dc3d7001a089c42588a1097a0d6c76c408d8222026c014808d005e02fc3568c8502ee2a02088c09b0052023401780bf01ba1ab44168c0902ee29fa06ec77f17a6390c3a387dd097212bc4b684270f4902fe005809b00520234017882d12f6291c518827714b60c8447b8f3703a609047e1829716d61dfc55191d71d36092c13e408d811a026c01f80dd03be1ab4024878d0aa604441798c85151d0236006803f0742026c06e82950f1a012461087450a2e469424a84af109607d473893b9017e194c046802d00262c447dc82b681bb026c01f8029001a29f414a878d009230843a28517092a1294257884b2772194c6448a8a8137089c04d80dd159e077a06ec82d007e00a41758a4704da127c42b8a5b0b321a9c20080308137089c416803f0052003405e849f0f721e844b68794809b035c8578b9707da059201fc029007e013404d80dd022a075c0c891c70d660f6c103935a8323003420d8b7107520ccc2328190840f0d5c15741d7801a106c55282e51fa60ccc218819187ca49ec0e9931508410456006841b05fe081c5b883a9066611941f2927b0b5e318a06ec00d0136106c014884b01ba03ee210912d047e23e42578cfc81bb003404d804d105a03743568ba110ae10c43dc827908550376416800d0136106c42586530052013401f8df112b628645188a7d04ee23dc2c48f370b6616d425280cd01aa1d341108e4321ce2a8c74d826f17c23684185843f0539026e014804d007e37c44ad8837005e026c06e81150d721adc07d86b3083a325c5478a15145a29e421e80d7215e2e5c3d68f51058208841b583b9193103ee06e8029009a00fc017809b022a1adc35c80fb24e60d843298089032229245258737082106460c88a1d2876286a0c8c0d7188e16ec1b487ff0b1612a447b88b0822b32141e98a8081f703ec1ab80dd0136013401f8029005e37c44ad849b063e13f41e491c70322494c5078a2717d61ae465788f7058208a411281d681bb03ec04d8029009a00fc41b803101ba13fc17240fb813600a4026803f022a03ec53e81a7105a37c44ad8aa5143228c453e83211f7e23dc06b87ad1e6e27947a882a08137013401f8029005e003404d823308420f4411d838d007e0134014802f001a026c6f8823308420f4411d8a27141e28f4329821f24a605443e1824d0436200c623423b878a0e7c8ff423390960d841f685dc843f00bc24d831f064a17749298a3d141e0fb465780d702cb212c11086530d61026e026803f005200bc416809b0d5a215c3dc8bd302ee308a04dc0291432291c53e8a5b01ae162483d81d2809b2f3c014800d01360594567804d0931081e416849f05d61ef44a78cf3151d05960b283d704c50596567809b007e00a4416925f022a077c51884e124d62a8a04dc029001a081c04d84bb02ca1e843dc8dd5043e0d541eb8524843f) (ReplayFast.packedGroup 6 0x2c7413786ab036e0a0a086c101012600d4005810d08d225ec55187b3064202fc3da81bd066e120e32f8b1d024511a608683b30202024c01a86590426106c18c834f0f521aac3d9805903fa24a446e82f3066f089c13d40718d5201c47fe42f38b12395459b85b3051a0f5c285425384fa0c840db825304e904360808093006a047c02482f30baa356c049803500161964109800708360c643d48a5d036e1aac3d9836100b2061449482c1021a142c7a7859701520882080c267023e063c2418101049e0e6410281d303ae1dd41318321087e10f4120878d0d6e2b2c16082df1b4209ec37e8b1d083a1ce41674101823e120c1d9818f04ce04044b18ee104be291c5248d090482098c52187b305be15cc37e8533069e089c25284f7032e16ec5204101823e120c0b5818f00160e84133833712f63a6c551828504c60c8421e8431017e1ed412c8529020211a212cc1850b2a09643fd4337831e084c08f83530f6a0a2c24389dd02f60cdc74989f4890f098c3d9850e8907063c2428483055f0abc13181d6890b29247468a3c89070bcc6ad818f0016001c1098a5d04c602fc3d987b50a1d012602481d302fe06a4191858f04de0ce4239c22703e1012602482f3800e296a024c78d0092089c225800705e6295a237c65914f911ae1588a551d0a283a232c4cb1b29118632f8c468897112c520445f87da3414533421181ae08442db445d9d8a13da0a3c1470fa9115e19084c6847708ec2174453855e08e2228c3b714d111363608240813f027c505444b83e2001c52a44498966128a035c3530f621ebc0358182885b1b0c7a1442b98ca3f349f2850703d5109e32c837e828f14b413a80c5887a08e2035c17b028e090411c86b700d5004600880c4884700442aa44218022120a12cc01104b1107e008854e841b0044106422d802208b220ec0110a250dfe0088bcc8007000c1bf41e78006079a01dc0030075106e0088f7a836700440d944138006115a205c00308a110260019132841f000c107402b802200aa03ec00300f900f6001803c814f0044053409580220252201c0111d651006008852287ff004447b43dd80222eca1edc0110bc90f5e008848a831f000c0c74199802206621e9c01124cd0f460088f988793004437c43c1802230421dcc01121590ea60088e2e8733000c800438d800640121c4c0111e410dae008872886d3000c22f43658006335a1b0c01116290d46008846e8693000c3b7433b80223022192c011132d0c7e001930e862b000c8204313800644ea185c00320a50c0e001830283d7000c0f5430780224b7217fc01110c10bf6008886685df004496342eb80222682169c00312b10b46008897c8597000c67d42bf8006471215bc00324b50ac60018dac855f000c93a429d8006445214ac01116d10a460088502851b004475d428b80222faa143c01121e909de0088fc284e300445bd426f80222022132c0111aa5014e008805284c700445f0424f8006262a120c01110ad08e60088858838b000c0e24235802218b2119c0110c5108860088630843f0044319420780062ada0b5c00302d5054e0018152840b000c527414b8006052a0fac003144107c60018a8483af000c55841d380062aa20d7c003157d06a60018a928323000c352418b800628e20bfc00314c505ee0088b9282f3369407485fb0dd605e4283841e82f32c2444587a082cb0e8c0bc817b06f60d6c159816482f30d541d1842282e3004471788be82cb1bdc7b3415180221b0c21f885a829f004479441298642104c5d2412780061e1c021844f089100de574863b0dee00dc00985f11d220ad48cb40e381c62ed200ac1f90029048e0088589018904560088f448223161c4ee80bc81f700442c3872902f238fc05e40dd8006054c0d28669189a050206cc00314e903460088c9a817f004458340bd802238bc10e409d802207c2026c0110b0e3b043948e2f030a07c4160402980221b8a011c3b10a990056204809c8023000c008400d941e03ac52b4003801a19dc0018bcf001a000c20d884b01f6000c05f8023015a069435680150dfe06e200ac0230276069400180bf015a00342c4841b1096194c1998fb880070034001910f0179000e026800d017a034400181a902dd000e026813b017a00d42c4800d170e03d419080291062000c5b488a1016a151400a817081a343c400640bd809a00a405680bd009a003a014c00d004600a40568b8700062284205853f062900a600686770052008c0ff81a5044e04ec0a08797192a03f4067878d1842053c3a240bf96b2003204ec85108fd00fe2c48c470cc219745cb90af05921862014cbc30052008c006809d10ee00fc007409d8046003c011809d015a02f60d281d502ca20b435680dd0805027601180ad034a027405a87c319fe0594052ce8d037102761138023034a00343c084db0c7630842d2809d08420e74292409d82760f2c1c14023801a008c5ac804c81372394044408d85622a3a026c023001a002c176887706420644422403f98ca50b41708d38804700a4006804d0836008c07d884a804700fc04d8a3b07120234014877b150e0134555800d0b12195472a85b3094a0274559824d0e9a0884138826f000a0c2c51184930246033409483790ec61c2c400832b0af2008a04ec00d08362aac5438e55019216bc2c48751014a)))) (q (q (q (ReplayFast.packedGroup 6 0xf8c03483e481af101c1e28da5060901ee0f48321006a2acc4bf80490df6099c1298121143601ec53f80d707f604a445588e3022a011c099425383d2013c02480f9062507a602483b106ae013c01a83b30df61dd43da8253050a263c51d86b5050609341909297071203f40e18431029a05946558e470ec22a1c39c84bf0f6604a42fa818311c6181416181e90196288a142c7750baa1bec3e182630482062409082848313098c3ba87c30482071c3da87b301a20c8421e8b830abe0624151c24d06a10a160e3933306a210f42af42538f6a1dd4024804f006a099c129898f06420e2414180f90242288c5438b970f6604a40f0825117310a0e01a829884a7099c3da812104f61ecc068820186422e0c0c441438b121182094c7b50f6603440c2404f809e0bb42428a50809f013c0948007170a29745138a571ab601fe1269297049601fc8314129809e04a40a187b31ab6001c05f87b5170a295c0de858f0846089c225412984ce04a40a1404f8092013c00387b5170a2974513820108361ecc0c28d5b24e6093494b867520c629940e1899d07fe0b02100c00714ba1dd451385d50df600d453287c304c609040e3824d07fe05e61a8855e809f01241338d5b02f20c54113804f00f505e66ad87b3017e001c3da8b850312299433a817883131dd43e189dd04b105e63d4846c8253356c01a8775017e001c3da8b85025229920a1c00714b903ce0d080f3002504862cc83a308ed0406030814281f30e84186404f874207ec02740a98d8e10ec7a1404f8f1a013a024c0490152093c10281d303ae07d41c883210202062c1268457243e0c0c831820701fa040c07f8179035e00d474381f10b8604840bf8e6d01f104860f18c6d05c24d5207cc321049e0e441269063020603fc0bc81af006a0d8494b8c53086603e418885750cae156c38582cf02423d420bcc33b07720c6c14841018152081402481f503a6099c08080351d0e11ca095c1e1037a23b4129410183ae08141c8877503a6063c1cc8369067610fc21e83b905be1acc14b8701115a2dac023818904f903e61c88c5306461dd4127837d037a1b9c72384eb052a1eda054c049092203e40548a4712f62a8c1428a3123ae28641908007102a4a5c05f8379020603fc0a68cab1b421ce43aa40a981f2012424880a912c60bb45248a0d14a2289419d8411049a1ae435b8803100a04ac14840a981f2012408080350cb202a450d80070f520d3c52e8aad07da111c7438cf314fe05e454640a9809203e408080350cb2124408787b3069e1ed43d483fb04261aac02c81bd030a24a409283211b420d840db84eb01520b12080c491031e040419d826304260c8435c86b7087a02fc48982c081f30124248826701f200d4049820112f62a8c1428a190f660c841b080bf0f6a07840de818511da0944129c22b065e0b12128c2511b420de408186e6840303e4049803504ce012424886590402084c00383530f6a1ea435587b303c201640fe81bd030a23b449488dd00e22a343ba8125064236841b084eb0456142c146834c840303e401a80930092080450d8e87044e29fa100c2130baa03e401a86590126012424887750f660d3c3da83fb0d5606140c1891f024a094a07cc267009212440c780f91dc2097c5238a49141a34241208263087e10f435b8275052e22a45b582df008e09f4380818986e604c207cc18f04ce0124248818912f63a6c551828504c60c8421e80bf01f106260c7826704260d4c3da828b031227740bd916683131dd4094c7c304c61ecc21e825881f31ed4048c7b304b101c61bf8ffd0312307202dc3570a3101260248071049e08140eb818b04b60c84126929706f2070c07c803500b606a42c78b670f2609ba02dc071040a0c84024825b03ae03e401a83610316487c103824d06f24a5c0e1810f03a6093c08f85d501220ecc086814d07da36841a580a300b63d4a048c5d5006a070c1028321049e047c0bf8e6d0122196c09483f10d5608941a580a303690246219824f0622080432b85750121080612787b681f3081412d818b03ae0c84126837901fa043c0c7839904821d8435382bf097e37ba038c049023e080407c884f006a024c038897b15460a1451891d70f6620541909297000e02fc1b081e100b20de4487892303860534220824b09121d82038c11f009203e4049803504021964038897f14660c8400380bf069e1ecc40a8a5d0f520fb4556810d151a06dc3868c1c821b078c22382dd05c20a8c43840718092047c07c8093006a19641a787b30f6a0fec086821300b20614491812500e21aac0878a2d049a09f2086c0490402047c07c8093006a1964087834f07f61ed43d487b30baa084c3558059037a06144948125064236841b081b709d606d4054c50b058208840548f4e81f308040c780f9148e25ec74d8aa3050a28c48eb824104c60c8440a843d017e1d843d983c681f303e4770825f14922894684824104c6093435c86b7087a0a5c5b5827c81f3080408087c31a1203e2080ca3306420ffc05f881502f60a2c8b340f9821e1f0c13182410d721adc1a987b50f66084c19e805905d2248c13e4049823e002c08080350126043412781d303ae0c841b080490766089c13d85890caa2c7413786ab036e03e4141404983a6075c01a832106c2093c08f80490baa089c0f885890caa) (ReplayFast.packedGroup 6 0x164246909880eb1dfc1e582e709a6182461e87e505c236fa038c41b0cb20c641a787a90d561ecc0388bc912dd01c602c81831252235c179807114f10076005801d031e002403a8a4714860edc5678a4080eb00740c78ba700ea2a2c3da89dd029e0e241ee862680eb2e9c03a401d80ee00bc0c78009003a291c51e8acf0efe0b9c2698a410f721db43348d6106020d3c21883ed20f901d64ee814f00e9007603d800900ee00bc0b5818f159e1dfc17384d30f721db46b08241060210c4353816d07b20be4854801d1b0601fc374835707d611aa03fc1cd022d01ee21c800880ef002c004818f00ee291c2a9828b13ba291c0bd8a0d12c62b3c0298a41100e0cac19684930f6a178203bc18f00120c8402940758f6a0d4c034c28b0c4d014e5b782e71672090c3dc85a506f2090407e84b080933cdc313403b8f6a04a43d9822f04b1007e126824b04de1f142388378801300240eb80490076007c0c5806900a60804126830280a7002400f818b03ae081401d81f50eea093c1cc81af048208e40e383910642093418d835120c600fe07f8290803f00240eb8205007607d41c8877500d20ecc00f81a9007e00d42c7810506420c2c137814d020e1d5c6b5403f801200ec0fa801f0352075c10283910eea093c1cc81af06d209040e38107013a36846b58757014d007e03482670012075c102803b03ea0e443ba824f00921bec2ea8201073206bc1208239038e0c8404e8da1003e04844ce8361058209d416788e101963c5c0c98114803f08e410281f50482071c12781f106ca42bc01f82c90abe08ac02988eb1202007a034c00903ae081401d81f502fe0c8c034803500ea06a42c7826f0606041ca024075806a00240eb877500921b6433a8207063e0a5425f85850b1217b42fc81f080d30024027c39908a606ba01dc00903ae081412780490076096c0c5804f076601a4100832100fe06a2034c009040a00ec12d818b03ae1dd41278049073206bc12086a700d201ce12581a880d318141268bdd20c5013e00482050076062c0eb824f009205fc14e8323252e487c21a82070cea06a449f82ea8077012401d804f0012075c3ba8205049e01241cc81af00d206a413182410642071c21e86c50d7a0a5c07c941f1b420b141038593052901a600481af0732013c08f81d70eea081412780490baa002c1318241064210c40e3843d1b4201a40f8807306c23cdc0d381b5027a0a82039c6fb01f2157c2ab831e80d318142cc851d00f5013e0048049009e0024157404f835e00ee1d082270075002600580088067132411a81670585007e16381990ff5002602486fb0012258c176825f1492294477087a904c609040e3801f0f663cdc0228da105820a5c27588f50f6a00cc0c28cab0cca1ce41a7850b031a0882019c04504ea24ac47e87b303324f0a00fc009149201241768a5104c6097c7708241038e258c027801f0d8a507c0228da105820a5c16780330b260424012c02504dd007e1318241038e1bec00f8a25008a09340bc401f84c610c43d48a4b04821a9c521835702ca29043d981c712c61bec13380f9141a01142af805307820b1c4018ec504b1002602783b300921bec034800912fe2a3400f858f00e62acc43e832100ea28cc3bd881504de1ecc05f818501220a3c03b86bb02c501de4bf828f03fa243446e81bd14660c842c780a300ee110468d8375021209140b48145043d028e4bf818514661dec0b140918f723e6a03ac009009201cc559801f044e29fc0a18a1b074200ea039c01f00d2002454686bd0482007c0348009151a163c3e587b30f6a106c0b8401f8092002403983f900d22a34027801f04821b1c36289dd22d101ce068838f14fd007e1fc87b924be37a47cb83590f4203cc156842e801301a402783b300921dd43da80910f66106c0aa8ba7030606f4085842903d2163ca0f801f00220a54137807508ce00245d381bd003e07f446781e111da0614484822b038604ac1a680a300e507a63da87750f66106c5d381bd02aa0c846d084eb052a094a039c0731e9e1102085c0910092013c03481550f721eec129841b0f661ed40c286e703d20a0c51d810b0d6907a63dc804f009207a4141c87d1f35094e54a87a3151d058e16083090a8101d62c780750d7e058c285821e83d31ee48a586e70d7e06cc19b415588361ecc3da87c304c62b1c79b8241038e25cc0aa409180d2013c1d98035012207a451d8a95131e1ad4190824b0216053494b41e9812201a402486fb0f860c845c1838f03d2092c0c48a7883d31ed43ba8a2b12be28b406887b3283e070a048c0350f6a01a4024826701222a544c78389071e2a1c3d980290e72070e0f081bd11da007c143873b05b208ac1a6409184ce1ed43ba87c3064201141c48b83012101a6027804900d208040e18ab306421ecc79b80bf0f6a27740a789f483870124027820100d217541d987750f661ed420d81e904a628ec35a898f049a061419083751212247c0e18441029a01dc13e425388361ed43d987c31e6e09043618321008a2e0c38741e988361ed43d9820103d2263c0de8321044e120c5434201888e3d8a0f4c26708361ecc099c7b5040101ee2fc859903f60e849f780ec80d3175402780490df600d40f48ab300f628cc40a83ff0712053c1e4843106261ecc4fa854925c20d6c1bd86f7220a)) (q (ReplayFast.packedGroup 6 0x36946cd8938808f185425d8f47137a104c032853f04061d32010c00902a600e400480190b3200d40a981a50cb2336425a8021052617ec7aa81ad064d00861a783ed0219007600c80350012054c0d2865903b9006600480ad02a6007401081410d7a006409d87a902de011c1204019959e0062010c021011e0062023c7b903650076004800f0032008400e802f220a09a407188510476085a00cc009015a02d40238141158e0062017c3a706b609a413f40198012054c01c800901ea02b4017813b008e01d40dc8141016a1f0c01086fb033e054c00c81c1021e034411c843f0f6a04a41ee816280ef0e9c08c401981f207b42178119220a019c0fc817503622d4c821801901720bec0794075800e054a02dc3b100ae01948ff837b073e214406b4047801202d400e802f0276008407a8601008e00240a9803900ae016c1c291fe80b70d5c02b84070201011e05687c3033e054c02386c10d86031409482c080af0d5c1d8842f00b61482023c33b015900be0048021005e050400480b5015a010e563838e805f002405a8021015a054c2fc8599003a147402380390b3217e43e18043219200bc0804047801202d401085990bf2007428e80ad0f86054c07682390862040401c40438b3217e41a280f71bf21bdc5a983e901ce0ab44d4402f886208e200ec00901ea00740a940218012069405680f5033e054c017813b004207fc094822c8043002402181d5034a054c017813b0042011c1f6803905ce0f6449384451b49011e334834e808700240d28153005e04ec33480ad01ea010c0ff80dd01a20834382404380420024017855302a603d409d81a50072033c0218e8707860eaa017cacf004300240d280ad02a602d43e18037001200bc0ea80ad016a1f0c0b581a502a60084023813b0cd205b41a7823907da10c423e847b1b0620ea023c021001200bc0ea80ad016a1f0c0b5816d047210c40048153052612ec6fc8f550ca60d3c1f683e704e611ea010c009005e075405a80ad0f8605ac0d280f5033e054c11c8431004216640048153052612ec7a38653069e0fb4187827307ce00e4041874d05aa3e9a01bcd09028100be0048153033e03d405681a5016a089c010c13b025205ec1ff83b90581007600381b88013002401083ad003900860058021035e081401b818b04da00bc0d483dd029e0ffc160807f03e20c840e48047049e06141148280808f3e8c74a402f804200dc0c581af040a093c190814f07fe01fc0f8802f1e6e162403d81f506ca3d6c1148225034e0f5c1504037801200840d78205003a1d44133832100ea06a403f81f1050e14e41b583ff00f223c402b83650606082412a402180160082014c43b08590086004803703ca00840048029003a1bec03b8963148628943bd804680ef002400e86fb0052008401b807f00ee0f743da895b0efe0c840a783ff058209d409488e1142628ac6d184df161e2c7c3bd8243022a1dac098826b0a8101de50a8a2d14f20c841c48b970f661dfc1b78210806f00a400e803700ee258c5288a430b1e1af412084f90f723b7c51e82ef036629040748dcb0ca60f6a03bc037005201dc4c78a950b1e001c3d987b5083601640fe892911ba01fc543865f1fc634143d48c89051a0d041eb850b0d760cd203fcacf001101de0388037806e29440148021144a1dec52189630012007437d8047959e29041e987b501f500de00e81fb006e008451d877b07120c843da800714ca00a454a898f0012007437d8acf150e04a418e8047058231640b1404780522a543e8801d0012152480d885101fa0a6407183bf048d00de00e8021001200a437d8acf0f6a2e9c190814f07fe00dc02383dd058202fc488404787fe053c00e86fb14f20f240948431045e0b0412085490d4e102406f91ff00ca0dec06b40379e1209b451387b50ef6259c567925301a203ea010c02900ee00845288a43141a0024133801d0df60ffc1ee826504ea23844548107159e011c520813107a60452010c0770012079403b80290012007413386fb159e084c3da807f04f604a43d980d111c6008408a9389006e285203fc00714aa47d48e8812e80ef002402b801c806f0ffc20f402980160074004807b005e01dc4b18a510052012c27c8a3d1d9e18043bf82e707b214045748927056a441437b82aa805328344b184f90f6628f401b802904f500de004801d0f0217e414d8599006e3b3a03bc02f00f6002403881e480eb002400e860b09a61b6c49d40718f6a106c5d383ff029e012202ac12907fe053c3f9844d0581014e32f85891e6e0e9409483ff029e0b02017c01d00460022014c58908ba341200ec009003a08140e98321005200d401781a90b1e09bc19c8052805f00a401a8009003a08140e9802f03ea3a1c029cacf03e100be0148075001100a6004801d03a608140c7802f03520afc786828b07fe0a5c5b581a90ea22b3c0f8840b1da200a2017c01d001200bc0fa818f001608141908acf0efe0b9c269805303e20d1c3dc90d10eda062c14e8f390dee08e410c8d70805f002400e818f03a62b3c0df855303e20d5c0178176803b002400e809300ee002c01a8acf000e01540388a19028629f202ac77f05ce134c3f3876d05c2090c0ca805520c501de00e8093006a213c0048acf00ea1f44109800708361ed40388a8b14fa1ecc014865f0b66) (ReplayFast.packedGroup 6 0x141489383bd015d00ee003800100061b643008d870075010e49080068077001c00080350066197c2c48d0507da20345938aea806700440058a66803f001c008800b0002213c5e1803b0fa2006c534803314de28a4194801e8077001c001861b0022002c00080350db2361c01987b514ce197c2c483a50f66341401d8a6f07da0164406832915d6246c06484208067294c008c00300021e8c000800b00e200d48b587b30f6a35f432f8589074a00ec3d481bd143a2ab419480b30021002e00380030976002c003912d2191002e43484768007000402f800b02fe07d40eb81d3049e00d402181f10b12195400186ab019a0ca41b08011036e00cc21982968087074c01a8cf3008a06a2005c04d000200d4027804300be002c8f88a6f029628a403d86450f72141c796843103d501ee32c8a1114d2299c71d8c7a809f29b4021c05f000200d4021895b009e2a8c52d8a1914fa1ed41dd87b30f5216247628fe3085206f419883290021013e00380350cb22e441668bc3009e27b43d484170d561ecc48e8429030a06f448b807d0eea049403d941f0b1e1aa4285823280fb29fc19485890b660f5c254407b8d56049413e93330b1216cc31a935d0951010e02f8001006a002c5518a5b14320ca40228a8b0086131c5184045844e0112005c007000200d432c805f17220b3417181bb0016256c4f687b30d56061403d858f0d5240341bf80ab04664bec247873b02bd01ee2ad82f680bf017c035c07101b1017e038814b000200d40348a6f14da19645c887b323e2017c00d8a69026a0dfc055819b1dee1ce4250405f800e182432285071b16017c089823713020584271874680d3001c25d80ef0c2a21a479840618cbe1624669404f92ce29543d98022809b2f0c0034047902e07c2019c3291c020ddc08181368017137452d4001a776013c0008ab3131e299400587b30f6a0a643c88047150e197c2c483bb007610a40de832906c209bc091873b02ce00cc4319126808f2acc0c7898f008628ec194801d152a163c00f401d800e1664023400b80022994559800b150e00ec4c787b50f6606f40c283bb0652001c48b8775131e00145118251072609bc39c84a912860b12005c38f031d00060058001003a10dc15d4029800e12f4032886905e1007601486fb0002002c1c7801d07e6001c005800100521bec1c7801d072a08f4891806b00d20ebc5bc91e7073624d40268cfc803b007400d806101520dac4a5406ba6b2002a034c029071e001c033823f0e9a00142578cfd248620349c68358809b0dec23a40298002025c005401b83ee25ba000c5d50016013400d802905fe1b041948dcf07a2393c0348c2304ea00041dd406194fe35549ee401b8baa002c00d86fb0039006e0038357009a002c17f86a700e2256c03d806b08320184003801b046e16bc67e928924f60f82030c00700c20d5c853837b1f7901ee1728679062501ae0038079097226040354079800e0d5c0338191274244b41f084e309e24752038c005000d01ae032835b214d01a621b80951b9d01360058019009a256c27c40458376001a021c085000d002e022800b14ae010c8e88a5507520f4c4b387b500ab277410e404394ae29740218a5d20520cea022c77514b9002e4b3800b14aa0114029c65f1a0a1624166821500450116005805314ba1f0c1318241038e001c37d85d5008a2f0c2af82a3144d014e0048a5512ce297452d82b1069e0b343d983fd032e16d469188030839002e00385990016296c023c5f912ba26a40238006801700244b3800b003101368c180068033001c25d8293003221aa023c4bb225900ee33983f7069d007621b83290dfe0f44138801c8047002468286631fc5007613b855e80330f7c76e400b8cb2116a004c33f000f001c0048040800f002c00e8009003225ac01d877b14522b3c5338023000e294c02a8a770f52049c5384023801200645678a6701a225ac01a8a77004629a43da804c8047002401a8a77003200ec3bd8a2912d6154c011806d14da01ac538403b80120064105800714a600ec03887a914ee29c42cf81e30fb601f46f484a727c900ee004820b12d6011c5338129064202fc00c803514ee0ffc0a7841f007629a413383571fa9011e567801980120104004820b00320bb401a80d914de25ac19087b3017e1ed40de80470906299a023c00901b2006417680070f5229c4529804700320bb4004820b14de0c8401a896b14d2163c00f82271451011e2cc80470db20922023c009029610aa00cc0090082002453b80090416006437d800b003a011c537896b1d7e299c029824b1d82034409940538012082c5378a6700a60622023c00904160074005801900e20e3a00cc019003b002406c4019831e0024105800b0f6a2e9c1698a6d06a61ae44ee8068801728fc004c00b0012054c01c8019003a1f6c01a800902a6011c09d8079027e1a9c0d94079803200240f3801c808f2b3c00e4021880e35a200ec00902a600e40048019003a1e8c0a9401d8012006401a80f50042003c00e81ff028204ec2c48153034a067c7fd94150f661ed402c891b169a12a200ec019006a0024010813b034a0e0c0048153004204ec00e8019006a21fc08640218012054c01c8009003200d40d2801d00420504023807599e6033a023c009003200d4113844701ea0984190804701d2))) (q (q (ReplayFast.packedGroup 6 0x244543403d818a016c02b80bf0701006e00080c5007a203402284f30002031401e880d008a1ecc1d980db014e013c00d8090808b03141ac80f7056a098412b834301b6037c22c403d807a028402282d30d86004c5338a1112d61ed41ff80a30091028601e80010766036c022804f0cbe0282027ca7f12de308c79b826307fe10fc05d8296808b00f400e8044807b00041ab804f05a61a9c06880a9086200f2068c35b098634c4111850d02f9013e06885ad06ae000400983b301b6015402d8261082a0e7407b86530596256c1a782cd0f66038c0278187094a0dc4033817d06b6088a068c0d10032299a068c0010026036c02a805b082a194c4ad8019184629f44ee828b08060a5c53f80bb9456004c5099333167e36843b08739058a03fc3ab40a981be031406b83e302ea4d92032c06501660372053c00101b602a204fc0131446286c04f8a1c8147162426c4003818a0bec00183e0813b023c00040958026072a038c0c501d9016605c810d088a02ea02ac44305660462016c01314ee28440758a68802701c406c8055005a004c04a807100021ea43d987b5013a028c2c780a717fa03440358a811f6e0162068c07100aa004c01680a30b1e1ed43d987a9150e0d2402cc0591a09029e06880a700ca02cc07740a7818a034c8648122814710240358a94813b027402a8013012a01c400080d108aa29a435e903505de1ee407486d2813b1ecc02a801300e200041d9834914d2299c08a834e80ab01c401a8a7700e2004c04a809d14ce1ed400d805507a6044202ac071002629a2016c01300d2006c02a802d01461ea43d987b5069e0164038806914cd01560348071009a00d43da8a2914ee004c00d807105a6029c53483d30d8e161c02a40a7803629e453f8c23049501fe026807e8027000403880950026029c3d987a901460d3c1668a670b120e9402c40138c0a031401a83b1038a004c1d3842f01be044c059889301de116409c82a90bea1d3424b80e080270d5c1d88605018a024c1f081a10e5e1cac0ba853b0aba037c08980670026052405982a501f60b6a04ac06901ea0004062849b00e200d453b80690129030e06283551019016608f85b5032e01640de8929119a0cc40614095812e025207ac01100020ecc04a80a1869e162416685b50b660e940cb853701e9001e05080068253127400341279302001a092c279000d01be037800681330264003412383e6001a069c0d3000d002600483da823b168c003411b8f32001a08cc8b5000d045e2d78006822b00242724113a872001a028c051000d043e5758006821b0474003410ba742001a084cda7000d040e5d180068103020400340e181c2001a080ccfd000d03f64d2800681f70b5c00340f9968e001a07bd43f000d03d600483fc81e74c5400340f1a62e001a077c3cf000d03b60ed800681cf4d0c00340e59a8a001a071c00909ed037e832800681bb419c00340db9882001a06bcbdb000d0356078800681a303bc00340cd95e2001a065c367000d031e1b18006818b0ccc00340c38012036a05fc40d000d02f620780068173101400340b3847e001a058c237000d02be11e800681570e5c00340a9800e0ccc130943f1371029e003860501de45bc2cc80ed097a4a92051c0710691027600383a306aa48c204bc45114d902560388a6681270ec425640918f6a008a047c159000d01f626b8006800301f40008085809a4caa005c04d001501fe3ba914080fb0134000800b80e237c2002c38b03e9000e1da81568003001c0058035000601f40d4858f02fe093c0008047159e081c0f8832908020c9403f81f5000a036203fc3291642323405984330e0d01f6003800100061dfc26982e70eda0364366876521a1002e0018001035e05fc06c8007000a07d4932800b035101b600383570762126c687806d19fa17dc1bd836c80f7161c05e406d800e0d5c68786050aa101ae058800680bf001c4c087450e9a21a489690c90ba2172c040886b06ba0d7c28a82f51dcd013e004834f0cc616ea008c65f08dd000e0008003002247c4023c007006a1dfc3ed93a11b223e7c3b3899109a213342554011800600448f8403b800e1d143a384b9095e08fc11b817300cd00460008acf0006004401d802d0692390c252927880770004019c77f09a60b9c3b687df1cb200ae8bb80068023001c000877f2742000c15e802b1b4e001c000877f1c861d1c25c84af046e019c1ac80e502e6031c63980108057001c8bb8000803f001c3bf849b0186154c036401194a6000e003800100062b3c3bf86cd000a0fbc0088007006a00b43a284090e8e129411b802b21a220f425f85b318f9004600386cd0efe134c17383f507b1003625b8006800701c400080110006256c00f8033005a390c252800d20162a1a006c4f9001900ce00380010efe3a0200fc0070d9a0002008c007000201c43bf86cd1c861d1c9d08da7097212bc11b806722460d64631817301ca031c6f0811b03b207341f08087075e44d40b5847e8017134c5f34003959e00060058011000606a4000817f03ea00d42c781d7020e0ca40124003801605fc001800101b2075c01a8675040e007c1948046803f21f40d5401180d6002e008800b000200d4427801f00761f4400d80330cbe16d42d98d050f6647c45088a6f01aa033425282cd03fa06f441988dd0246) (ReplayFast.packedGroup 6 0x2b40dc8437001a00040078fff0281003e019800a801b002c000800d015a06e403681410002002c02681c10efe01dc085810901ce033c1c39264801b000405681b9034a3a9400081a5015a06e40058001003e305c0a0400b8002010400180010072000400580b5009a003400187a3000200d40088141034a01d401a80ab001e031405c8103088e015408d811300ca031c05b831700c611e40f78180801f00040d281b9018200040028003060e04ec32f87b50f66003c39d815f06fd004600081410b1e004403481ff1902033a006c001016a002c00680150cea004a00ac0b9088e369400b4013800204ec0d281b90182001400180350cb21ed43d9800f0e761ce40af80130b4a203408084650a0a449a009c0350b1202c464c400f8b1209ba006c0992189002e00080030072000400680b5015a1f0c00590350281002e00180010016180405a804d001a02b43e187b50f66003c02a8013009608e400a8431097216040928f3d09f5005600280c50f860ffc4ce823902a210c4160802121b20612009c0b90156046c08980510b4a14542324011844e12ec02f400d8006000405a80ad0072003c02280f88017000405a80ad0f86069467f80010006069405a80ad0f86001c01b800106ae003405a80ad0f8600440098055073a105406880790346002c1c2822280270004274401180020d5c05680b50156003c02a8113073a0342007c001014900360018001034a02d405687c3003200da005c0df01ae05d493d80f300cd001e000800e800b00040cf400382a60006002877300021dec021818a800300143b9801100c2004c0038015054e002c0068001018a126c00d80030059005600980071be2004400083b312b6014c00580010172023c00a401b800e00143bd878a802b00040028773018a00ec094874680230034003874100090036567800b80fe0012003c0af1dda0016002801b01b1001600280010016004c01a800d002a006c00883ed0056001a00dc015001a001400080c50016203400980b90206111c1d683e324f6045c079810f0bd20ae200ac00500d6002a006cacf0017002c06c800b002600340eb824f0002001405c810301b649ec0c58117243e081c04180170f7201ca006c00b01b2002c0eb8001000a036c0c5800d040e0e3402e40119f6e0d3a005c0110016000400280350026031400a806f01923f8c53340178b4a03e200ac00b000a004422f80348023004400080050036002c0098035018a0054037801d01aa02bc012844f00fa005c2318022804b006c00580010026004400a801d015e031403780d507c64e9c03e91cb0047019c25e8126803b00040028013039e019401a80c500de03b406a80b1003a04a424080b6803b00d406283e307ca0ae405b80870301006e005801300020314008801500de035401480fd00ce02cc156806505b60a24038401581be02f401440118016001400080c5218a025401a400b8002001401a8013018a02e4081844701b604640258273003649ec08b80cb01e6002c0e88d510116021c008820110fa005423f886f0302019c38d87170e2610947738f7c8023002c00080050036036c01a80130766004404491bb0f660d3c04d85891d8a009c071400b8036002c00080db000a111c08c82730172015400e887d0d95007600280350f6600042238013076600444ad87b5069e038c09280230326065c6c58a13025a016408e8da28037000406d8005088e04641398103017200d400d887d053e11fc0ce8017030203a404080f321923f24033401b807a000406d8005001a040c0ad8035011a109c018400d888e02e40628da51cc5001600680d9002600340fa801d03e206bc1ff8005049e00940758f37014605440d48275003605741034025800202e4006801303ea00740f88005035e031424d81a9020e3fdc25f808f040e3f4c21880cd24f605d408b80f300ce0d640be83d508910016009800d03ea06bc127800103ae00141cc820f06d2036421f80db0316093418d8b3f06a21d84402803f0ead0076567800d01b2003400080db035e029c15b400d801a002c042400d804a0034009895b003a1ea400980010766287454087b3005d00f6000859901f100b6009895b14ce29c4534836b07a614e40a34025804a003414c40258002031424d800d003a35f420483d30026256c1ff87b500f50036016800d004a004c511800112b60ecc3d98acf150e00be68280a301c500b60068025013a29da012c00d004a000c00d802c8007006c0098001007a00ac0e780e500ca0d64024802f085e037c03381750005012604b8a66807b030c0004025801a006c000801312b60ecc04e87b3003a02440098a7901d6284a00ecacf0019006e0008013018a318c862823101ca03dc15a825d039e04346e0400d80260004062801b004a0bf4168801d086247c488480b90d7a03340ba80c3001a0d64406402580360a6200ec01b00020ecc17e843123e2036c012809f003a35f432f85891a0a028c1d287b301c50076000801b05fa47c406d8431004a077c00e8030804b000400980b901b60464066827302ea0094090927b001a03cc0be842f00ce0f54049402582d6498200dc0130002031400d898f1566288c01e8a95101a041c2c28045004a178c80d8105100a0cac19684c1079a04dc3e3821a807b006c000818f007a1ecc4c783b3003a)) (q (ReplayFast.packedGroup 1 0x4ec32f8008801b0004008800f0282003407880eb019d0046005808f0019003e00680b9018a318c40690c5021e046c485400d8016011c00080410002) (ReplayFast.packedGroup 0 0x3800b00d600040568041000a000c000800f0282004435e858f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h54 h56 h58 h59 h64 h91 h100 h113 h114 h120 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z2925 57),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z791,Z4010,Z791,Z791⟩,(R Z1504 u32 32),(R u100 Z2254 100)⟩,⟨⟨(R u71 Z308 71),Z3303,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z986,Z4118,Z986,Z986⟩,Z1638,Z2359⟩,⟨⟨Z478,Z3547,Z478,Z478⟩,(R u71 Z1155 71),(R u100 Z1850 100),Z2444⟩,⟨⟨(R Z628 u69 69),Z3928,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1377 27),(R u100 Z2048 100),(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3104 u122 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z845,Z4030,Z845,Z845⟩,Z1525,Z2272⟩,⟨⟨Z368,Z3324,Z368,Z368⟩,⟨(R Z1028 u5 5),Z4139,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1684 65),Z2379⟩,⟨⟨Z528,Z3645,Z528,Z528⟩,(R u57 (R u27 Z1220 27) 57),(R Z1900 u69 69),Z2475⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1418,(R u121 Z2102 121),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3200,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z4052,Z892,Z892⟩,(R Z1558 u32 32),Z2313⟩,⟨⟨(R u65 Z409 65),Z3385,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u6 Z1063 6),Z1760,Z2396⟩,⟨⟨Z561,Z3773,Z561,Z561⟩,Z1275,(R u70 Z1944 70),(R Z2511 u50 50)⟩,⟨⟨(R u7 Z701 7),Z3968,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1440,Z2150,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3245,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z948 u91 91),Z4087,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1617,Z2336⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,(R u7 Z1120 7),(R u100 Z1827 100),Z2419⟩,⟨⟨Z592,Z3906,Z592,Z592⟩,(R Z1317 u122 122),(R u71 Z1993 71),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z739,Z3988,Z739,Z739⟩,Z1471,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2846⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z802 1),Z4014,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,(R u100 Z2258 100)⟩,⟨⟨(R u71 Z312 71),(R Z3312 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z995,Z4123,Z995,Z995⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨(R u27 Z490 27),Z3608,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u56 Z1170 56),(R Z1874 u5 5),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1384 27),(R u57 Z2070 57),(R u114 (R u100 Z2687 100) 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z856,(R Z4035 u32 32),Z856,Z856⟩,Z1530,(R Z2297 u173 173)⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4145,Z1035,Z1035⟩,(R (R Z1716 u36 36) u50 50),Z2383⟩,⟨⟨Z538,Z3670,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),Z1905,Z2481⟩,⟨⟨(R u70 Z674 70),Z3952,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1422 u91 91),(R u121 Z2109 121),(R u56 (R u54 Z2755 54) 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3208 u118 118) u125 125),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z903 27),Z4057,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1569,(R Z2323 u125 125)⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,(R u6 Z1074 6),(R u100 Z1773 100),Z2404⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,(R (R Z1291 u58 58) u154 154),Z1958,(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨(R Z709 u143 143),Z3974,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1452 u157 157),Z2161,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3258 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z954,(R Z4092 u32 32),Z954,Z954⟩,Z1622,Z2341⟩,⟨⟨Z457,Z3489,Z457,Z457⟩,(R u7 Z1127 7),(R u100 Z1834 100),Z2424⟩,⟨⟨(R Z601 u5 5),Z3912,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1321 u122 122),(R u71 Z2000 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z763 u32 32),Z3994,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1479 u125 125),Z2201,(R Z2853 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z814 u145 145),(R Z4019 u32 32),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1514,Z2262⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3316 u120 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4129,Z1001,Z1001⟩,(R u1 Z1655 1),Z2368⟩,⟨⟨Z504,Z3613,Z504,Z504⟩,Z1191,Z1881,Z2464⟩,⟨⟨(R u6 Z644 6),Z3938,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u57 Z2078 57),Z2700⟩⟩,⟨⟨⟨Z88,(R u57 Z3122 57),Z88,Z88⟩,⟨(R u114 Z875 114),Z4040,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1534,(R Z2301 u173 173)⟩,⟨⟨(R u1 Z386 1),Z3372,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4156,Z1043,Z1043⟩,Z1724,Z2387⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3746,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2485⟩,⟨⟨Z682,Z3958,Z682,Z682⟩,(R Z1426 u91 91),Z2124,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3226,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z913 27),Z4062,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1581 u91 91),(R Z2328 u125 125)⟩,⟨⟨Z431,Z3424,Z431,Z431⟩,(R u70 Z1089 70),(R u100 Z1778 100),Z2410⟩,⟨⟨Z575,Z3897,Z575,Z575⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1971 7),Z2594⟩,⟨⟨(R u71 Z721 71),Z3978,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,(R Z2168 u122 122),Z2819⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3263 u123 123) u125 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z975 u148 148),(R Z4097 u32 32),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1628,Z2346⟩,⟨⟨Z466,Z3505,Z466,Z466⟩,(R u71 Z1139 71),(R u100 Z1839 100),Z2430⟩,⟨⟨Z612,Z3918,Z612,Z612⟩,(R u27 Z1336 27),Z2005,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z772,Z3998,Z772,Z772⟩,Z1487,(R Z2219 u123 123),(R Z2857 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3100 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z830 65),Z4024,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1519,(R u100 Z2266 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3320,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1009,Z4134,Z1009,Z1009⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨(R Z524 u91 91),Z3637,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1213 u120 120),Z1889,Z2469⟩,⟨⟨(R u6 Z651 6),Z3942,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,(R u121 Z2093 121),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u54 Z3167 54),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z882,Z4046,Z882,Z882⟩,Z1549,Z2306⟩,⟨⟨(R u65 Z402 65),Z3378,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z4161,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u114 (R u100 Z1731 100) 114),Z2392⟩,⟨⟨Z556,Z3756,Z556,Z556⟩,(R u121 Z1260 121),(R u54 (R u6 Z1925 6) 54),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1431,(R (R Z2142 u58 58) u170 170),Z2806⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z4081,Z928,Z928⟩,(R Z1585 u91 91),Z2332⟩,⟨⟨Z440,Z3443,Z440,Z440⟩,(R u70 Z1100 70),Z1786,Z2414⟩,⟨⟨Z579,Z3902,Z579,Z579⟩,Z1303,(R u7 Z1977 7),Z2613⟩,⟨⟨(R u71 Z729 71),Z3982,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2183,Z2824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3296,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z4113,Z979,Z979⟩,Z1634,Z2353⟩,⟨⟨Z472,Z3522,Z472,Z472⟩,(R u71 Z1148 71),(R u100 Z1846 100),Z2434⟩,⟨⟨Z619,Z3922,Z619,Z619⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u56 Z2025 56),Z2656⟩,⟨⟨Z781,Z4004,Z781,Z781⟩,Z1499,Z2250,(R u56 (R u54 Z2875 54) 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z4011,Z792,Z792⟩,(R Z1505 u32 32),Z2255⟩,⟨⟨(R u71 Z309 71),Z3306,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4120,Z989,Z989⟩,Z1639,Z2360⟩,⟨⟨(R u27 Z480 27),Z3550,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1156 71),(R u100 Z1851 100),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z630 u69 69),Z3929,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1378 27),(R Z2061 u120 120),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z846,Z4031,Z846,Z846⟩,Z1526,Z2276⟩,⟨⟨(R u1 Z370 1),Z3325,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1029 u5 5),Z4141,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R Z1687 u113 113),Z2380⟩,⟨⟨Z529,Z3651,Z529,Z529⟩,(R u57 Z1223 57),(R Z1901 u69 69),Z2477⟩,⟨⟨(R u70 Z668 70),Z3947,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1419,(R u121 Z2104 121),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3205 u118 118) u122 122) u125 125),Z141,Z141⟩,⟨Z898,Z4053,Z898,Z898⟩,Z1562,Z2315⟩,⟨⟨(R u65 Z411 65),Z3386,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u6 Z1065 6),Z1763,Z2398⟩,⟨⟨Z562,Z3816,Z562,Z562⟩,Z1281,(R u70 Z1946 70),(R u114 Z2583 114)⟩,⟨⟨(R u7 Z703 7),Z3969,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1443,Z2152,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3246,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z949 u91 91),Z4088,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1619,Z2337⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,(R u7 Z1122 7),(R u100 Z1828 100),Z2420⟩,⟨⟨Z593,Z3907,Z593,Z593⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2626⟩,⟨⟨Z746,(R Z3989 u32 32),Z746,Z746⟩,(R Z1476 u125 125),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2944 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,Z2259⟩,⟨⟨(R u71 Z313 71),Z3313,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4124,Z998,Z998⟩,(R u1 Z1649 1),Z2365⟩,⟨⟨(R u27 Z493 27),Z3609,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u56 Z1176 56),(R Z1875 u5 5),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3935,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),(R u57 Z2072 57),(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z868 u50 50),Z4037,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1531,(R Z2298 u173 173)⟩,⟨⟨(R u1 Z382 1),Z3352,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1037,Z4146,Z1037,Z1037⟩,(R u100 Z1720 100),Z2384⟩,⟨⟨Z539,Z3689,Z539,Z539⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1912 6),Z2482⟩,⟨⟨(R u70 Z676 70),(R Z3953 u32 32),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1423 u91 91),Z2112,(R u56 (R u54 Z2756 54) 56)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3209 u118 118) u122 122) u125 125),Z188,Z188⟩,⟨Z905,Z4058,Z905,Z905⟩,Z1570,(R Z2325 u125 125)⟩,⟨⟨Z424,Z3413,Z424,Z424⟩,(R u54 (R u6 Z1076 6) 54),(R u100 Z1774 100),Z2406⟩,⟨⟨Z566,Z3868,Z566,Z566⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1965 7),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3975,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1453 u157 157),(R Z2164 u122 122),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3259 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z957,(R Z4093 u32 32),Z957,Z957⟩,Z1623,Z2342⟩,⟨⟨Z459,Z3491,Z459,Z459⟩,(R u7 Z1129 7),(R u100 Z1835 100),Z2425⟩,⟨⟨(R Z602 u5 5),(R Z3913 u32 32),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1327 27),(R u71 Z2002 71),(R Z2643 u113 113)⟩,⟨⟨Z768,Z3995,Z768,Z768⟩,(R Z1480 u125 125),Z2214,(R Z2854 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z4021,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u100 Z2263 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3317,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4130,Z1002,Z1002⟩,(R u1 Z1656 1),Z2369⟩,⟨⟨Z507,Z3632,Z507,Z507⟩,Z1194,Z1883,Z2465⟩,⟨⟨(R u6 Z647 6),Z3939,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u57 Z2080 57),(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,Z4042,Z876,Z876⟩,(R u27 Z1545 27),(R Z2302 u173 173)⟩,⟨⟨(R Z391 u137 137),Z3373,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,Z4157,Z1045,Z1045⟩,(R u114 Z1725 114),Z2388⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3749,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1249 121),(R u54 (R u6 Z1921 6) 54),Z2486⟩,⟨⟨Z686,Z3959,Z686,Z686⟩,Z1428,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u56 (R u54 Z2767 54) 56)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3227,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z916 27),(R Z4077 u32 32),(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1582 u91 91),Z2329⟩,⟨⟨Z433,Z3425,Z433,Z433⟩,(R u70 Z1091 70),(R u100 Z1780 100),Z2411⟩,⟨⟨Z576,Z3899,Z576,Z576⟩,Z1297,(R u7 Z1973 7),Z2606⟩,⟨⟨(R u71 Z723 71),Z3979,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,(R Z2169 u122 122),Z2820⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3291,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z976 u148 148),(R Z4099 u32 32),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1629,Z2348⟩,⟨⟨Z468,Z3517,Z468,Z468⟩,(R u71 Z1142 71),(R u100 Z1841 100),Z2431⟩,⟨⟨Z613,Z3919,Z613,Z613⟩,(R u27 Z1339 27),Z2011,Z2647⟩,⟨⟨Z775,Z3999,Z775,Z775⟩,Z1488,(R Z2220 u123 123),(R u56 (R u54 Z2860 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3101 u122 122) u123 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1520,(R u100 Z2267 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3321,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z4135,Z1013,Z1013⟩,(R u65 Z1675 65),Z2376⟩,⟨⟨(R Z525 u91 91),Z3641,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1214 u120 120),Z1890,Z2470⟩,⟨⟨(R u6 Z653 6),Z3943,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R u121 Z2096 121),(R Z2726 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3168,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z884 114),Z4047,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1550,Z2307⟩,⟨⟨(R u65 Z403 65),Z3380,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z4165,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u114 (R u100 Z1733 100) 114),Z2393⟩,⟨⟨Z557,Z3757,Z557,Z557⟩,(R u121 Z1261 121),(R u70 Z1935 70),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z695 7),Z3963,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1432,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z4082,Z931,Z931⟩,(R Z1586 u91 91),Z2333⟩,⟨⟨Z442,Z3445,Z442,Z442⟩,(R Z1105 u118 118),Z1789,Z2415⟩,⟨⟨Z580,Z3903,Z580,Z580⟩,Z1306,(R u7 Z1978 7),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2185,Z2843⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3297,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z4114,Z980,Z980⟩,Z1635,Z2356⟩,⟨⟨Z473,Z3524,Z473,Z473⟩,(R u71 Z1150 71),(R u100 Z1847 100),Z2435⟩,⟨⟨Z622,Z3923,Z622,Z622⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R Z2033 u36 36),(R u56 Z2665 56)⟩,⟨⟨Z784,Z4005,Z784,Z784⟩,Z1500,(R u100 Z2251 100),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2927 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z795 1),Z4012,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,Z2256⟩,⟨⟨(R u71 Z310 71),Z3309,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z990,Z4121,Z990,Z990⟩,Z1640,Z2361⟩,⟨⟨Z481,Z3599,Z481,Z481⟩,Z1158,Z1852,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z632 u69 69),Z3930,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1379 27),Z2064,Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z847,Z4032,Z847,Z847⟩,Z1528,Z2280⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4142,Z1032,Z1032⟩,Z1693,Z2381⟩,⟨⟨Z532,Z3661,Z532,Z532⟩,(R u57 Z1225 57),(R Z1902 u69 69),Z2478⟩,⟨⟨(R u70 Z670 70),Z3948,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1420,(R u121 Z2106 121),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3206 u118 118) u122 122) u125 125),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z900 27),Z4054,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1563,Z2317⟩,⟨⟨(R u65 Z412 65),Z3388,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u54 (R u6 Z1067 6) 54),(R Z1768 u36 36),Z2399⟩,⟨⟨Z563,Z3823,Z563,Z563⟩,Z1286,(R u70 Z1949 70),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3970,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u157 157),Z2154,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3247,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z950 u91 91),Z4089,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1620,Z2339⟩,⟨⟨Z453,Z3472,Z453,Z453⟩,(R u7 Z1124 7),(R u100 Z1829 100),Z2421⟩,⟨⟨Z596,Z3908,Z596,Z596⟩,(R Z1319 u122 122),(R u71 Z1997 71),Z2627⟩,⟨⟨Z752,(R Z3990 u32 32),Z752,Z752⟩,(R Z1477 u125 125),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z808 1),Z4016,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,(R u100 Z2260 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3314 u120 120),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4126,Z999,Z999⟩,(R u1 Z1650 1),Z2366⟩,⟨⟨Z496,Z3610,Z496,Z496⟩,(R Z1184 u32 32),Z1879,Z2462⟩,⟨⟨(R u6 Z641 6),Z3936,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u57 Z2074 57),(R u114 (R u100 Z2689 100) 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z4038,Z872,Z872⟩,Z1532,(R Z2299 u173 173)⟩,⟨⟨(R u1 Z383 1),Z3353,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1039,Z4153,Z1039,Z1039⟩,(R u100 Z1721 100),Z2385⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3690,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R u54 (R u6 Z1915 6) 54),Z2483⟩,⟨⟨(R u70 Z677 70),(R Z3954 u32 32),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1424 u91 91),Z2117,(R u56 (R u54 Z2757 54) 56)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3210 u118 118) u122 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z907 27),Z4060,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1575,(R Z2326 u125 125)⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,(R u54 (R u6 Z1077 6) 54),(R u100 Z1775 100),Z2408⟩,⟨⟨Z568,Z3895,Z568,Z568⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1967 7),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3976,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1454 u157 157),(R Z2166 u122 122),Z2817⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3260 u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z972 u148 148),(R Z4094 u32 32),(R Z972 u148 148),(R Z972 u148 148)⟩,Z1626,Z2343⟩,⟨⟨Z460,Z3495,Z460,Z460⟩,(R u7 Z1130 7),(R u100 Z1837 100),Z2427⟩,⟨⟨Z609,(R Z3914 u32 32),Z609,Z609⟩,(R u27 Z1328 27),(R u71 Z2003 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z769,Z3996,Z769,Z769⟩,Z1481,(R Z2217 u123 123),(R Z2855 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u100 Z2264 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3318,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4131,Z1003,Z1003⟩,(R u1 Z1659 1),Z2371⟩,⟨⟨Z513,Z3633,Z513,Z513⟩,Z1200,Z1884,Z2467⟩,⟨⟨(R u6 Z648 6),Z3940,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,(R u57 Z2081 57),(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z878 114),Z4043,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u27 Z1546 27),Z2303⟩,⟨⟨(R u65 Z396 65),Z3375,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4159,Z1048,Z1048⟩,(R u114 Z1727 114),Z2389⟩,⟨⟨Z554,Z3750,Z554,Z554⟩,(R u121 Z1251 121),(R u6 Z1923 6),Z2487⟩,⟨⟨(R u7 Z688 7),Z3960,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1429,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u56 (R u54 Z2768 54) 56)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3231,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z921,Z4079,Z921,Z921⟩,(R Z1583 u91 91),Z2330⟩,⟨⟨Z434,Z3427,Z434,Z434⟩,(R u70 Z1095 70),Z1783,Z2412⟩,⟨⟨Z577,Z3900,Z577,Z577⟩,Z1300,(R u7 Z1974 7),Z2607⟩,⟨⟨(R u71 Z726 71),Z3980,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2170,Z2821⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3293,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z977 u148 148),(R Z4100 u32 32),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1631,Z2351⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,(R u71 Z1144 71),(R u100 Z1842 100),Z2432⟩,⟨⟨Z616,Z3920,Z616,Z616⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),Z2013,(R u56 Z2652 56)⟩,⟨⟨Z777,Z4000,Z777,Z777⟩,Z1490,(R Z2221 u123 123),(R u56 (R u54 Z2862 54) 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3102 u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z835 65),Z4027,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1522,Z2268⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3322,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1022,Z4137,Z1022,Z1022⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨(R Z526 u91 91),Z3642,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1215 u120 120),Z1892,Z2471⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1416,(R u121 Z2098 121),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z3178 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z886 114),Z4049,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u27 Z1552 27),Z2309⟩,⟨⟨(R u65 Z405 65),Z3382,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4166,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u114 Z1736 114),Z2394⟩,⟨⟨Z558,Z3767,Z558,Z558⟩,(R Z1263 u91 91),(R u70 Z1938 70),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z697 7),Z3964,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,Z2144,(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z4084,Z937,Z937⟩,Z1614,Z2334⟩,⟨⟨Z443,Z3446,Z443,Z443⟩,Z1110,Z1798,Z2416⟩,⟨⟨Z586,Z3904,Z586,Z586⟩,Z1309,(R u71 Z1988 71),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,Z2188,Z2844⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3300,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z4115,Z981,Z981⟩,Z1636,Z2357⟩,⟨⟨Z474,Z3545,Z474,Z474⟩,(R u71 Z1152 71),(R u100 Z1848 100),Z2437⟩,⟨⟨Z625,Z3924,Z625,Z625⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u100 Z2038 100),(R u114 Z2675 114)⟩,⟨⟨Z787,Z4006,Z787,Z787⟩,(R Z1502 u32 32),Z2252,(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2928 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z798 1),Z4013,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R u100 Z2257 100)⟩,⟨⟨(R u71 Z311 71),(R Z3311 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z992,Z4122,Z992,Z992⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨(R u27 Z484 27),Z3602,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1163,Z1860,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,(R u27 Z1383 27),(R u57 Z2067 57),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3111 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z850,Z4034,Z850,Z850⟩,Z1529,Z2283⟩,⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4144,Z1034,Z1034⟩,Z1698,Z2382⟩,⟨⟨Z533,Z3663,Z533,Z533⟩,(R u57 Z1226 57),(R Z1904 u69 69),Z2479⟩,⟨⟨(R u70 Z673 70),Z3951,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1421,(R u121 Z2107 121),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z3207 u122 122) u125 125),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z902,Z4055,Z902,Z902⟩,Z1564,Z2320⟩,⟨⟨Z417,Z3390,Z417,Z417⟩,(R u54 (R u6 Z1073 6) 54),(R Z1769 u36 36),Z2401⟩,⟨⟨Z564,Z3854,Z564,Z564⟩,(R Z1290 u154 154),(R Z1952 u118 118),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3973,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u157 157),Z2156,(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3257,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z951,(R Z4091 u32 32),Z951,Z951⟩,Z1621,Z2340⟩,⟨⟨Z454,Z3488,Z454,Z454⟩,(R u7 Z1126 7),(R u100 Z1833 100),Z2422⟩,⟨⟨Z599,Z3911,Z599,Z599⟩,(R Z1320 u122 122),(R u71 Z1999 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z760 u32 32),Z3993,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1478 u125 125),Z2198,Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z811 1),Z4018,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2261⟩,⟨⟨Z315,(R Z3315 u120 120),Z315,Z315⟩,⟨Z1000,Z4127,Z1000,Z1000⟩,(R u1 Z1653 1),Z2367⟩,⟨⟨Z501,Z3611,Z501,Z501⟩,Z1190,Z1880,Z2463⟩,⟨⟨(R u6 Z642 6),Z3937,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u57 Z2076 57),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3118 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z4039,Z873,Z873⟩,Z1533,(R Z2300 u173 173)⟩,⟨⟨(R u1 Z385 1),Z3359,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1041,Z4155,Z1041,Z1041⟩,(R u114 (R u100 Z1722 100) 114),Z2386⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3696,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2484⟩,⟨⟨(R u70 Z679 70),Z3957,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1425 u91 91),Z2122,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z911,Z4061,Z911,Z911⟩,Z1576,(R Z2327 u125 125)⟩,⟨⟨Z428,Z3417,Z428,Z428⟩,(R u70 Z1086 70),(R u100 Z1777 100),Z2409⟩,⟨⟨Z574,Z3896,Z574,Z574⟩,(R (R Z1294 u58 58) u154 154),(R u7 Z1968 7),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3977,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,(R Z2167 u122 122),Z2818⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3261 u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z973 u148 148),(R Z4096 u32 32),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1627,Z2345⟩,⟨⟨Z463,Z3501,Z463,Z463⟩,(R Z1132 u151 151),(R u100 Z1838 100),Z2429⟩,⟨⟨Z610,Z3917,Z610,Z610⟩,(R u27 Z1334 27),(R u71 Z2004 71),(R Z2645 u123 123)⟩,⟨⟨Z771,Z3997,Z771,Z771⟩,Z1486,Z2218,(R Z2856 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3099 u122 122) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1518,Z2265⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3319,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4132,Z1004,Z1004⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨(R Z521 u91 91),Z3635,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1212 u120 120),Z1886,Z2468⟩,⟨⟨(R u6 Z650 6),Z3941,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u57 Z2083 57),Z2712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z880 114),Z4045,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u27 Z1547 27),Z2304⟩,⟨⟨(R u65 Z399 65),Z3376,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4160,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1730 100),Z2390⟩,⟨⟨Z555,Z3754,Z555,Z555⟩,(R u121 Z1252 121),(R u54 (R u6 Z1924 6) 54),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u54 (R Z2778 u50 50) 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z4080,Z925,Z925⟩,Z1584,Z2331⟩,⟨⟨Z437,Z3441,Z437,Z437⟩,(R u70 Z1097 70),Z1784,Z2413⟩,⟨⟨Z578,Z3901,Z578,Z578⟩,Z1301,(R u7 Z1976 7),Z2610⟩,⟨⟨(R u71 Z727 71),Z3981,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2181,Z2823⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3294,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,(R Z4101 u32 32),Z978,Z978⟩,Z1633,Z2352⟩,⟨⟨Z471,Z3521,Z471,Z471⟩,(R u71 Z1146 71),(R u100 Z1844 100),Z2433⟩,⟨⟨Z618,Z3921,Z618,Z618⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u56 Z2019 56),(R u56 Z2654 56)⟩,⟨⟨Z778,Z4003,Z778,Z778⟩,Z1491,(R Z2222 u123 123),(R u56 (R u54 Z2871 54) 56)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3103 u123 123),Z35,Z35⟩,⟨(R Z840 u113 113),Z4029,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1523,(R u100 Z2269 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3323,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1027 u5 5),Z4138,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1681 65),Z2378⟩,⟨⟨Z527,Z3644,Z527,Z527⟩,Z1216,Z1895,Z2473⟩,⟨⟨(R u70 Z664 70),Z3945,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1417,(R u121 Z2100 121),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z889 114),(R Z4050 u32 32),(R u114 Z889 114),(R u114 Z889 114)⟩,(R u27 Z1553 27),Z2311⟩,⟨⟨(R u65 Z408 65),Z3384,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4167,Z1057,Z1057⟩,Z1746,Z2395⟩,⟨⟨Z560,Z3769,Z560,Z560⟩,Z1269,(R u70 Z1940 70),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z700 7),Z3967,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1436,Z2148,(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3237 u59 59) u191 191),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z4085,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1616,Z2335⟩,⟨⟨Z448,Z3449,Z448,Z448⟩,(R u7 Z1118 7),(R u100 Z1826 100),Z2418⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1312,(R u71 Z1991 71),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z735,Z3987,Z735,Z735⟩,Z1468,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2845⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3302,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z4117,Z982,Z982⟩,Z1637,Z2358⟩,⟨⟨(R u27 Z477 27),Z3546,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1153 71),(R u100 Z1849 100),Z2439⟩,⟨⟨(R Z627 u69 69),Z3927,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1375,(R u100 Z2042 100),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z789,Z4009,Z789,Z789⟩,(R Z1503 u32 32),Z2253,(R u57 Z2924 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
