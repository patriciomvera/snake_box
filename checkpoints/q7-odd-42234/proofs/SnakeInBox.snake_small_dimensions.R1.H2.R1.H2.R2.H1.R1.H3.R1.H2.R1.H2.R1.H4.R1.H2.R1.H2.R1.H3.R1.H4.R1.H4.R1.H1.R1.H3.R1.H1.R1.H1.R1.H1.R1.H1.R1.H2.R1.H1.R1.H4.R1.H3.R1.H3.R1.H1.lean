import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17249067257) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 13422878792) (lf 12013838499) (lf 12013838499)) (lf 69823216705583) (lf 123709890977997)) (node (node (lf 385055) (lf 3211559) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 136350717116456) (lf 101716705222821) (lf 101716705222821)) (lf 1630279) (lf 9445746397716005191840)) (node (node (lf 6641530511650192507012) (lf 3178833) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 5436448843) (lf 61030211084363)) (node (node (lf 2214830101) (lf 3539321) (lf 2214830101) (lf 2214830101)) (lf 101716906541208) (lf 14698569923) (lf 17248936145))) (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (lf 175926021685296) (lf 6510338079)) (node (node (lf 401425) (lf 3211569) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 125356808634426) (lf 129204361732267) (lf 129204361732267)) (lf 1035941177349128326) (lf 55531981545509)) (node (node (lf 1253401) (lf 3539287) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 121510330671253) (lf 2023635))) (node (node (node (lf 1237127) (lf 3244303) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 14161584323) (lf 140202699612367)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (lf 114912455614601) (lf 61029942616135)) (node (node (lf 119309428072601) (lf 3457381) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 13893198023) (lf 15906676909)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 123709622493385) (lf 136905775325369))) (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 97926681079912863791333380) (lf 141302345490653)) (node (node (lf 46731190542357) (lf 3227973) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 130857387475110)) (node (node (lf 87421711769747) (lf 3285391) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 15101206733) (lf 17114718439)) (node (node (lf 123705863938201) (lf 16644087928) (lf 123705863938201) (lf 123705863938201)) (lf 103916332548252) (lf 52232909905947) (lf 210015244632126)))) (node (node (node (node (lf 286739) (lf 141304291852512) (lf 286739) (lf 286739)) (node (lf 801734203301724323) (lf 14630838362) (lf 801734203301724323) (lf 801734203301724323)) (lf 140200551866543) (lf 123709890928845)) (node (node (lf 1433745) (lf 3408169) (lf 1433745) (lf 1433745)) (node (lf 792726454291169416) (lf 116560312827956) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630151028807) (lf 6913040483)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 7315529805) (lf 61030076801067)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 46734814781461) (lf 15906513073))) (node (node (node (lf 303109) (lf 3178761) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 11275477032) (lf 125905692565667) (lf 125905692565667)) (lf 175925887369248) (lf 8523604059)) (node (node (lf 1450129) (lf 3391797) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 139650460008506) (lf 102816082649251) (lf 102816082649251)) (lf 57729796874311) (lf 13134568226422340206660)) (node (node (lf 1261025489527685140) (lf 3490139) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3557187603) (lf 6376005711) (lf 59930565189677)) (node (node (lf 4228112411) (lf 1106053) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 972894631594852500) (lf 17114800375))) (node (node (node (lf 40134926082057) (lf 3391763) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003266595) (lf 15436226662) (lf 56628003266595) (lf 56628003266595)) (lf 945866985711370435) (lf 1144037465621479582)) (node (node (lf 10403111059) (lf 3375425) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 123159932829786) (lf 7315234853) (lf 7315234853)) (lf 119310502109321) (lf 61029808365607)) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1387141674136125476) (lf 16040714439) (lf 61030076833871)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 119311307448473) (lf 1153058410315055288))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 128653061865496) (lf 57727649128485) (lf 57727649128485)) (lf 117111747289283) (lf 123710025113761)) (node (node (lf 83418980732527781374738436) (lf 3342663) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 4228276247) (lf 696403) (lf 17114718383)) (node (node (lf 1008894837687255184) (lf 1187847) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 516155) (lf 12765570287405265141786) (lf 141304358953183)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 29140078338083) (lf 15301927012) (lf 29140078338083) (lf 29140078338083)) (lf 139650796044446) (lf 1008927827197264028)) (node (node (lf 1695879) (lf 3522857) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (lf 6912860231) (lf 7181492323)) (node (node (lf 2080579607) (lf 3473749) (lf 2080579607) (lf 2080579607)) (lf 3288719405) (lf 14832738507) (lf 13355938164155175485482)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 1531270608053633044) (lf 130857723101360))) (node (node (node (lf 1351813) (lf 3178765) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 12483436602) (lf 125906229469349) (lf 125906229469349)) (lf 5570601027) (lf 8523604047)) (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 125357748158536) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 13134568226422339960868)) (node (node (lf 101715094462613) (lf 3375457) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 7449731147) (lf 7315693613)) (node (node (lf 6375858207) (lf 1187973) (lf 6375858207) (lf 6375858207)) (lf 855787295844221082) (lf 5570617367) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 16644186232) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 53332689952801)) (node (node (lf 14161240211) (lf 3506497) (lf 14161240211) (lf 14161240211)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 936859236700815496) (lf 13208364209916567371814)) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (lf 1387141674136010772) (lf 53331750412361) (lf 69826438291535)) (node (node (lf 6509830175) (lf 15033475168) (lf 6509830175) (lf 6509830175)) (lf 499757) (lf 136904298930329) (lf 25502253116))) (node (node (node (lf 1417373) (lf 3211553) (lf 1417373) (lf 1417373)) (node (lf 10920940892388331929608) (lf 102265856147496) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125907840344261) (lf 141302345474257)) (node (node (lf 117108257235091) (lf 3457353) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 120410416439491) (lf 66527500754985)) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (lf 170428463464470) (lf 745555) (lf 140203773485263)) (node (node (lf 3422855203) (lf 10201653272) (lf 3422855203) (lf 3422855203)) (lf 516143) (lf 122610245001371) (lf 140204310388927)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 6510338139)) (node (node (lf 927837191354318982) (lf 3260715) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 109963645616186) (lf 58827831861283) (lf 58827831861283)) (lf 127007486189767) (lf 7181459491)) (node (node (lf 87421443301523) (lf 3408215) (lf 87421443301523) (lf 87421443301523)) (lf 11879702701) (lf 15906513101) (lf 131407411765419)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 11584834533905444192282) (lf 117112149942421) (lf 811091))) (node (node (node (lf 188423) (lf 3293453) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 14228267092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6644392003) (lf 140202833862875)) (node (node (lf 3422740499) (lf 3473719) (lf 3422740499) (lf 3422740499)) (node (lf 3288703019) (lf 139651399532616) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 15369535652)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 14027448523) (lf 15906726061)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 1548349) (lf 188022797254678) (lf 25233924200))) (node (node (node (lf 237585) (lf 3375385) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 98966247473176) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505183301) (lf 1585320401457250336)) (node (node (lf 46730922074131) (lf 3457347) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 128657893703776) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 135805726941383)) (node (node (lf 10404224882845128286226) (lf 3309933) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973625493) (lf 123709085573321) (lf 16040943847)) (node (node (lf 87046200935750735069642768) (lf 15436128358) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 1117015867454554264) (lf 25502253116))) (node (node (node (lf 253969) (lf 3195173) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (lf 8412634141899923931268) (lf 123709622460577)) (node (node (lf 99516339658901) (lf 3195211) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 6107586579) (lf 9372022478413690945710)) (node (node (lf 6644097059) (lf 12080701492) (lf 6644097059) (lf 6644097059)) (lf 8523341855) (lf 999920078253801626) (lf 1153061708850118846))))) (node (node (node (node (node (lf 155655) (lf 141304358969569) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 14227767303) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 123709890977949)) (node (node (lf 647199) (lf 3227943) (lf 647199) (lf 647199)) (node (lf 101716168319113) (lf 139649252048936) (lf 101716168319113) (lf 101716168319113)) (lf 4899528771) (lf 9445746397716005126304)) (node (node (lf 7822122132367603810436) (lf 3211601) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 5167996997) (lf 61030211084331)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 136351858458792) (lf 14698569875) (lf 17248936113))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 175926021685280) (lf 69825498701903)) (node (node (lf 663569) (lf 3244337) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 126456320278586) (lf 102815948431523) (lf 102815948431523)) (lf 1646665) (lf 59930430971973)) (node (node (lf 18143619768341) (lf 3359067) (lf 18143619768341) (lf 18143619768341)) (lf 434227) (lf 1695823) (lf 130857655943338)) (node (node (lf 4228128799) (lf 57349) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 990910679573217476) (lf 2023603))) (node (node (node (lf 1368199) (lf 3260687) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 15301640209) (lf 3154452519) (lf 3154452519)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 128657088397396) (lf 4094042157) (lf 4094042157)) (lf 119310502125705) (lf 61029942616103)) (node (node (lf 119309428007049) (lf 3506533) (lf 119309428007049) (lf 119309428007049)) (lf 33538661834773) (lf 14966972619) (lf 1067481769849749676)) (node (node (lf 12819095703) (lf 13422362629) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 136904298930389) (lf 141303956054201))) (node (node (node (lf 9887797121271134814212) (lf 3522841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 123155503644696) (lf 26940786663461) (lf 26940786663461)) (lf 112713432342723) (lf 123710025179345)) (node (node (lf 46732801155093) (lf 3342661) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 136354743648356) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 135255433986214)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 15101206729) (lf 16040911055)) (node (node (lf 725166411895472272) (lf 17046683653) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916332482716) (lf 1558297154224275530) (lf 210015244501054)))) (node (node (node (node (lf 548883) (lf 3162371) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 15033171975) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 123709890928797)) (node (node (lf 1695889) (lf 3424553) (lf 1695889) (lf 1695889)) (node (lf 828755251310133384) (lf 119858847760436) (lf 828755251310133384) (lf 828755251310133384)) (lf 6912811079) (lf 7181475939)) (node (node (lf 1677910035) (lf 3375445) (lf 1677910035) (lf 1677910035)) (lf 16040583343) (lf 7315497029) (lf 13355938164705535475786)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 186922681647172) (lf 17248690353))) (node (node (node (lf 565253) (lf 3211529) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 12080021521) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 6376087583)) (node (node (lf 1712273) (lf 3424565) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 116561655005256) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 13134568226422340206628)) (node (node (lf 1261021641035644936) (lf 3244383) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 483379) (lf 7449747535) (lf 7315742797)) (node (node (lf 6375596059) (lf 139269) (lf 6375596059) (lf 6375596059)) (lf 102816351084699) (lf 990909030104334484) (lf 16712130791))) (node (node (node (lf 79790579942186610048679940) (lf 3424531) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912532515) (lf 15704342545) (lf 6912532515) (lf 6912532515)) (lf 1613893) (lf 1144037465621381278)) (node (node (lf 12013723795) (lf 3408193) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 119311039013001) (lf 56631493189671)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1387141674136125460) (lf 16040845519) (lf 61030076833839)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 136903762026649) (lf 136905708208312))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (node (lf 10920688686960707141640) (lf 136349643374616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125907840311491) (lf 123709890961617)) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 120409073885339) (lf 3424627) (lf 120409073885339) (lf 120409073885339)) (lf 3422871575) (lf 6107603027) (lf 140203773485287)) (node (node (lf 1335331) (lf 1105937) (lf 1335331) (lf 1335331)) (lf 4228341807) (lf 122610379350219) (lf 141304358953151)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 15435874311) (lf 55528894275619) (lf 55528894275619)) (lf 139650795946142) (lf 995415378645057692)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (node (lf 58827026571307) (lf 128654940913716) (lf 58827026571307) (lf 58827026571307)) (lf 98531217785703672605851654) (lf 6913024067)) (node (node (lf 204823) (lf 3490133) (lf 204823) (lf 204823)) (lf 3288719401) (lf 15906480331) (lf 131407546245323)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 186922681532436) (lf 1153052362329948336))) (node (node (node (lf 1613957) (lf 3195149) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 6644342851) (lf 8523603999)) (node (node (lf 3422724115) (lf 3359031) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 126457259802696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532526851584983048) (lf 130307497435301)) (node (node (lf 119307817394327) (lf 3408225) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 86441664369572614550798358) (lf 10200743941) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 855787295844155546) (lf 6375923735) (lf 25233924200))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 17046683665) (lf 127004935774371) (lf 127004935774371)) (lf 55530505150531) (lf 193520556818512)) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 972888033719779464) (lf 13208337187768711561254)) (node (node (lf 50031738724379) (lf 3359083) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 2214830105) (lf 15301640197) (lf 2214830105) (lf 2214830105)) (lf 499741) (lf 136903761928345) (lf 3113020))) (node (node (node (lf 1679517) (lf 3244321) (lf 1679517) (lf 1679517)) (node (lf 10920940892388331913224) (lf 109962437656616) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125908377215173) (lf 123709890896033)) (node (node (lf 99516339626131) (lf 3490121) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 129206509461699) (lf 57731273269289)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 170427658059798) (lf 680003) (lf 140203773485231)) (node (node (lf 6644080675) (lf 11274616839) (lf 6644080675) (lf 6644080675)) (lf 516127) (lf 120410684874907) (lf 140204310257855)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 16643981319) (lf 55528894341157) (lf 55528894341157)) (lf 4228259873) (lf 69825498701915)) (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 116560715481146) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 1876069)) (node (node (lf 83573018345606) (lf 3424599) (lf 83573018345606) (lf 83573018345606)) (lf 11879702697) (lf 14832738501) (lf 130857723322570)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 121510599237829) (lf 811059))) (node (node (node (lf 319495) (lf 3326221) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 97322144410151951708749891) (lf 123710025195679)) (node (node (lf 5570224147) (lf 3506487) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 119860995244116) (lf 3020251173) (lf 3020251173)) (lf 119310502125765) (lf 129757741613220)) (node (node (lf 119307280490633) (lf 3375461) (lf 119307280490633) (lf 119307280490633)) (lf 12550824099) (lf 14027448519) (lf 130307900350669)) (node (node (lf 14966595743) (lf 12080021509) (lf 14966595743) (lf 14966595743)) (lf 4094124085) (lf 188021991850006) (lf 25233924200))) (node (node (node (lf 368657) (lf 3408153) (lf 368657) (lf 368657)) (node (lf 1035920284480454790) (lf 102264782405656) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 55531042054213) (lf 193520556703776)) (node (node (lf 46731190509587) (lf 3490115) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 136354475212896) (lf 15906250925) (lf 15906250925)) (lf 58829979623499) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3342701) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996881045) (lf 14027448521) (lf 17114718443)) (node (node (lf 88521357631641) (lf 15704342533) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665309) (lf 1117012018828214424) (lf 2089087))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 125355600674856) (lf 101716705222823) (lf 101716705222823)) (lf 8412670170696942895236) (lf 141302345441441)) (node (node (lf 117108525703317) (lf 3244363) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 1053955576194228418) (lf 66527500509225)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (lf 136901614280873) (lf 14698586323) (lf 17248936173)) (node (node (lf 3422904355) (lf 12482723847) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 990912328639266970) (lf 1153061708849987774))))) (node (node (node (node (node (lf 286727) (lf 17249067233) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 14228185172) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 121510733455565)) (node (node (lf 9961593105864873607174) (lf 3309863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 102266661453876) (lf 101716705222793) (lf 101716705222793)) (lf 56629748359235) (lf 9445746397715736690848)) (node (node (lf 7822230218758660702340) (lf 3244369) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 7315497035) (lf 59930565173323)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 136351858458776) (lf 981901281160872082) (lf 17248919761))) (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 10201735192) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969645944864) (lf 69825498701855)) (node (node (lf 1187977) (lf 3309873) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 128655343566906) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453701) (lf 59930430971941)) (node (node (lf 18143619768329) (lf 3391835) (lf 18143619768329) (lf 18143619768329)) (lf 3959857203) (lf 5436465227) (lf 1941613)) (node (node (lf 6375612447) (lf 1105925) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 8117540287063797563540) (lf 1728691))) (node (node (node (lf 1630343) (lf 3293455) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 15302008932) (lf 56628003282983) (lf 56628003282983)) (lf 14161600707) (lf 1144037465621479630)) (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 57731273252903)) (node (node (lf 6789122479188201341064) (lf 3539301) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140480991253) (lf 16040714443) (lf 1957999)) (node (node (lf 14966579351) (lf 13422862408) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 123709622493337) (lf 140754200477912))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 125354526933016) (lf 57727649128487) (lf 57727649128487)) (lf 117111478853827) (lf 123710025179297)) (node (node (lf 46732801187861) (lf 3162439) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 12175328519692063703115) (lf 1108016365720617126)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 8265082710607389065360) (lf 16040911023)) (node (node (lf 1008894837821505680) (lf 17046741118) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103915929829532) (lf 1558297154224275482) (lf 1720444884026638398)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 15033491552) (lf 29139809902627) (lf 29139809902627)) (lf 105015844126878) (lf 1008927827197329612)) (node (node (lf 1302663) (lf 3457321) (lf 1302663) (lf 1302663)) (node (lf 828759099802173576) (lf 123157382692916) (lf 828759099802173576) (lf 828759099802173576)) (lf 5302181955) (lf 6778806339)) (node (node (lf 1677910035) (lf 3391829) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 14027432139) (lf 13355938164705535475754)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 186922681647124) (lf 140753462198480))) (node (node (node (lf 1122437) (lf 3227913) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 119860189937736) (lf 129205167055019) (lf 129205167055019)) (lf 44535120437257) (lf 13134550210374361710628)) (node (node (lf 1261025489527685128) (lf 3318163) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 417827) (lf 5302214727) (lf 7315742765)) (node (node (lf 4228112407) (lf 1187845) (lf 4228112407) (lf 4228112407)) (lf 7010609527555859234970) (lf 990910679573102740) (lf 17114783975))) (node (node (node (lf 79791760533807327459983364) (lf 3490067) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912598055) (lf 15704662122) (lf 6912598055) (lf 6912598055)) (lf 46734143692867) (lf 1144036915530023070)) (node (node (lf 14161207443) (lf 3440961) (lf 14161207443) (lf 14161207443)) (node (lf 90673421238059478307651620) (lf 126458467762266) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 972891882211819716) (lf 61029808136231)) (node (node (lf 7969822190145161576584) (lf 3457383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1387137825643986964) (lf 8781650092566125297862) (lf 69826438324303)) (node (node (lf 2214846489) (lf 14630821978) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 136904298930377) (lf 140754200232120))) (node (node (node (lf 1417349) (lf 3522847) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331929636) (lf 139648178307096) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 125908377182403) (lf 141302345474265)) (node (node (lf 83418980840616371656237060) (lf 3408201) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449485359) (lf 136355146301546) (lf 7449485359) (lf 7449485359)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 102815008776339) (lf 3473779) (lf 102815008776339) (lf 102815008776339)) (lf 4228177943) (lf 5704933443) (lf 131407411994831)) (node (node (lf 2617548835) (lf 1187975) (lf 2617548835) (lf 2617548835)) (lf 4228341791) (lf 122610379350171) (lf 141304358756543)))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 15436144742) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 1008927826794610844)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 6913024035)) (node (node (lf 188435) (lf 3539285) (lf 188435) (lf 188435)) (lf 3288703017) (lf 14027432133) (lf 131407546245291)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 119311307530437) (lf 140753461969072))) (node (node (node (lf 1105927) (lf 3244301) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 13422960712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 5033746499) (lf 105785658228184424664121374)) (node (node (lf 5570207763) (lf 3408183) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 128656283091016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077023240) (lf 15839568068)) (node (node (lf 119309428007063) (lf 3440993) (lf 119309428007063) (lf 119309428007063)) (lf 12550840499) (lf 7449731143) (lf 15906726117)) (node (node (lf 10805829787) (lf 10201636888) (lf 10805829787) (lf 10805829787)) (lf 846779546229620890) (lf 188022797254726) (lf 25233924200))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338443943) (lf 17046839422) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 193520556818464)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 125359358771296) (lf 15906218155) (lf 15906218155)) (lf 972891882211819656) (lf 13208364209916567142438)) (node (node (lf 50031738740763) (lf 3391851) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 12396576851988690042896) (lf 13503516619794991923246)) (node (node (lf 6509830173) (lf 15301910628) (lf 6509830173) (lf 6509830173)) (lf 4094074925) (lf 1117015867454554312) (lf 25502253116))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 125908377247941) (lf 141302345474209)) (node (node (lf 117108525670547) (lf 3539273) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (lf 170428463366166) (lf 679955) (lf 140203773452495)) (node (node (lf 2886000675) (lf 11275395112) (lf 2886000675) (lf 2886000675)) (lf 1040447) (lf 999920078253867210) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 16644104312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4094042145) (lf 6510338127)) (node (node (lf 139273) (lf 3440941) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 119859250413626) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 927851487757353094) (lf 57731139264549)) (node (node (lf 86871620378758) (lf 3473751) (lf 86871620378758) (lf 86871620378758)) (lf 11879686313) (lf 15906480325) (lf 130857723322538)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 121510599237781) (lf 679987))) (node (node (node (lf 581639) (lf 3162383) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 13356277955) (lf 140202833862863)) (node (node (lf 3422773267) (lf 3522871) (lf 3422773267) (lf 3422773267)) (node (lf 4094009387) (lf 123159530176596) (lf 4094009387) (lf 4094009387)) (lf 110514274869385) (lf 129757741613220)) (node (node (lf 119309428007061) (lf 3391845) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 14966989007) (lf 130307900350637)) (node (node (lf 10671579287) (lf 12080685108) (lf 10671579287) (lf 10671579287)) (lf 4094124077) (lf 188022797156374) (lf 141303956299993))) (node (node (node (lf 630801) (lf 3424537) (lf 630801) (lf 630801)) (node (lf 1035923583082487942) (lf 109961363914776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 55531042086981) (lf 123710025212121)) (node (node (lf 46732801122323) (lf 3178821) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 139653010145376) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 135255904018630)) (node (node (lf 10404369013426501156891) (lf 3162479) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846777897163571364) (lf 15101206735) (lf 16040943823)) (node (node (lf 123705863954589) (lf 15704563818) (lf 123705863954589) (lf 123705863954589)) (lf 851282596235411612) (lf 1117015867454455960) (lf 69826438225983))) (node (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 126455112319016) (lf 97318121824393) (lf 97318121824393)) (lf 8412670172895966150788) (lf 9445746397716005191888)) (node (node (lf 117110136316053) (lf 3260747) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 1946378261) (lf 3473785) (lf 1946378261) (lf 1946378261)) (lf 136901614280857) (lf 14295916739) (lf 16040960209)) (node (node (lf 11208532131) (lf 12483354682) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 999919527894007962) (lf 1153061708313116862))))) (node (node (node (node (node (lf 548871) (lf 17249018081) (lf 548871) (lf 548871)) (node (lf 12013887651) (lf 14630469639) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 121510733455517)) (node (node (lf 1302673) (lf 3375401) (lf 1302673) (lf 1302673)) (node (lf 828759099802173604) (lf 109963242962996) (lf 828759099802173604) (lf 828759099802173604)) (lf 5302198343) (lf 9445746396616225063072)) (node (node (lf 7822230220957683957892) (lf 3260753) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 5436448837) (lf 59930565173291)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 136351858360472) (lf 1744981) (lf 17248919729))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 175926021586976) (lf 6376087631)) (node (node (lf 1319057) (lf 3375413) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 136351925076026) (lf 129205167038635) (lf 129205167038635)) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 10330320810210796666888) (lf 3440987) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3557187619) (lf 5436465223) (lf 7315742821)) (node (node (lf 2080595991) (lf 1089543) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 990910679573217428) (lf 16510501042))) (node (node (node (lf 1122313) (lf 3326223) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 15435874321) (lf 6912548903) (lf 6912548903)) (lf 14161633475) (lf 1008928926708908190)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 4094009381) (lf 139652204838996) (lf 4094009381) (lf 4094009381)) (lf 114912455598217) (lf 61029808365639)) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 14966972615) (lf 69826438324327)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 136903762026697) (lf 140754200477880))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 126454038577176) (lf 26940786647049) (lf 26940786647049)) (lf 125907571876035) (lf 141302345490641)) (node (node (lf 83417800140907063963435012) (lf 3227975) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 128658296356966) (lf 3288719403) (lf 3288719403)) (lf 120410416455883) (lf 1108016365720617126)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 4228276263) (lf 1728595) (lf 17114718415)) (node (node (lf 1008894837821472912) (lf 139271) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1564735) (lf 1558295504352788506) (lf 1720444884026638398)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 15301640199) (lf 55528088969251) (lf 55528088969251)) (lf 139650796044462) (lf 1008927827197329564)) (node (node (lf 1433735) (lf 3506473) (lf 1433735) (lf 1433735)) (node (lf 828759099802157192) (lf 125356405981236) (lf 828759099802157192) (lf 828759099802157192)) (lf 6912794691) (lf 6778806307)) (node (node (lf 2080579607) (lf 3424597) (lf 2080579607) (lf 2080579607)) (lf 1450033) (lf 13758980293) (lf 13355929156955920744490)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 94902964506261946789871642) (lf 1531270608053633044) (lf 140753462198448))) (node (node (node (lf 1220741) (lf 3260681) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 12482723857) (lf 125905692598437) (lf 125905692598437)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 123158724870216) (lf 129205167022243) (lf 129205167022243)) (lf 12101532530700077023300) (lf 13134568224772871192612)) (node (node (lf 1261025489527668744) (lf 3342687) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 417811) (lf 6375989323) (lf 7315693645)) (node (node (lf 6375596055) (lf 1089553) (lf 6375596055) (lf 6375596055)) (lf 855787295844221098) (lf 6376022039) (lf 139654621749478))) (node (node (node (lf 79791760605864921497911300) (lf 3522835) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 16643981329) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55530236715075) (lf 1843297)) (node (node (lf 12013756563) (lf 3473729) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 7969930299079227113608) (lf 13208364209916567371846)) (node (node (lf 7969822190145161560200) (lf 3506535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464594523139899412) (lf 1712209) (lf 69826438324271)) (node (node (lf 53328528793625) (lf 15033171973) (lf 53328528793625) (lf 53328528793625)) (lf 499765) (lf 123709622395033) (lf 3113068))) (node (node (node (lf 1679493) (lf 3178785) (lf 1679493) (lf 1679493)) (node (lf 10920940888539839889416) (lf 98967321215016) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 117111747322053) (lf 123709890961569)) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 139653681234026) (lf 3154468903) (lf 3154468903)) (lf 129207314784459) (lf 66527500755017)) (node (node (lf 120407194820755) (lf 3506547) (lf 120407194820755) (lf 120407194820755)) (lf 170428463464486) (lf 5704933395) (lf 131407411994799)) (node (node (lf 2885984291) (lf 10200743943) (lf 2885984291) (lf 2885984291)) (lf 8523341883) (lf 121510733373595) (lf 140204310388959)))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 1826911)) (node (node (lf 1695919) (lf 3244331) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 139650057355316) (lf 58827831894059) (lf 58827831894059)) (lf 127007083520195) (lf 7181459523)) (node (node (lf 253975) (lf 3359063) (lf 253975) (lf 253975)) (lf 11215841098488869093392) (lf 14832771277) (lf 130307900137643)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 11584825526706189451290) (lf 119311307530389) (lf 140753327751344))) (node (node (node (lf 73735) (lf 3260685) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 14227767313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 136352864600136) (lf 1417261) (lf 1417261)) (lf 12101532530700077006856) (lf 15839568036)) (node (node (lf 119307817394325) (lf 3490145) (lf 119307817394325) (lf 119307817394325)) (lf 12148170915) (lf 7449862223) (lf 15906726093)) (node (node (lf 10805829783) (lf 11274616837) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 1540282755110715414) (lf 3080313))) (node (node (node (lf 7379454313395251101828) (lf 3277077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 92369177608216) (lf 127005338427555) (lf 127005338427555)) (lf 46734412161093) (lf 1585320401457250336)) (node (node (lf 29138736029715) (lf 3391811) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 126458870415456) (lf 11879686309) (lf 11879686309)) (lf 972891882211803272) (lf 13208364209366475784230)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (lf 103916265447573) (lf 12396644407632502292496) (lf 13503584176538449985582)) (node (node (lf 6509830169) (lf 15435874309) (lf 6509830169) (lf 6509830169)) (lf 4094074909) (lf 1008925627771322520) (lf 25502253116))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 7822338331541218279556) (lf 141302345441489)) (node (node (lf 117110136283283) (lf 3162443) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (lf 1396149972701069334) (lf 6107586627) (lf 140203773452463)) (node (node (lf 3422871587) (lf 12080021511) (lf 3422871587) (lf 3422871587)) (lf 8523341871) (lf 999920078253867162) (lf 1153061708850118878)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 17046683655) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 8523620447)) (node (node (lf 270353) (lf 3178801) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (lf 1035941177416278150) (lf 59930162520133)) (node (node (lf 86871553228934) (lf 3490135) (lf 86871553228934) (lf 86871553228934)) (lf 797232803100295312) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 119311307415701) (lf 203416228479026))) (node (node (node (lf 1122439) (lf 3211535) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 15033171985) (lf 2751782947) (lf 2751782947)) (lf 13624713411) (lf 140202833862815)) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7315234859) (lf 125358553464916) (lf 7315234859) (lf 7315234859)) (lf 119311039013063) (lf 1892455)) (node (node (lf 101715631349897) (lf 3424613) (lf 101715631349897) (lf 101715631349897)) (lf 837768498751226002) (lf 16040730831) (lf 15906676941)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 499771) (lf 1540282755110715414) (lf 141303956299961))) (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 1035923583015338118) (lf 116558433779736) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 97926090784102505085681668) (lf 123710025212113)) (node (node (lf 29139004497941) (lf 3195205) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 135255904018598)) (node (node (lf 10404369013426366930962) (lf 3244399) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 846777897163571348) (lf 14027432137) (lf 16040943791)) (node (node (lf 123705863954585) (lf 16643981317) (lf 123705863954585) (lf 123705863954585)) (lf 103916332548268) (lf 1794139) (lf 210015244632158))) (node (node (node (lf 647175) (lf 3162407) (lf 647175) (lf 647175)) (node (lf 101716168335497) (lf 128654135607336) (lf 101716168335497) (lf 101716168335497)) (lf 8412670172896167501956) (lf 8302034753247350751392)) (node (node (lf 117110136348821) (lf 3342667) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 1679437) (lf 61030211084387)) (node (node (lf 4093878299) (lf 3506553) (lf 4093878299) (lf 4093878299)) (lf 136901614182553) (lf 14295916691) (lf 16040960177)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 123709890978005) (lf 1148553160883421374))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc4bb881d121a262460589c701fa052c0a4884700ae2be42d485a70a36064c03b822d06ca26de1dc87d2908f2fa408989b302122e0c3db8977103a24344ba8827132a302c4e380fd029601444db884713ae32546484be99706044c4d9802b004a0de44db8c99108e1edc4eb897512ee25f4413881d1042265448688f1192a302c4e385c917d132665c1811313660de44db802b004a211c3db89d712ea25dc4be8827103a20844ca890d11e2302c4e380fd192a32445f4c9c30df612cc5f48c97890208f43724c958e8a1d844f18c9387ea1f82648cc9113a61bdc5f4823d0dbd32464d2802308e61b7435c85a9092e08ac2bf8020991f0df43e44c8d86fa1f1a645c827122e16d2606c7cf17df2f044c34b8393be30345c189bb022626cc014802717de0c8c1a688af1046244c64587cc97df00a4013837f136e0c8c1a688af1046244c64587c50f561ea44eb89e3048e0fd45f74c8b8b96311a62bc75b16bd30364ef8c57181932264c687ce990f209c4ca8c4298af2e0c4dd8029004e0c8c1a688a7104e265462b8c858c3e320e1fa87e29903187c6218c7f974616d263ec97b123531ee59b85b4988b265c48b4b83822626cc1be8b830f8e1f343d489e307ea31ea5c1cc57022626cc1be83f518f61f2c5c189c71816242c4138995188931ee2e585d1138e273c6058b2918852e0e3d189ad004603f45c1835f18f30b741b04c77970a24ea63ac9d7176e274a639c2310d6d31c624586ce98df15ec3d34c6d8052009c5edc32317b531ae1188c698e6a1ada618c52918612fae35d85a106c5211e1238bea9037021440d884698cf0f141c94c658ae218642f24c63921a262c4994c618ea21f7a62fc173076d317639f8076912320944484c5b8e6a1e42445c97b1115316662787d298af20044f14c5597a22e025dbc02b00522eda629c4730d69314639f8796989f2c044554c4d9602243a625c6890d9d312634486d2988f302c4e34c458fc6201c30f89ce9887187c3f14c418eea1fda61fcbc1126130f618380989877243c32d8c39903e24d261bc9130fa6208c4c84b299652265261ac8a9119530ce2c889c6986314ac3ef48a9931622a2617c6ef0f7130b64c5893c98572c544434c2992fe218649c886097432e843f04c1b98361ed2613c4730d7130963a386d698471824610c46f0b45307e45989971191307640f897890cb260c4324c1b92f225ec4664c19838e104a60bc7e30a6e1f8260ac335076120fe042815b107e219e4c2886698271edc5e187e2982316d429a87de981f209c4ca87e2981b201c4e74c0b8056009c6024c098aba1e4a603c47500ed30162b4858e98070efc3e9488d90422232600c79f114e265c4b34bff89ea17f25fec4690b452fee412891497f31d843fc4bf78fa62fd64bb8bf3931626225f8c81d13121f4a5cbc02b004e2e5a5f7c029004e0c8c1a6836f17db2c544534beb8de22fa60148025172a09ba5dacbb511192f9e1b78be5975e22ca5f1c7450dbd2f7e2bd8bde97c313dc2fe4bdf8bfe17da5eec83f0ea60212458c82511612f6e1a68bd991522f5e40e8bd592ee1eda5e9c82312252f462c78941928225944884bcf869a2f364898bcb927222ba5e4c98b12192f1e1bd87ca978b2d044564bc392ea2f064cb8994977f2e144ba4bbd8d5a2eee5ac87b8977312243674bb78d121ab25dac96512f92ece3f08bb1932a2ebe4138bad92ea1eda441c973110522fe41388be975700a4013834c972b2e544464ba988e6135a479c82311e52e9e2e387c4974b12442da85370d9d2e8e48d8ba192f6266a473c97311cd2e7e348879e973b122c2594b9b8ae2189c5ccc4910b692e5e2b5858e972b20845c9c97d0f712e463b08794971f1ee45abcb5711512e362b589c69717201c3e24b8989221a443a486ce913321ac4b08898970f0c941e28348970b265c4a34b838f461e842d385a906be066428d80769703116c3564b7f8d121aaa5bec1990c22144428f872096f71ea440185d10f912de62b5879e96ef0c8c4ca899b104e207c45388c9116e0d2c211812306e12dd6173829a96e71ae435b851d0e8201da5b8c6b90d6e147423b4b618a922d825b7c7770a9202625b6c2af0e452dae3ac872296d31eac3d34b678d161c9c3854b658d161c9c586870b16c7261c4a9c99712a52d86185809896bf1ea440087f696bb044c53143a18f4a0e842fb4b5b853e0eca5acc93d16af262c4bb4b55822e04545a64b5386de1b445a8c8b9169f25944a64b4d84960934583cb0700192d2e06a858c9693032c3d34b4783320ec25a2c3b1038e17da5a1c1730bed2d064108940967f044c1b84b3d88b6162a59dc24706dd2ce62dc858d166f2ca448b4b358a3e1c6a599c3b10f461fe2598c81d11520d2a597c7ad0f4d2cb6407800c96572074486858c9653209c4854b1b801a086c58d4b2786760cf40104b258e3a1c8c170851300ed2c8e41f883380c620444194b219016003258fc4f70e412c760068b1b80c6202c4c1883096330dbc58bc975162b265c4594b13907a260c4804b1189ea19042fa4b0f87fe1f82586c3cf0fa12c2e22d8aae961313c42244b07810a203c4c2883e960b20fc0424b038f9e2c0640f898c95ff259c4cb897495fb10fc38d4afb84a61b8a57cc7a50afa15fc07e802115ef088c1b04af581fa16a2579c2310d71) (ReplayFast.packedGroup 6 0x2f4c2c5465d8c2e022c0438da314aa192c32e88231ad1368e03480650c2a18e43094c8b8902322a6d0c0671362080411a4d9f923e24e445d4d9d9a460dbc4b4898b1169366e1918967904e259c3cf4d999232262c4b44d978ad2122c6c5c45b0b6a2cdc2c54d659a16289268fcd6512e930e63db8c951ac12fee0eb87b70caa2ce661c8978904701a403288230cc21852411ca39014a2ce40538823029a28943e485690c2e1e8c6858917104e242c4c38d61136e362a411cb391472185c05380a51b3219844118a2d1a3e28940a3837f01aa28a419187c50f561ea45248a55048e0fd41b788bd17f6358263dcc7b1ac1347e4118d971459208e2b4837d06f6289451481130b72247c41188bb0f8a1eac3d48a4914aa091c68f4d9980d2019430a4d978ad236360718d8c967301a40328b390c2936562b48d949673042451c85690c2e2ce45288d958b722ebe5d78916967328e430b86611b2a28b408485691b2e28940718b389b2f28b40848a390ad2029c052808713da047c191801b01820324065814f06fe28a46cb88bb1046247c2dc4d978112019c1b98371048e0f9c1fa83e91492295451887ab0ff20edc3b582b29b2b029c052808713da36546cb8a51023a0df40a74d97821215a405580a7014a021c4f685b9122e209c48589750b16112c08e814f06f21ee451486fb09ae28d26cac10901aa15a459c4d93988a25d26c8cd0b1b1f247c08983e90656208c45d83709b1b361c6b04d8b81aa038c1af8a2c9b1315a46854af995f2247a6c3cd65121536066c0834a9b0b1d143c84d838ad2162a6c0cc45114d35964138d649aff246c40f8d7d933632126b2c9171a17044c2dc4bd797ae293406a8d0b1aca28926bdc6f517762e026b2c68b0e4e359451c85cb0b92294451a86f51abd35963e7898d103e243c6b04d0b81aa1a6c05580a900d2019c6b287431ada294468587969af30dec3e34d0b949a1a2c5eb8d0b148202ac054879110021d1452a81d70c3e1f7c6bbc995104e35d649886549ae72c0c49f4d71839e19626b7cc71149135b667a87b69a5320746944d6b8dd22bfe3cf8aff0f7135a65288d678f6e25d44138995190535963938a4c9ac713ec2fe4d618ad216326afcbbb0d55234e4d08423104b20944694d5789f617ea6a8c7470d9d350630f87de9a5b15a46ad858c9a1717342e18a35147215a422d8bd10d5d2f5e526820b1a16207442d88b517ae29446968d51145208645168d41066a0d841ae80d507721c9c6af8d571449357e2e585d3147228d42b4845b0b1e356e62687d69a831a2c1058d51145208645168a311a8203546ad8a250b96174c51c8a350ad2116c2c7890b1abb209c4b38d229ab728a45188d4101aa355e0898d569a83082c05380a506c20c841f48371021205146a08a249ab30fa41958b3e9a5b2f5c6968a509aaf04ac094804903ae28d42e68a409aab0cac1b84d53848e1b426a8c0a9014a0a3a580cb01127d2f5e5eb8d0a9a9f1ba43d94d4d8e8e1b426a5c6f70f7135266848a4c88b311643544d47889e120c2594d458ae620326a1c1130255350619081131a7f0fa41b84d3d889616aa69dc7270fa134e612386d29a6f15b42b78b1c9a6b0cdc19c80209a6704b4698c8b3132e2162697c7270d5134b63e1869b198702a46614d2b93d226b404d80d901c22c72694c9890f9d349e3d487a69a4b0ee43e84d2386561e7a690c36f174222da68fc3f506e9129e2dd84a702552cb60e980df025122060068881101f26144074811902211545964d1d83aa2c8e59180849a3712042dd4d19822616ea68bc0ab015201a403387610e861e4268ac2c7058210a2689c11306e5344619183709a1f1c9c5864d0b9a162932686c7471925342e4c48d098e4e1f3a683c37b051d34163dc8975104e251c6384d0381be0d2a602c0e3180934060eb865899ff122c3694cfd8776108a418c83100c533ee1e78cf699f324642dd4cf799c61f4a67acb0312f133ce2b48cf181c61632677c6f508b61aa2676c80514a933ae5e886a899d328d4590c6ef17222922406c80d1641339e24585b499cb25fc5e9858c99c72634670c81f12f21eda66fc3cf0fa53376071834a9283116c35489410b1523de0428755108a24b44b143e1930623da1efc3e100e20f7a66dc57b0bed33663e98cd7930e209c4ca8b0e98a315846284cd58a32145435a4cd38eca334612b86de999f147c3a14ccd8a3611da665c6f30dda158c5584cc98a3611f2663c7650f2933163b08a489987019c03480ab0e861e5a660cab90df22b9265fc0310066271437c8cbd8d72275265dccb915661be453e4cb98dd61bb45394cb78b9e1a1265ac4990db932ce1f484229963185c6414caf88ce1ae2656c79719570bfc3c64ca997ae2432653c9770f6523c64b288f090432e0c4108c6d1375328e39286b497d3271c6488c0a973b186432a484788e616b2410c84717d22e0c08989b3134a008c3db897512ee25f4413881d104222cc4ca890d11e2302c4e380fd0b8a17244e789c3173a275c65187a50afe15f41b08021190a07f44f18ca58ec21b7a651c7a706420cd44df8c9d13c61d84650c6df07d2327e11e836e993b0ffc6214c9b93b61c9c4e94b9d805600943778b9c99330bb42134c95979225da648c91315f31ed4411897e908f2fa45c18113136604244d689a50046)) (q (ReplayFast.packedGroup 6 0x17dc2fc844709f53666344868b15cd348e6918d991a1520f64c1883c978b2f141a44e6b887e13ea734cad10b8e2ab263bc6cf18ee1aa2732c79f1b3216d2728c02f006616aa70dc7b312ee262c4c48e190f9d2c0e15e8a49160629124aec98312b92c0e5288e191ad9246e1928348916f0e9c0ba466d8212051451242bd99d20af42ff8a410cda292432e891b0b96171c5128a351ca202ac05487a910022d7c3fd87c70f2e0f9c3928b03116e252c6b786f314520dec516899586462cfa48dc91b14aa24f63d488010f89246e32e8ce90cda0af42ff8a41127a29247138a35091602ac05480a7014a187c73287910e8a35044cd89950d6a25ec4cb85a1123624c42de86550212075c70d4e658e4a1cd452687471a9330346a0493d948a24f452486891c4e28d42458e650d9e25244a5898b12f626244cd8d4114aa2d7c3ad8d489ccf1c943e7493d94921bac49e4e658e8a2d7c52a80ab01521e443928e638f9e39864c38e5f932e26546424947847a1b4a49ece271469243605580a50902122c49e42bd8cda197405580a700ca01a451c8615100e1a142e885cd144a28d452485690916251c52280ab01521e5c3ca87250e6a1d145268691057a262c48c8d18857b24344c4895512d2162c2c687d70e1a1e7c22b844d03f60af46954947815602a4344845b0dd6162c4858997128e1b3c3a287949cbb265c48b85ba9a6b26c44f68d349cb71d6436e4e59815602a43ac8c5a9caf171c5d44e55989a162a487c97b121d388e3b587f68cdb19b43d5806500d21f1440388011482185452a861f1caa26644ca898b132e26244988cdf145a37cc7114e55900e2904729c8011c83321452a466d80ca01a4720866d148218542e58a251002394652a8e4f8c3e39360eb8655126f24dc49c899f190524fe4bd893e9c8302ac0548e410f2a1d143b08a550f9e392e4c38e49932e26546494e47923e24e44cf87de90bb25ec42e4e379c6e2672722c3f51c870c8c71d8cde91df25ec4774e41815602a439287969c7f060c32a4e3d8d221d1c6a94e3b931a36a41b848bd91aa22f271cc3f5176538de5a786ce9c6b00740648d629c67021c0328e31819e05d2717c7450e3938b64d889ed1a6a1e9a6fac7611be938ae2da86cf1c532d3c48e4e27815602944f6808b09aa135c23284a09c4b0cfc3d34e239b622892710c7ab0f89387e6d387de9c3b1f3c4c6897b123616d270dc1471449386605580a90e4a1c9c3c887591499385e12986de9c2b1d143f04dd5866a1e9a674c65d015633a4053806500d218443428ced147a18a43ed8571190626644c589250bca05446ea4e13900e29425d4c0ab014a2ea2708c4810b692f2e3d98c950b15244e4898bcb069537ee225858a99d337ec032806919d229442e186129c1f044c68583f51c1b367c1b84e0b8036007c2c24ce980ca01a467486129c131a2c3554e0786da1b52702c37116aa0dba420c841010933a651e8ce90c5229546fd866d0b8234126b7c7450ec237846b74d05946a02ac0548d050f29380e67a87b29c03044c6ffc48b0b7534163a287611bc229243778d049b9b2fd43d94ce99bf619b46748dcd14a937f64cd897b1236342a674cdfb0cda02ac054806500d237f430985c119d137f66fd8a3d0ae2019403487b912ea265c48b86130b8a35926fdc06500d218426fac7ad0fed12a62da87bb0952194a593c5710c32342a413c1d70caa2ce43dd481f927224da40ec06900ca20744028610903b201441387eb07ce19744f6806900ca26c452086150af61e9c1908b27066a0e9c51685fd079e10fc3e98989131a207440f88cb12ee22ac211834b03ae035451285a90b9634e63db8a5097d700740b98d62927b133c51a4827900237d432e80a9014a02244f6806900ca26c452888050c2218542bd8beb0eb61ffc3d187ad075e0ec452482af0bde05cc010825f0e361edc392873512ea25dc5228827103a1ba43448947127a1aac354820b08960a242248a29090234e25f5cbeb075e0cd467d8a2c97d7293404480670566081c0ff87b712ee20744c487cf19be1c943938a2d17d629125b1cb630e1937e63d284f7163e0eac2fe4df788da1ad26fac801077233dc5284df3814e02941be85cb1ba137c62b88d0a9bdb075c6858de79bd219526efc7250d6d374e1e287d28cbb377c04580870cba19843f688010c8e29442f687b712ee20744c48dd28cbb19746ef86171bce37b45284def8e4a33d26f6c0ab01521e5c6f5c7251ad9379e3d48de70ec229243e285cb0b8e170c5128a351482044c0eb848b0caa16f46f4cc45126137964a387271bc9379e05580a90f29379641389870f9d378e526875b0f2537863b0875b14921a445264ddf8cba022c043864b0bfe19326e6c0ab015237326eec6891a71376e1e78dce9bb31f4c10c8dd7932622c41a44dd594aa022404384131906265441389871ba71f4c1dc83cf077e28b460a8a309ba303f40a74dcf97de1f4a6e6c7970f2a1c943a28dcb8f9e37265f787de9b8f19543e98dc597e624ca6e1c6910d9d370619183489b6f03546db4dbf911624d26dec0f706c536ee20c86549b730e0c07e83869b6f112c2d44db584322dfa6d9cbb107ea1f926d8c1d70ca936be071834c9b5b1a246a94dab933636a64bd88b69b4f266c6d2c97b1295368e10c8349178a2e026b4c99f1047) (ReplayFast.packedGroup 6 0x24b64dc892c925327044944925939a24924c2c7ab15f502664d88098924726c4491491f935e247a01fc02d007d00d64d38034918f008c463498380623b5202bc02d00ad014e016805280ab00b402a404d813a0132025c09d0095013e04e804e809b00dc026404b806e012a027c037009d02664d480988033006404c4017802e026200ac01501310086502802092f728340104973943a00824b8ca21004125be50c802092db2804010496b93f200824b2c9f10041258650a802092732844010492d93ea0082494c9fd004124965048020924727b4010491f93d60082047c08f004102360468020808b011401040438086008201fc03f004100d601a8020918f2694010409181220082020c0410041018e4638062801b231c0064085925a021240bc92d102d20de4b088369033258440c481592c22052483c961120d23f64b088fc905f2584417481392e6204a43dc97310f521564b98854905b25cc41648f9930a23e244ac985112921e64c2887890a7261442948939306224a43fc98310fd213e4bd884e908b25ec42248db93163a02425c98b109502fe4c580be91b3262c49248c19316230246ac997124506ce46a81b29087235442148c591aa2312431c8d510c5212649c8848907724e441d48d7927224a244ec939123d10ee4b2843a8f3f25c43cf486d92de1e7a427c96b0f3d21364b6879e8877236421d484b91ae10ea424c8db08750b3644e82cc836721b40d940bf909202fa422c84b017d210e42780be9077213405f4085908a021241bc8430109018e41d8062906b20d40314819906e018a006c8190019205e40b800c902b20540064813902600326d1c6f91b4531de3448c7692831bac4a04b5580722d525a6c03b16993a460228e90819f033c7504e358b0638d25f5c58317d5202e014880a977f1a245df4ed98b8e389a612c69118493b5e1bf8ed897f31eb45fc4ec986fe3b226dac6ed1b692dbe0228b6e862f028418b41d9813e0762074c02701d103ae01380ea843b00a410e421f8052087a127c03b049d124e01e849288c300ac230445f8056117a026c0250099012e012804a81db009c07645578146155a2aac0a30aa9013e012804e81cf009c0734ed585a23b52743c0ab1d0d33360198ccc999300cc66444a1808a128224ec0450939127e022849e88f700cc23d4057807e015a2b2c0ab0ac904060178100820b00bc0824103805e040a083c02f020d0c7e054831e83c7029c0f141e7814e079a029c03f00a507a605381e880ab00fc02a4b7585722dd25b0c04516c10476020811c8237010408d425d8086097212cc04304b1047e020811e88ef00cc23b423b806208ea0f2c0a703c9096e021825a84bf010c12f447d806611f223cc03308f111fe019847e847300c411c4237806208da11ac031046939ae0178ed6922f143c73548b382261edc4ba89971166245c79dc37506e208f43ce8d1b0dc93ce6111822d0565202e34486930d2a003410f880b130621da79bc79b065a08743554f3583ae108a799c1990c2a3cc603a83e4973f13d42fa4969931625a45cf4f2f89ea1c6a796c54b0a7a1e52795c78f0a7e1e5a794c4f50eda1c6a793cbb118853c964cd8c4292f325ec4bc8d4e9e47014426a4f21887a1b8a4abc96512ad3c2e78587b684f309e42684f1f99c634ea78ec4050fc13c6e028814e9e3326043db4f079e0e1eda78bc349115725ec4554f158ae231fa789c629157525564c589549e231ea43fc4f0f88e21af2786c73b0e36143c35a4f0b931225da784c1c107613c1e4bc897b13363502782c7370e7201da41ec83d01093c0e274871a9e030b541594eab89163aaa6e1c48b1b853bfe1eb87d29dfb0bdc17a836e9df7101c77cc6250fc53bde06f83d7069520e6031892d10713bd63148ef38ae216d2778c7a507613bbe3c785190f293bb63d487c69dd70c8c0898ee986e6367c2de4ee78fa63b965f989189dc70db43f04ee18d122afa407c80f001923864b988e09dbf0bac174836e9dbb1e746854edb9206237e4c288de9db3174c3e64ed7818606240834ed583fe08e2769c05102893b461028203075d3b3e15983ae9d9b1d14765c4810db93b2602885d302993b1e0898a5e9d8b014426b4989931626243e84ec38ba61f2a760c6e3047a0dca75fc24b0d2a1b4275ec7470fbd3aee2aa8b139626021275cc2af075d3ade19a83ae9d6b082c1a44eb388ce1ad2758c85902593abe0b881c89d573aac367494d92ca1d144a686d49d5b15c455d4eab8f3216ea754c5630f293a9e4cd87de9d4b11c435a4ea3876e0ebc0c58b2498bb1d0462e4ea181a21e9a74fc085107a227a472c98311c9252e4bd894b0da13a7619583ff07253a6e30c8a8a9d33126437144119c1a3462207c4110126103a74bc6ef09161ecc6c985bc9d2b263449a8e3f0fa53a4e20386330fc52e865d0894a9d23127429d85490f210a0e14184d69d1f187432c85270b692efe37487b5177e1b4a746c36106ba06540814e8b877e2a925b8cb711d1300cc35c4e878a3215924a0c68912813a161958e8387d20dba740c9690f3d39fe252865296a7091c3488b529cfb089435b4c3d808630f273dc7691cf310243fc4e7786361da43ca4e75805e00cc2d44b3d8ad62cf25bcc45b16f21aa45a0896c978b08645e28db49ce7287404c4e71803a39be00f8e249cdb))) (q (q (ReplayFast.packedGroup 6 0x38de3a884891c6e3182861c4730b5143062b985b4a17f374c6e28652a17b311447550bb8ad216d285cc7ab13d942de46a8930a16b0f0c1e08832a167425c66d50b18a8213ea84ed09d0be942be39a86b4a15b215407450ab939a1c82854c9cd0d6d429e576868b15c542961f790a387763cd2850c2910721427e02484b2a13b07042fd509b906e21d284cc4d90e35425e0c480c3020142560c485aaa1270c941dd8f350726424646088ca9a072c5c7bf43c3864a0f0c6815007864a401a847c2910e3942368448998857f0f1c3e882bf0721422e2a88487096942265f98c02a10f1cc44d24fc386563f0a842c3ef20f9420e07a819aa1031bc41238b190f6941fe2868564a0fb0efc79a507b88ae12da83cca2d002a006400b896aa0ef064c0a7507597de1f8a006c4e311fe018c4f3800ca0e7140432950719162264c6e9506f903221ac1b880b7834e02dc0ad44b18aa2121c258506d8362187458250478d121bb4356483f947e282c19283c51ba626344c388ab117e2f041a583930fc21f8c60b817d0162411c0d5883ea0d7338c6e94bd997b20d2a81fc3ff207d41a600b892ca0cf005c4b9506591820e4a831cfa901d1418605785750b71417e3a38ae8a0bb154432c4025804e00946a1505b89de159282cc4730d79415e45788610255415623985a2a0a7083458e50518aea02dc2dc504f88da168a826c32507820d2c40c80b110d6056a825c1a30ca9412682287e2a08f0c941e282f10722230c46288ab1326246c50887d10416377c56a50459332410e5f98dd2a0832194418503f9ba6321e6438986a07b15bc06e858ca0772d3c42650398d12368a608c631182140de29a85b4a06b18c463f8c60a0671eac37350318d162a4a817c0e1025d40b6347868d101d40ae30f9002a0531d1c56c50278ada15bc40750259bfa310a811c44b0d71408641e884110261144418501f84060ac280ecbc11939401e1dd9006a037174c3e250199226358280bc09d014209ca80ac45b0df2404e2c587991701404617682f504d9403e3db8977179220f4420883108a2204c2b780dd19c911462b684510b1522660ad88990539403622d8592a017174c71050098ada1a5c427500781c63cd461acc3506954016152871ca00715a42dc50018226295a7ffc569109d3ff619283c31ff703941a54ff9803200540214fd58d721ad40fe8fd4912b22545824ff78e7a1aea7fac049096d3fce10c86b09fe3150c48b4fef92021552672cce50f6d3fb63a787e087830c941e04589869a1e642c486ac979f038c5e78cf09fd715b42b7880c9fd315e44094fe7948e284c5914fe5843236da7f1c6fb156136de61688a90d5a36dc1a64fe18d2e3f7e2bb88da9fbb09141208b069fb7153c3294fd98aa6194a7ebc6b90d6a3f5616f82349fa733542b243c187823f4610a83489f3f15a44cd899f121e31f47cf884e9f9f0ffc7bf4fcd84b23f2e00f81fd16e13f2641289a09f8f15445914fc590aa21a27e1c3ff06e13f066fe8f489f7f1a443a388db13321f7a7dec54909393eee3d586dc9f7315f423684489f6f14ec2b24401880610045914fb597b228427d9c0e91f63205442b4faf9a1629b27d6c99b0656213a7d5c0e906953ea642a88349f4f258c3aa4fa58146027c32c4fa38646236a483c86b120e15527d0cad50c322b2a51eca3d0032005400b89249f3f207c2da84370ca53e764b38bac91cb118400688e2886f10dc293858d0b160374252850711c93e6e19588da9f330c9446d4f978f6e2b427cac7a90ff53e4e0d080b702f605627c8c6890d1e3e32472c46111ba2394406869509253e3e46d899891d31a3c3468689007a162c6b0845b01ba23a27c6c03d0a5a23a6249800d11d13e2e22e858a9f131a2446d4f878dee329a7c2cabd0c322aea7c1c5710b713e067c0861f0c522b227c0cadd0c322b4a7bfc32b06dd3df6150871e9ef714f42a384d49ef30fa47bbc3bf08413dd61578ea29ee716e40898a689ee313143c84f6f92e624e478f896e9edb044c2de4f6b838205da7b4cae50dee2a0a7b3cc5d00ee11d435d4f6584ae1b9a7b1c2af1e0a1c727b0cf050e353d7e04b85431ebb1c8c4f582b09eb71bdc4134f598a8e150c2244f57838a04727aac547094135363488d4c9ea33d447a9caef0e4e2b927a8caef1e962b927a7c08b010e192a697cd991a5d3d361df8d3a9e971a2c3544e8980623a227a4c3ff0fc537765728a831bba2baa324c0930c95191632480950c893d1e2be87a69e8b11bc2674f43838a047a7a0c3370f4d3cfe1af8365066e08da02bc0a500ad3cf60898a609e6f3b5430885a29dab16a40cb85a29d430ce42bf87a69d03022c0438646941b19743028a0c978b0b3c38e4a2181fa0522504c01b0672282250ec031005e0d9250cc04500861b9a50ac8db0da616c62d88372939b07fc4e64a1184322e1a506c5eb0c0e27ac03b4a0981ee28161b0835f05ba08da500c57b09ee13bc2f584790b4527f610c834893f30fa421049f58af611b44f8c4f7089127b62e387ca93d71c6c16a872293bb075c21449cd85a208d24d8c32b07d2091c1b789a9983e10824d2c21716fd265e1918f3693171bb45e24021939200824bdc9d112f525ce4f0897292e327944b8496f93ba25ba4b6c9c512d925ae4de896a92cb26d44b2496193b2258249cc9d51271) (ReplayFast.packedGroup 6 0x12468c891d1242223443188bd04e204b420d8374a2bb111429d84a0a29f123c2488b06a27b0fa48a08370a16716ec46d8918904715ac6784127a27a1eac57587c10f42049c57288230e4a1adc8598a6d0416112c191834114aa27941c083cf044a08bc21d8349158e229c239847508da311455c807712e2122c68c80f50ae2169c3038ad2a167049c57288230e4a1adc105832306821eac57587a306fe2a0c4e68247079e0d244538b1506de0f9c1f48aa9076e0ebc16e914e91df05ac2fd4823824e2b9489e844b06821eac57587c110462ae424590b306fe2a0c12386f311de415c4a451519b062b1a477c6d50da61d143488aef0e6a23ba859c3cf09160c8c1a08a53143e278c536811308762b1c82b88b512320dcc89083710b76447c7b6824b0ae215d4407861715a641b456e90fd0bfe42ca82bc3cf1311208e89e812715ca11cc563856908960c8c3d58aeb079e415c10588230691415e35b873515de1a44596c84f112326343e848238ad21b1641188ae887715a407189130b1d049e89e844b06461eac57587c114a6287c344889106fe29b41e78113024e10ec1a588ad114e2d0458a8c4506e62cb435486eb0d8a2ae482b915d008e20a489b852322ae456c56e90eb8ac61352596c7ab227a112c448837f14da044c19183cf0f822bac093843b0696229c58a91211152232c4578861188a086c109826114a6287c4f1872f21d6457455c848b1a322cb42ba9150a2bb1eac89e844b11220984251804f20ad456e21e84a0a0af1eac89e844b11220dfc536811306460f3c82b834aa2ab158c343443b8436084c08983cf0d120c8c5298a1f13c6035407180df01ae2b1c8aa89911176253c3ec912106e21cbc35283f3106a20cc4098b050ae6123c36785310a6e10ec48e85bea2ab044c3448a53143e278c44e91510fb2263449f8da90d520dcc1b886c507e645548ab8add21fa45665698571109d455e30e8f6ca2ab22740898b4d0ae616ea8a8c89d0d121cbc41a8831102615cc24785bf109214bc89b914191b622d2093c113079e0984575868908960c8c5298a1f13c60d2445688a7115e22a45a08b15188a218446586af0d5a0dcc89083710e621cbc37586c504960fcc875804f024e20cc4188b050256035c4068573087614bc2df412781be074c09350eb879e20ac41688331146074c4a2c3170851224657586890d360c8c5298a1f1506091c10c86ed208e24ec4a28b85162a22446ee86d106e609bc24584911dfa045c08990eaa27b0c8c1a087ab15d61efc3d1913d06fe2a0c1239141079e0d2445688a7111a2d3c58a836f07ce0fa4554915115ca1a244c586ed0e4a09b4368830f22a71d143c751518d723f5c11489cd075e0edc8a7c18b07c945360898a6ca29706341da5141841608648a04b31966222d28a0c6b915c944f63d087c114da44f4089832306821eac5759145114e450458a8ac706e216a476a83e7212e451c8a4c3e91551451e3d183b1076e0b4c1f251458646450e1e7834aa28315a445388af188a21842dd812b0902122c02384d3157144fe1d882d3076d44f606a80e30b522b1a177c2ef03ea0a6a89dcc15076a0c0c7805139879e086489a4e3b87ea0c8c71d8b0ca26f0dc489083f3107944d649f88ab0d5644ce3cd8348940315ec87e85ff212e17dc50085faa26306ec0f150f3a1e61aa2897ca41002e00544bd512d8d1e0c9c4274b1b84262c6a895c3d50e621f42894c68f064e236a892c03d10664492893c3c506962f342c651258a66448e0d88b04a2430dc41798372a23f15cc24185baa23b035c194834a980f169c2d48199180d446e02884d2a233005c00c8040a22f18b463051158eb21b7a889c98d1ba5444601780330b59443e23a86b4a21b18b43ef510b8ad61792884c0e317b12d5e5ab834a853b07bc15d829ca20f31f42dd51058416377a881c98711aa178a880c8c5132543fe5e9886ca1f743ec58250fd8af617fc2d350fba05a259a87cc4430a82127287bcda518fa437a87acbcd0b1d43ce5a0884ca1e3405c10c8a42a1df43bc05380ab0cba1a1a877c0a701561a12876c03d007216ea875c83d21d320a402650e780c62422872c5c10bfe15ec82a426784ce2a5c54690e38c3e43861f7908d0fc5437e24590dd8d9e1e642da50db8f561f2a86cc23d1efd0f261e487d2a1af24d474a8fd9106142d62258d82a1530bb417a8270a1270b243e8504d878e1f4277bc1d7084d32ce34a82410da123be854871c907f10fc328c50f08f1154e84b85aa87830fbc79a4267907e2a0c1338ae504d341c45084267a0e2099c5638dd3131a2e1c1058569121e408c2c5426787822a0c8358af1170e082c1e28325184e2ae45298a1f13c62b7413385cb14da1864310861d1dee075c13485531ba60fae6e2865a84d342d48268b0507d6424a133d0c5170e082c1e28325069603546138ab915062b742d48dd3089626344c988ef104a27e41348267096e194465943c195062e1c1058c2715720f041e28a8314a6287c4f18add1ba642fc4c889930aa6154440f8825219a19544fc90d5906607441898b04a1a742f425750d18ad6162a867c483218143360ea8654a07f0bac138483fa07e20fc53c509ba136076241fc3ef209220fc2ef8f80a1970f14192907119b943265f988b4a18f313c1a550c58af63e02824c3ff2091)) (q (ReplayFast.packedGroup 6 0x360a132c30f047a00b40188265051226e28e4c631090e16d283dc3f5064647225cfc83323aa41ea405d111002600440078973237226d4191802f005a202c3d08585173e27941fa9220973f0d0445b806d00d6004c008800f0c72488c1f383e90ffe24a41f283b1075e05c45cf52258396051a911d1b9136a0c8c017802d24431edc4ba8981162a20941b88109028e072c90fc3cf0845202e1a091b9136a46a41c180130022003c4b98261101533f61f48cfc973f0c1404c87710565202e88889c90f6e26044128975188a2c544be8b4f12ee22a42b491b9136a0c8c1a089af134e01b4035802f005a004c008800f07ca0f3c1a5834901ba48640a381cb084610a468a83f507e20fcc4f28b9f0f5a47744b0880b174a487641e921b913e0c5a90cc323116e004c008800f0212047c0de837103860fa490bc3b112512e7e8dc89b5116e01b403580130022003c0e581df08460f9c1f483f5125227941d883af02ee18e43ff87fb060a19d41598b9f013144468dc89b50026004400785c5222217fc4928571237226d48d483cf064600cc0098011001e00c490b89e118b20d241bf892d043232f290bc3cf006600c466f898d1156307442783490f6a1a7465e520d88aa204a8dcc00f0026004490691b8a4270f941d8520d8646004c008800f242248340105211879e244a906d21107e60fc41e7920d13a2480c2e389c52426481a90ac61d20b9484e0898323135e269c01188ab1b5231f488e834906e6447c0f6880f20da2c142438f6ca4230f3c90689d103ae0c8c21188cd1b522cfa7b5cf6b01320c141db520f8eb60aca906c11306460f3c90685c30b9a27244e284a781c615a421d834b114e22bc6228861094d4836007801100260f3c036806b06820f940898323116e00cc0178913004216a487e87a11c860f9c1f483f5125227941d888031ed61fea489c0e3122633ca905c34b241322ac903c98d19bd48162b58cf30c52361a901c06b006600bc03785a9222215ec3085201825634c41b94a1d84321be450e51ffa18e1f428fec74d1079101e2038371035e1f8a8fdc72f0f9d47e60588158a3ef1edc8facd930b7547ce2bd85aaa3e3186c3f185e507ce05441d851af806600b48d78cbea3df120c58351ed8d1239928f5c42f09c147a64db83b0a3cf22f41b94e0d8226383468551e58dca27628cbd1971175449e2b59126a3c71e843fb51e199ce2582825c6212095477e08b85b8a3bb004c008800f0f5a258401980310dd232f2893c0e3224d476e4db8362a3b3259c4ba4ef98c2e1ffa201c4031df1475e2138183084147562838d82a3a7474421181811ac147460c28d60a39f101c58251cd8c721fea8e5c7770131101620291c99dfa1f828c3c2ad0e3922de45b897717e6461a8e3c147238b044c4b251c387ea0dba8e0ce4912e946fe5f987cf237b2f2446d869f0b1522de0098011001e22dc8ddc7b712e546e667d8972a36f25dc8dacbf319bd2e3e5c78348a36717540a551b18ec61b7a8d7c56309ad46b637b82191abd46ae0e381c1076546a6007802f005a053c8d3c14b036e047a8d2c109039605128d1c423234333844664e518ed239428cfc6dd23371b8c3b28258a1eb1a34347880c943b116c5c0834d0f3243d24e0c37f0f9122de3d183210026004400788b7233627244e0896b143a259474489d5100e1f142e689c508b646761e7843a943b22dc3d185d10f8a201c45b49c1938228744da49c1916e466c4e488071381466e3d285c31ce927061908113066a27048cd83e906e222ec44e88bd06f61e8c2b4879f0b7612043e280130022003c49688b70f46173474489c513aa106c34589d912de1b74371876f04b1466e3d187c6a33321b48cbc89d1a31465640387c89b0315a40718d811a15464e2e687c4a3230df44da518f829e052c0db81e4a31b08f4775518b83ae33cc8bacc630ca939463b38098916f39444e8806b00de184445b86170c3e27944009174916f2744728806b00de18443d286151cea171c009800f0022172c4b289c51d12275445b896109161bac8c5898d18fa3db28c5c689005a004c008800f00623db448e8b4f0da608f412389b905160dec8c248b793aa004c008800f116e27948c587451a8226645f987cf0e4e1d644b7518b8f461e9403580130022003c36f86dd047a120424e80950a8e15042fe8175066a3bac4b548b78f461e940358013001e1d8436e849d012a19042a087ff116e17f28c1c6d302223f728bac7a30f4a004c0378b5f18ae1fec3b4876709f602640df85fc9ca31e9472889c9001e004400989d10ad200cc018918322ea26d450e896b079e32f43d183210026004400787c70f8a0dfc2e9892d138a086422d86c506912876036806b066a0df41f18a1ca31303948bbc45d08aa2c728bac56900260044007811303ae45dc48a899319e2300c8ba518393a2461c4c38bc1190a460a8c3c0130022003c6018929066a461666f896aa30720044f2518192ce261a8bfc1cb0ca945f63488e2aa2f7150c2fd5179837e10328bbc321002600440078863117a04a41b880e307d245d64de8335125145ce0dd81e4a2e31cc48b7c3d10fb1382610d8e08a2db1cf439d8076a2d7091c349837322d30454409516786fa459607e835ea2c701cc0388742a2c30ee41b1515f8b7638a671486d28837091c089848b0de6) (ReplayFast.packedGroup 6 0xc42494843868201b403583e489270f9c204840b06e20dbc04c81150486148c58286b913aa40b46d14433916e01b403581e50372489202fc00f002600441ee8929042246e44da8341116e01b4035802f005a25cc3db897513022c54412805f02ba0f9c219922f028d10ce0078013002225cc3db8975162a0f361a0806d00d60f9490c415d842246e44da832300d600bc01683710212422c0a3405f842227440098011001e25cc3db897f103e25d46228b15237226d4191834100be27240ae8261070610cc1e683f104860dba1e6c323042227443db897711520f2c65e8975162a3fec4bf881f1792003c009801107ba24a44d789a700462c148078833001208fc8ea836f06e60f3432944338ad200bc016861d1d1e469480143cb87963f420aec0130022003c4b987b7130220944ba8b15064605741f88edf10150576191821113a2004c008800f12e61edc4bb88a900be272465e8975162a3fec4c0882502ba0dc41b7811506da10cc0f69052886715a43db8975188a26bc4d38023201e18742da914f091a2204127436d87960d24160c2c108410576108805f0baa128c4e880130022003c4b987b7139215a44ba897f103e31141ee892902ba04541b683cd0b6a12044e88033005a3f6c26843cd87ce1edc4be8b4f12ee2f2445b89af134e01b40098011001e185c30c85b320da24946c183cd13b21eb43ff91cb0eee1dac0b882b3076d0f364d38023079a1a54219880e879b1b5c369874523ba1ffa0aec323042227443db8977115232f42b48975162a3fec4c08c45179226bc4d3802306e6400c2dd861920da1874433884102ba239c1e68d83085a2d3424943cd81ba210a02fc21113a2004c008800f12e61edc4ba8b151ff631148dc89b5064626bc4d385c9138a09941f8920300be00242ba811506e616e42dd861d0916220c420405f8f6e2604412897f103e25dc45489af134e017c8368b050aa2194a02fc587135e269c42983cd242a3a7c02f43cd83aa10647d5405f90a6161c02f80e92285017e02f83cd1289480e0078013002209941f8821113a225cc3db8975162a3fec4bf881f188a46e44da8341135e269c017802d04c20e0c901906d160a121c90a91a50b79480e1a082610706003c009801107ba24a413283e7042246e44da88b700da01ac017802d240604240a2922f83ca48960da9212a407003c009801104ca0f9c4b987b712ea311458a8323134e008c1b9911f048e08fc4ec880f0f5a15d42dc861723531d843ff482f87720ec2132c21113a2004c008800f12e61edc4c0882512ea2c548dc89b506460d04035802f005a0dc4084882f04ca09841c181452117072c0f281b9123706d490b482f879a07548d142658b0e0f3c191821113a21edc4ba8b1506e204541b78ffb130220944be88f112ee22a48dc89af134e0d2c132842087bb08444e891b9136a0c8c4d789a70026004400783e907760f7401091a90b9617244b989c50f6e468c4bb897d12ea26040ea81d1115223c458a882512360d2c7bf8371084202bc131826584ca3b7c074885110ae20f4417804b211546a6007801300220f7401091118422480a1eec3e9237226d4191802f005a004c008800f245e46a41ee89e106fe24b472191110212489467e43dd868201b4035838907ba0eec1f491b9136a00bc01687b7234625d40e58b152432051a917d22f2463410c45a522fa37226d491687b713c2174c4e283e906463dfc1b881150ad20eec4d789a70046374c4c689871326243c455884f117e20948e98d83123607e41c88457089a0aec58e522da08625da907c8b700da004490783b6a42f22dc0098011001e108c67e83b9242d48ae29986cea3971dd48e55229a36a232a441c883049d489e18584129ed722dc03580130022003c1f383e90ff61fe4494863d0c7e18e47b55221860a0262439c2ad08120eda108c21110e6279440187a9237226d42e887c4a2230f3c01888cd119622ac5f98349161a086439286b713a921ce43991b9136a08442e8911113920c8c1a0806d00d60fd41f2922324420dba911c3cf17e222d2910c0130022003c8dc89b523520dfc4968247047e26bc4d383f520ea305c749808512c62c143f083cf064600bc016802306e2486408a8147101e072c21188cd20121d5283ac3cf07ea0c8c4cd89a1173f22ac6d4882506920dbc131880a937318a483a8cde90e7004c008800f237226d410885d123520dfc496832307e20c4c121836f1b522334405c3cf0841084688889c90c9e46e44da83230026004400789731016173c4e28b9f0f7225dc4ba898111522c544128cbd1ff608441f88edf084e07644388873105a26e27fdc32307e6045c1b84211864644444e480130022003c4b991b9136a202c2e78b9f0f7225dc4548cbd12ea31144be88f1138a15a44d789a7042220ac58284870b6a16ec2948115095e12d422b844d00963fec829c3cf06913fee4d789a7004608548294211864644444e480130022003c4b991b9136a202c2e78b9f0f7225dc4548cbd12ea31144be88f1138a15a44d789a7004626e4414882d107a121c2da85bb0a5204542578457089a20d440783cb04220d2265ec3cd1ff526e63dc897717920f3c4dc4b9f938a00cc01886f5197926e63dc897712fa22a4478834b069203744d789a7004626e4407820d0422012c5cf49b9889a)))) (q (q (q (ReplayFast.packedGroup 6 0x24a47888e7b0ff639443ad82b303820eda037c013001e0044037896100be26f445b802f00620d841be896506f624b401686e513a2170c2e689c9138a214e2b4841a8dcb004c007801100de258402f89bd116e00bc018836106f624b4123837d12ca044c1ba8da910a501be009800f0022017c4de88b7005e00c41b0837d12ca00b43e187c100661ae43b089d5022601bc44189d10b8617344e489c508b6246c1ba823d0dca127431e87f6923722d4473cbc91b05220e01688b7005e00c402f89bd06c21f043b08013001e00441be896502261f0c037826510a723341b183b91e6909966d48c7d1e7501be1f38bf8805b017c4de88b7005e00c413289e507ea00b44e8836106c60ee43e9898d1326307441287b7084627840eb9190805b017c4de88b7005e00c41b183b906c209944f283f5001e0044009802d065a0cbc3cd89af134e008c3e9898d130e264c6d28c1d178220943db8c170fc21f8c211842113c20bb430b81a503960dec4038e211d1201bc5828685125a25844078ccb0ac61b4c24289c484cb017c4de88b7005e00c442991db13a2017c4de80130022003c4c68da9183a1edc4f087a910060994647806f12ca2206089837490a7003c009801100be26f445b802f006222044c689911326307440f88250f6e27843d4836106c60df41dc896503ae108c32a83e710a5220602f89bd116e00bc01891da886711542c5402d80be26f445b802f00620d8c1dc87d30866017c4de800f0026004401688b7005e00c44e8836107ea27941f3898d1322307440f87b713c21ea41be896503ae1954429c61710021fea219c02d07ea279440280130022003c016826512e60fd44f2805f137a22dc01780311ed647741b183dd87720f365fb87b884cb0fd44f287a910063daa016c05f137a22dc01780130022003c018802d116a22e46d488bd185a2f245a788cd13021edc4f0836106c60dec1be83b9125a2594211842106260c540e681d703a627440378807235e38844b08e8913aa1a241e6826500410f364d789a700461b4c3688535160a20cc22e9047041e409c2c542659cea1e843e2402d80260044007802d119a30748dd837100be26f445b802f00260044007803106c20df48e2421188ba3ea4073402d86e2042402f89bd116e00bc01680130022003c01883630772108c0e591c682bb15ac2c6406f80be26f445b802f00260044007803106c20dec496824713b201ae4038e2080bf017c4f283f500d601bc10889a1104a0572108c05f13ca084464289d080df08444e8805f079a2792035c21113a2017c4f2861f07ea46e44da8323135e269c017802d004609941ee87b713c2172c2e989c9138a15a403588b5117636a45e488a9113a207c466899b23a6400c8e48fd906da1f9408481171066051458281cb193101ae1918211237226d4132805f13ca01bc1fa806b005e00b41b88109028a072c0f281b5086626844129216886708440358265005e46e44da802d0646017c4f283f506e204240a281e5036a072c08a836f1ff627441ee87b713c2172c4e485690ba62714037861f116e26bc4d380130022008c0078c9d0fca24a477e83b1242e0ee446688ab18fa0d248e485b503da47ba1eec06f00be27941fa8211237226d4191806b005e00b44ba8981162a20941b88109028a072c48d81e484cb08444e8805f13ca004c008800f04ca0f7410889d100be279430f83f5237226d419180330026004400780310f82172c2e9837f13922714496856908660dbc12389d90d72275422d86df0e8a1f94421c99b0927243c6c14433917636a444e899b19ce16d43f289d909021d1437243dd8422274402f89e507ea0c8c11e836f079b36a46be406f80be27941fa91b9136a0c8c017802d0026004400783cd0126070c0dc814500de08f412c836f06fe22f478c897280df0f340dc91b9136a00b401781c3028a024c108805f13ca274403680130022003c037831f06fe09964b980998f6e397c4ba406f879a06e48dc89b5005a00bc0e18147028a067404a821100be27941fa89d10c3e0c8c4d789a700260044011800f04ca271404c85cb06fe1f0c4e4892d00de15a43a287e51336267c4558da918fa207c1e58cbd06de47247ec824316450f36108805f237226d4035802f005a003c0f2811f0826489c0a38145012e0bf4183826501321f0c037c26500de271204cc9c500be27941fa8211013109968dc89b5068200b401885d305120e0a037c21100de128c2b28794813309942ea405f842246e44da8341005e00b40098011001e0f74494805f0f5210cc1e688bb113a210c4e484930ad210242058099023e051c0a285d306fe1f0c4e282591ca21fdc30b854719ce4792421c05f237226d42e591108927124c1a08211001e004c00883dd1252017c21991b9136a00bc0168853028e210c0a248538926024c02f87a9001e004c00883dd12523d0c0de920f0ffd210e3d488b700da01ac3e187fb0382484a249c3cd117622741a08211001e004c00883dd1252017c21987a9237226d4017802d023e051c0a285cb0ba61f0c4e489c51e221fec2b491cb0c2e47821e6c3410422003c009801107ba24a402f84330f5246e44da88b7005e00b47fd83cd028e05142e585d30f860dfc4e489c5125a210c1e784931e221fec1d883af0a9607049104493864626bc4d380330046) (ReplayFast.packedGroup 6 0x496452a525f86ce29543d6926524be498a932ca410f6e25d4622806500d228e430a80a7014a0224043808b0ad2339406a81470212047c2dc88b7019a032430b85f71479498e05380a5010e03f4930c1470b4e033408f525f80ca01a46748c6f0c29389e7139256a4b320148775257814e029404380c09c4f0d9c52a8089010e022c1bc9079015602a43b087910e4a2c0e1e78f0a86cf0d9c3db89751782495c5818e271905495e3db8975178225dc5f992571c4e1f7c3a28e6724b1497658283d11065496e2be904ea4b302ac0548790a4af1edc4ba8bc112ee2fcc05580a90f9e1c9492b8d850fbd495e3db897717e61f3c3928ce90c3e29042ff8a39121a495622586b49947112c65187cea0973db45124e278156029c30b861f0cfe2902060c14d029e030408f4c5b92fe1eda486c5691952162a1b3c0ab014a4954486925712ea31141b38c5b146a389c51c85690b6a120426a4c5b815602a424590dd0e8a1d1c62d8a4c86cf29141b3904b1481389e35f8e26a4af49543d9490da4aa1ecc4868974a4ab1afc05580a501161bbc9288a34921b2e145e0861f1482021c044808b0c5228f40538617015619fc2ff8a390ad218c431989e9013626b43d98bcb12ee112c5e48bf3121a16343e787d3030a142c1658833160a1d4c36a82f30fc1494e51c85690b6a37ec486504b8c3e27a404d89ad1a9e25dc4ba897f183a2fcc5e0881f1d2a1f3c6a089d118861cc4397875320962c8a927c0fd0b4d133e129828886cf1ba43d980ab014e25d45e08367196219fa1b3c97717e62f2437486bf0156029404d89ad011633a43e785ff0e4a1c9c51c8a4d0ad216342c583670896116c3a28a35249e133a928c4d522b6135a927c4a1249b110c38d4cbd8f5a32f22d8c79d0b61194657e8650a4972aa471e8aa4a493065c6669247803a040a4fcc3e9065627e48488390a48b0abc390523d86c20d740ca923ca4870cd41ae924187b20f6c03b523f866e0d841ae86b70d72065428e923d85c201da91dc2ad075e0c2c38e52398f460ec41db819905a601da8c1cb85188a43742da85bd0ea21e642b98575230543765c28c4521b948de1bd837d00a548d646b899ea467147c0cc80769fd315dc7f4522f866a4592912c18702ed488646c85e322161f8c29881a9016205f417b883710822c144358813205a056419888daa43324fc4559217a2661ab2909c5630b8219f2907c2550dbd1166397845883073f6432986550aa2060c59152038fc2305c0d182ed160947be19c87a3066e286419a8f5d23db110c36e46b1805600a435851e5805e0cb440951e180c6256c39951dd81ee03fc0bb517b8af645ec66d4c6381ca43346318d6091fb138c47e886aa397289400b8019002a25928e3c32323d94716191836ea2bb135c8ae84d2a377065408051b986de0dc4123811314cd46be1b080c71d19469622585ab03ae1edc4bf886101aa39d2860c42d2181446604480870116159c2bd85b50c3228f2007c00f223145b6007916c980f003c6034ff9801e3fe27b3c00f1ecd3d8e0078f629eeb003c7ba408f801e023a7b0c00f1ec128360078a0c811b003c0464041801e0102048c00f0121010e0078042808b003c0224a19801e286262ec00f18b93a8e0078ea29e0b003c7824e8d801e3a325b9c00f16e501de0078076964b003c5925191833206341d951438a3a11e2891c6290fbd44462e48100a17b17240a3508b8a1e13e2838c18b02e9409e348884ea01f0b441584b8f86462e3a7eec52922453f6e3d686e69fa30d7c1b1837b046d383e2b48e0e9f57187c3294b1b88ba115458d436792ee25f44ba8bc917e62d3c5e087cf0fa61f840c282cb0b16142c41c89590e6646fc3cd83670da13cee0078043008a1ba479d4f6b83c61a0a79dc9611e331d643704edf8d12085c4d28e9f1dbd3a3e2dd85330b7126965bf89a51d1d3b7e7ee8b0504da0b144194e9f848a40443684217842e3a3e1078b1c9d13084c193834c9ceb044c0944c95992a163a728c5691393038c4e44ccba0e22e1a65fc76f230d32f63b587f8805b01247fa802d09652f463be868293931be422d8bd1139132762458bf78ae218642da4a1d822228721f6c15507da06ca50ec62b2005279618a821704d927861dd8325131527661e987d293ab1d6c3fc43d787ae037c1a849d18c6231824d7c571135d272610c8a1d0f362e024e2c7470fc126f61878790936b113c34686ac935f18a42dc49a787f22c8a4a2c6290fc522de2b886190b71220e22d8d828dcb15a42dd42e98bea152c38d41a58ee219043ff41a3834606943f1406f8fa201b65f988ca80670bcc019405f83ee07b41a4403385d21082018cd9f0b7500be197856f11b500b629385568047075c5fd80138cb614a42aa400f80be26f445b802f0062458400740118e4a3c2a007c0130022003c0118cf712e5008e03689e500de0fd4009800f0022017c4de88b7005e00c41b0837d12ca0dec496802d135e269c01980230226187c318863313a2170c2e689c9138a32fc02486b913aa116c48d837506e208fc121832f1082204c6a390bd223d01be1fa8013001e004402f89bd116e00bc018836106fa25941b183b9005a320c4cd89a118fa209421181d713a2170c6c489c880db00b445b802f0062017c4de83610f861f0403680130022003c03783e707d2)) (q (ReplayFast.packedGroup 6 0x252c5c88a549c374b2c4a58a551722386c52852cb9296295437a8a51172320045c852c9803e1272963c94b14aa08f4652c7ad19494b163a987e105e63b62961c5ad0b4e15f423c4c2b86e630ac13752c1818a1e9a4a3cda5128d4afe00e8100a57b373c3f052bb8b96436a70ec61f0ad23872162c2c5059610a295cc5090cb5494e1618316a0bb188c82e4ed98d121b4275bc7270d1634ec35583b904160d726c2c1fd046d34d61fa86890dda091c5d086d097af266c63e900292972f5c51483f5015602a469a8d850e4e252c5264d859a6a2f5c51483f501121f6c04384131db228b49298a4d0d1636143f0899917e625543e8870d07720efc1488eb71461361605580a91b09494e5eb8a291a6a0fd405580a91297252c3c84d358d36019c03487250e8634d47a7cd6d14a134d65eb8a290e4a3b6451683f51296021c04487db08261a6c05580a91a6a1e5276cc2190646384e1e78dd7161934d604380890116057c520872524fe28f43ed8d35066e384c73087d09c270ee41df8eb91461252e3a287590fc229244cd86890dda091c4a54d35a5621c9476c8d351c261efc3d34ed9857a057c27b8f4f0be9384e0338237124634d45048a0506ba28e406a83b91a592f5e34d815f148202ac05480a50112021c033808b00d22f5c3a28e1314a21e4439287431db228b41bd828d24a6097c8f7927f147a2da4958c5830b02248a93fcc0d19d93b661fa8ed924b3263458652538152029414781fd0519384e0af8099148133b630d8c8297af2f5c71c8a5097af0fd43f083f501520294044899b1b5231f467690df1db228b41bd828f051a088c12f8e1317ae28e276ccda91db1437e0af861f14813b6605480a50646471459f823d144a0dfc1464e139be6289476e8b3e97af31f405380a50ad2384c68585b50b7228b4512848102122f1c1bd8e5b17ae0512709cda9115602a40528323238a08f4144828d04160dfc6d78a2499db31f4487815f14821eac524861f0d1233b43758a351db228e42b48d0b24a6174c5124ced8f5629246d28c7d015602a405290df0d9e1b4451a8481047a13543e0828c9643187c59f8d9f1ed9057e5908e1302be28e46768a350b824962931d1a11ef1347e06a834b01fa28b2676cb2119da2c847098e391642201452a880714a2057c51c89e901360d9c2e28a250f6e25d45e08b15188a0fd47498113182e347c1ba82f5160943be2b8862919cd347e4f489ad0226447c1b8832d065e203a674c7251a492c8605580a719d21a0c590863914aa057c51c90ef0b86294430b8d669643057c51c90ef010e02240458a3d0ae202ac0538ce90d0619342e18a510b8228d42e28a250c2e2c8468f4ce982be28e42ff8ce8964302ac0548b209a0b1f8c0d685b899330ee4785415f82be49fc2e78a350ad24ac44bb8bf313b22f2422b92b1130220940af85691a0a29544ba8c111782498c090864f13d2026c4d692b925762064419883d10ea473c0ec8c990fc14ac69588d38a5770f444f4809b12ee25d45f98bc118221f4441e87310e5a0fdc5228a4d0fc239643a98a48a573057c9588a5124c60484327809b135a21bc41881d907a21edc7858981058a2094214445788ae162a93fcd0514aa4ac493f52639a0a29541fc92b114a2498c60952b182be174440390eea4c734143198a549a0b20146824d658bc61f3c26c87250e3534ae6488d829a0b057c87785d114a2173c6824b91815602a45c8415f9a5634e40af90ef0ad2289405580a7057a17343418a350c2e498c2b48bc917e6162c3e7844b08b61c949584d2b82be02ac0538d650c2e1a0c15e815f12ee2fcc2b48bc9144a162c4ba8c45022616ec216858d01c243bc2c3809b135a176c25187d30f9e142c16580631a56238c19692b7a37e11826b2c975188a15a46b252b58916460c47552b38b021e9a957c0e3079e0c8c598929a925f206c4978634a507044431985b8a06f14dc81b4c11988a2f046084b438b062d0a8e7c9e901360fdc8e741b384560d8a0afd2830ad2289404d89ad100e20145288a550f6e33944bb8975130203640708bc917e62f042c587d30f9e300c225850b05961c9440c883310d6057c0d992af14923864958c6b514894abe4f4809b13a22c14956c3f725471d4c3f041b3822218cc0d183f903654a0e67686290ad24a0c5228e1313d2026c4d692a30f6d4a0e3148569100e29443db897725062f24526858b0e6a4952955c99b1332243c954cbf3254f328c2c552a5989a0572951cce512ee25d45e48bc10b161f7c22a92209c6717dc3d383351c654a8619d8922a53f0efc3e8529d87a2108294dc3f5167d4a6627b85f4a52f0ac43914d1f9a3e1ee20e7c1cf0ca94a561628420a52702ac052847309a14a463d9928fa11225da946c17307694a2e39386aaa51321540735287878a0d2a942cbf31dfd4a0e2b5897712ea2fcc46c8bc10f9e4a062f187010fbd49fe1b38a50a4fb3d54268527b81e21772873d0e70aa949e64818554a4ef34a448c527580da108a6bbc1d71aed49ce4c38bc11a8149c60b985faa4df097c1444de3815602a439287271bc549b63ad8a4ca4d7116c6b986a8a4d330b448c526791b622d459f52659eae034a931c9191a15497e2b88f8f12892d260668b489c4f1ec492b8e270706029c052808724b2499492f80fd0672047c0a3525986ce) (ReplayFast.packedGroup 6 0xa24518820b170e313c586504b8046291405480a5044a08141444e2782be29040458089010e2c8483c91191a4f46d448c482f9ada29442ca8de116420194080882f0afe0314693482f94aa022c04480870b2a35b45288b2120f20194080801d209620ba683c08b0112021c590907921be321e1e783f516ee320a590c023148a02a40528d06905f28940af8a4101aa008c5228d6d14a2395c51a836714920d0484b8323190e122c59091ff14620f9c4174bdb8c4631825c8c0fd103b0de41b0465d83ae39d2267cc9906c50d9e2ca8023148a2e441b387ad099e495c00e846d0afa2bcc7138bdb0cba1e9c19f8761103a1fda5edca51011602240438023148a2bcc83c86b9041616ac06a8bdaa4af0d9c3d68b910116127457d4dd7879e375a57dc7610db9133e0118a450152029411284ce8953127457d4367972216540458a5506ce159c2be857f0952248c24e898514a1412e6438a31067a4a82643c15f1482386c1ff8c8686cf29542ca8023148a02a4052836714622ea452890df1e9226645f98e1b145a341e1188d069c370f143e84ba9877e3c2a1b3c15f14aa2e442ca8023148a02a405380a50112021c0458ba91c4e29441b385dd023e386c1478145041608c406a8bdb20f1386e044808701160de470d8f0a9c4f008c522808b057a389c2d5846d124612744c24e27804629140328e270b96167c57981009c4f1eac03290db178e0dfc0804ba9803a29540af8a411722165404480870116192c24e861f175228f42b884a914a23eec3a287df133631f46858a251bc3172c1bf92568953057c520861f146a1f3c4c6899118fa307440f84a89753008c522808b00d239645f54b918b2a008c522815f14820224043808b1cae2ea4239929314a2172435c8af30902125c512820b044a41e449187b70afe25dc4ba88a9188a2e1c518833d165e295430f8f6c8b2b3d3c51485951bc229245c88a550f56437c713823d0dbe1b8c3a284810fbe266c63e92cb0b96412a713c595145237845248023148a395c5c88a5521be1eac044808b1c4e1d147dd86df25920962713ca290b2a37845248b9114aa1f7c4cd8da918fa389c2e58a2525b63db2713ca290b2a37845248b9114aa0224043808b21b6389c1be907925b30fd48e24de18046291437886f314a2395c51a42c3858e0b0c13645958b2a380c528494b840a09622caca2901124b2c6f08a490f56252c24086e325b2165412c82050f4d4b6e2d88d0aa5b3008c5228a291bc229243d5894b09021b8c04486b925af07f412c494b9452378452487ab004629140af8a411cae28d44a58a2500922e4452a861f25ae12cc22586b904163db448e8c7d111a266c1378d4117c708f45f152d782be290430f88eb188a3db2969c3232307479c4a84de18046291472b8a350916252c512804902be290405580a903ae460c52a88010f2a1d146f086cf129e218468f518382be29040eb848b13d2026c4d6861f230635d2965c94b1c4f24f452a815f148228a40118a451cae28d4512804903ae347c72f88589a3f044c096494b857a0224043808b1be6172c83c8b0d079e26344558e270646347a011c94b14aa4b2c011526b8d1249aa936c20504bd49860ff82369c4f029c052808724c138662e485a69a2f03541b24211855e1c72011c0231296295405580a90e4a1c9c9368790804729447018a51004628944a58a550d36026c4d686e90dea1bdc5248a3514521eb470c8d171cb6329424b82531e761edc71380ad12ee17245e48bf314721f648b88b0d1ac2360c1e98210a5a303f41b15139879e44e444851a587d23552740c3790b9203f478d4e1b879e41e26f1c7a91c5a1e9a661c32b2371008e70d8a49129629540af8a411986200452886e90f66260441280231462019e1f4907c8047008c4a58a5500ce386c52486891986200452886e902be29046af8727149a3a045de881d2349019e1058e1b149204844a58a5502be29044f4809b03ae019c3d187a914a2044c37487b312ea25fc4c08c4510c220940948d1501aa378c516836106c60e1c1dc8261234610a496a82eb07e6227c41e8ef98922455a6f1c067129629543d48e1b1492294437487b312ee2fcc6f18b0c80cf252c52a802325a23a040af8a4103ae1d6c04480870116019c3d38e2d20f20f3c0af8a41161a26444c9881f104a108c1f38ef90ca93a060af8a410112021c045857b1d0228f430c8c5717f62942716c15f1482075c19a8a31077e0fa493a87d080cf252c52a92d10eb6008c0448067011601a4392871d0e36378c5168e2d09f2007c7a38335056138b62bd84f71c59378e4a58a551bc62004528815f14821a943d98981104a25dc5f9872f0e62075c04d89ad04320f3c77f92d2a5ab108c21482eb062d4b4e211842910660bac4508316a5a3293466187271c3629244a58a5510024b1c52852cf97e63422011c94b14aa008c965c8011987252c52a869b015602a43ca875b1985008e51c815f1482386c524809b135a29446a7897712fe2f245f9881f25961cc439789d91066240c4418022a597386c52492c799ea353a70dd2cb258e386c51a894b14aa1eb4090869b0ec2057c05580a500d21b7424b85d908fa135a963c15f14824b2c52892c7129629543d68089010e022c08987b712ea2c54622837306421e9c2bd88b714794b361918372a597))) (q (q (ReplayFast.packedGroup 6 0x369c76c53158e421c6c18282b0a627008c00b8015003224a2988c7f10e354c3e1f48e04a61b065c1af530b804611cc82a86b50d723b5428f82df00ed4c2612386f30da54c1e2a0844309f14c1600f84f305654c0e01184ef00ee180c0b285f6a6031eac36f52ff867a0cec4b552fd8eee1ffa7c6c1bd1f194bee34087850cfd4be60c781e2a5ef05ac1da52f5854e1c72979c6e915214bc63a38a929f633ec4073487f90fe21da977c24704960872976c21706de0dc446d80af03f220328fcc5e70bc606ac8fc52eb8c7a4ba63b387f6a5cf070c06952e58e4a153c3c652e38c3e365c2b4899b1332267c4878c7d17e6207c6c18d610b6a1f3c3e98fab08ba0614248873121cd4b8692892df80460a1402952dd8a7241fa965c11901194b263e792b197de320a950c78f25270b3c18f526b817a056292bcb0f17de4a7a8f2c253051531de22d8c769b93372468451cfa53e2fbc7a4517597e64a7a8a7c7471a69449e5e088d50fc61f7c2f182f70a6223da88cc45b221f122c63bc6eb18ed437e2e684cca10f0cac542504b8a2213ea80fc6190ca5403e2b48ff9a3021f3a7f3caa1043229c27eec1c308193f6e2fe85f5031a05d27c8c0710c293e3606481749ebf29640338a84801f008c00a800e9e9f2b04790ca9119e6299a260c4bd0982148272cc1d722ea33c272bc19507c938b62b48e650f3e124424788bd1c09389e191811301c6075c59f8d3102512cc65988b3e9c13112c2694df380a20a326c3c309010f008c04344378f3210da474c56911d13606375926a9aa30c8c6c04d2f8dfa34ba394c7291c11183e011818900ed183630680730c1d085e3cd91e4805300a410b4b1b80522c6a662c03d229d30f619291269643275c7f34a558e7e443a528c4351f19293621c8f909493152c7af4a458d223542520c6ed210d28e63b2920e946b028c7ee4a318f563b0a516c76b1fb5049e3d4812694530c0480f4a2583fe403a4eec023002e005400c8960924732d4336c023002a006400b8a18811703c40694089804630f2043c0171ff101a600f823480cb218c48a402381160224043806920f2008c522806506cf0f3c39286b704160af662c8dc082bf26343e940ab8c3a16d2052c32b12d101a6052899b121e01a2052c0a514a21edc4bb8bc900d301943928069146a008c52286b5145211cc51c40a5804629140348a35057a395c51c8569014a27747618a25124608ac3368d87145102960348a3501560294045815f0f561f04928415f82be29041be8a2503ae008c5228069146a395c51c82bd00ca28a43928bc90d6e24cc11583669453008c52280650e4a26b692a8d829247008c7138a4486cf057c520866d0ca901a61b38023148a1adc1058089010e022c516899b115601a483c80a9879e3702034ca31147233145288b2114520d9c516899b1b4a243c4cc89ad015202ac3c887451246112c2c580690f32354c5244a31998a29445908a29145a266c42e815f148237cc51281d70092347a4d6ca2d135a2662516ccc514a20d9c716880114aa02a40558d6f0f2126b66628a5117e6337c5168b2114521bcc0348a488137127412c86e280d301940118a451cb22934396872b198a29441b38e2d100229540af8a4117e6337c05480ab0f221d1404d89ad0fa60f4c4198a31144a075c034885910ba2f0449a87e120ba473a518ccc514a22fcc66f8a2d180628c419a87d307722f24491844b1be60df451c835f1ca703542c94069813626b40328023148a3964526872d0e56206442b8cc514a21eac5168b2114520d9c35b822b1246128c0448069009204bc09680af01d6161c12c8f2108ed35be3a28c92998b1ec40af8367015602a466288090f2d33161b380ab015233143d9897d169e35bc3c84cc586ce02ac05486ef198a1e42720c7451c7138ce19d87a69a3b074468e4c3f987e3eaa716c0ab01521e5a713c3670d6d378e30d86529bc3245c2fa4da18e562c8a69ccc8d0bad341e0fe86e293d327341d74923804629141b386b48cdb057c5208089010e022c30b8619147a4ac471945958b7a2e8c62143678e4a0192053d2ab1a8101963e7898d183a34e40118a4512460d9c0af8a41147216543e7898d121e31f44c38bc11322207c4c9882513ba01941158089010e022c2b4858d01aa321452a80a706be0df45128113116e28f49588de2814f008c522822b02be290405380a50112021c04583550f4e4ac451e8619116e342c33649dd82be29043d48e4080cb2c845148a3902be29044f4809b135a01941dc87a70ace341c1b0837d144a075c4ee858d0b16196c32a842306260c54070850710663f72683c567169628e2032c06506ba0d8c1be8103018e1e9a491c9231913243c644492399120d9c51c88ab1b06112c4914c4f8d8e3502491c08b0112021c83c8023148a0f3c191834904161ae22cac5951e9d20be1e291fe8b2b16540af8a410f9e261c5e087a31c5a28947298c8c8b2b022c044808720f22c344c6890f06ce16546d08a390046291485a86b88b2b022c0448087164241e4190836714720f3c586898d115616541bf92111449165619080a9014a3ad414743679ada29442ca8de1144a0d9c6838a5486cf008c5228d6d14a20af4417859506ce292472b8a350916389c2d5846d011602240438b2120f202a405287a90f4e412c491825f067a) (ReplayFast.packedGroup 6 0x469e0a78a09234d51165728aef1ea22c04684544387de2a82a20c83f08f2146c2fa543fa76e310c4e28ad8a87b0fbc552541b8c82190ca0d543b802a05d2a1cc5ff199150de74583cc819f1fa40675435a83a1f4c6848e8a9ebf3d7c546541f887e160439093d515fa0ea42fe81c7283d50ce66f8a8ea8630a9c3905417838e505aa09c335282550be0e1800ea85b2a9c6e98a94a82b160400e84f7282950ae3018076a8532b0c56389c51581509e0cb819906c5105604a8414a84b044c52d542386161fdaa10ce310bf9507e2a58018a83b300c550537b86164deaa0dce731777006400b801512de24e43938bbb1e95506637393b2a82b50542fe5417812a06fc48b85fc882b025c20a5415831a06fc0ba5413a4820d8aa08c75b0e39503e0df808d0b0617daa06cda71389502e5a19409a7f217d2a03c0150a8649c62c19270a80b017c43f4dbd867236f284fcab514fe2b9c84f8a68a70b0c949c2524b9546492c53854038a1e10fc23b50ffa1fe360aa00caa7152a0c941c9509f8916427a012c02513654ffe9e38a99154629c420d8a5aa7fb4f1c6858a5a9f1f1a447c789c4a7f7099c5545109877644229fcc917087e02427f3cfe715094bc69788a90a7ef20fc2fa53e1a7c23d229fac43d09394fce4c7929ea7e30de41af53ef8c8217d49f6c5810b0602429e8c0c327a14fae2c08583011d4fa6039807507c54f9e3e893e5879e2a3a9f1c1c7037e336a9f0cfc921094f7e19d830727bb0aa410453db8812102c00b53d994f62b7c57089c51b4e38f29ebcd4b15054f5618583030e394f4e0e381bf0bf14f460c48174a79f01c415a4cff95d633fc55c53cd812e02542064c67864a319a64acc950f654f2e34886d0a7932b0c3488ac0a6574cac53c53c78ad22a6a9e2c93f1b4a4f0c356d3b30d594f0e5708adf1562122c52246ad8d5a34bc549821914fd417e82f8aeca7832b843a38adea77f201433e53bd812e4eee04a84129c3f091c70f53b986f60d729dbc61f15ad45f63a3917ca76b097410453b39b322b843488adea763187c56d53af8c3e2b52620c7ad18814eb626293ab8a2a11da9d4c16b032a0ed2976c01500324bb449493a7a51e1eda976c019002a06643db897717e62f240c6807102f201cc01a891f118e1e8c91c83b507ce0acc9d393772752181c0108d830f6e25dc5e48d610ad225d46228b1517e61f4c3e78cdf07a2142c41a883110aa4bb4005842d1a32039a9d4c4f91cce4c429d3c0710f4606640c683b5056601cc91c83e712ea2f044bb8bf300321f3c3f087e30e4a1d1430b871b09f21f6c03987a102d617dc2099238a74b2d341b753a380ee13bc7b053a1866a1c7439b8f0525ef490497b41bd838606f41db539f860e104a9cec1bd0192047a879c68b21e54e6e2458569095e23cc4365399867a0eda94cc58125314e5e1fd83fd16094e56122874b0da14dde00b9376a5b7246445a92daa72715ec8bd89170bf52f662d580d517b119467b08f050ca1479611191e4996f158c65b53918b824c2a9c7c33312cd4e363b587fea7171e9c19b833900894e261128b70a70f08b41b25385878a386c880d10107254e0e418938190ca0562080c5a91daa04029bfc4f70e354de68179378a6fb361c371537b85fa1e4a9bcc1c70a960c2c9bbc015003225c2817c54b038e0c2c00b41d383a640ba9bac7950f1a0b6c18f537390f620d29b8c4f726292fc61df907d17e2232a9b7c07708ea168a9b6cab11a762ad29b5c53b09394da62e293190b4d4d9e1158360a367015c8d953038c764c0a9b2c75f26c70c6c3c84205840a0804144536186720cdc4b8535f8ad239928fec74f23f947d62b491f50f654d7607c835e9b7736ec6215359a6b217da9adc57b19b64d662fa816b09de01da43fc3cf006610841a4836d04c6093c43f821ea6a30fd43649350a6af36a442786931c094d5639189eb145144c634391310cf94d4e2e3893ca6a3376c3f0534f85a60ad29a6c2250d71387e3a38e1f1a993006508868918013ef636f8fbd0dc54d2e11586ba85570aac00b53498eee1fe29a3c4db164536e61ae8db906c52d8e3458d3b0e4e2d8a47bc7e1182e23da94ac2cb25290b0616382c0a68b0cb411f91c2a68703c470c5233a46629ec3788adea4671ba437b8a7c8047008c9195237804648da91cc023247148f6011923ca487008c921523f804648fa8b6c02322d9301e0118c069ecf008c7b34f6380463d8a7bac0231ee93d860118f60802f008c00b40158046005200cc023003131760118c5c9d47008c7514f0580463c125b7c02316dd2dce0118b7280a7008c0294055804601525b0c02316c101de0118076964b008c5924f9d8ad23e729a0c76309321b8299fc023010e005400c8017267b0114370533b8ec21eb465286dd0932022299cc6890dd21aa299bc0230c0e181403b53358f4a15f42bf836104460102999c0fd0322064c8b287a50b4d4a2e345928aa6630b7c1b15067804600648334e73804619043218e72a65f008c1188c730d72147491e532d970a2c54984879b06e54cae1238ad6a6531e84985532797622512920c02324814c960cc83e2a64701b494f53218ca643348734bd18ef62f42834c023003241a298fc18d1f193c260e38f08a63b1e8c8cf50d3a1a616ea98dc5a70b56170423c5319804618243058076a62f)) (q (ReplayFast.packedGroup 6 0x194c41985270caf240c32b55d38646213a9bfcf7526fe25ca7bac33b1ee9574619e955a857b2a045718a95043254cc15e49a787ee269a6b8c063106624246b855cf8ea212443674d71960a15546b855cd8aaa194a32bcb050aaa074432b4d738e5e35ccad355cb94822c048b8535ba66e4d6aae4ca85235a29c2ae3d55f00ed571639b84ef0abe11bc3028520ab87027c0508426ab830054834440187921002adfc2f90e3d56f692083352b770ec41d7816b2b6156e64bf881f12ee30b40eb92b90cb6141c99c55b78aaa196aadac6230c4a2c144ec8832848b09143a98ed8ab67091c13855b1854e01daad7c73709de180429055ad92ee2fcc4ec55ab97e647ea94ec03d00761b4a18ac315253956a628587cea4c30b4493049a793b2269a8e8d1d10fa5569e22e872f0d5156962d98374ab4714bc8f555a1a59e25da75bcc2d17e63adaacfc1b52b3b061c0f1559b85de1c42accc5ff2425343e5488d0f15bd565e55187471549565607b91f2ab272c3c54d5591812a18ec736558f92ae2672ac6c5fd031a45b2ac5c5c915e9562607c8364ab0f1a4c3674af58af62bd2755c18d0bf938be3928e2e9c0f122c7038eaaab0b55d499b8552aabf15ec07f955eaaff206c484957e9c5f230c4cd83910fc20a447175583878a0c941c85581908245ae34a916aa07f091481f557f896612d42838556aafb15ec2ff94aaaaf74d642fc87a50e2e0ed2abcc2d5075d55de1fa8af0aaeb4cdc66d556baad6337aab9c4fb24e155c6224808ea80f501c5a1556f86462a1ca408a6eaadb05aca9f5549aa924fbaab5c247131a36a48e255698c824ba2ab3c2471c7a0c8c5a891c2a87f2f04a1f8c0eaacb0cec1db830d02e2005a946c33d2519558e92083b0aac330343f0555fa66e16aaaaec5810bee17d40b584eb00ed556e0b98b43227e0ec42fe9337285606642888614a0cf005483355598ad237faaabc7a5076d461e3af9186a8571804a15555589ea1d7438d516f8e5a45baaa9c0af01cd55461ea87d2aa9f168c2d580fd0bb9553689f9336aa970b7499b4e2b8e8e38aaaa4c4f10121551e27880189f2301d47c8554594f238f456c5543a36e1ecaaa0cc15076a0c0c159553f85ba0f92a9ec2330d7554ee2c0801902e217f2a9cd075190954de9d78c82aa6b1da43fe5533879e2a52a98c3ff229154be5788cd7154d54b6a4e94d6aa57490419a94bcaa53091c53a552799be2a4aa92caed1a562b0aa7bd413066a0b44a7b552394fa2bac1fa91b8aa431a24638551f8eb62bf2a8ec6910da5546e1df8aa8aa3317f4a87913f067a4fe2a8bc2d30e4154264009508aa2b2a6453994b51565544e0a383869b9b3734a595511a9f62662a87c33b05460edaa4cc807293154362e5924eaa174ecc49f8da50d524f0a7f9cff31e962a4a7f9cf4b1fe629fa728cab514fe2a4c5618e5114d154263d486410c861fe43b48018aa0f1904a768018aa0b266c64155038646262aa80c7a3075d512e838944aa6931eb49a454ff8f6653f64bb94fb97e650d2a7cc3e915415296a5287dea9eb53d455a4da3879e368aa7bd241075d53d65618ae729e715a467354f18b0242741749473003153be6a98a7aa9db1ea44008e7aa9d7354453449d59002275275cc33b1d7153a60ca80d2a56b0cec95a54e78c860cf40b98873280d5396128830ca9c705ac1f24fbf8ad23efaa70caed29a22b8aa6fc5f50bee143c0b58076a9bb05c41db54d595da2b8454994d514fd30ae0898c2aa9b70cec9ee8257002d53661518208a9af2bac5418ab9083629b2a6ac219171d47068e087b2a9a7255438652b5855e0eda84fd4d11496285c55a8ae713b629a453f92b5213d4f661fa93d8a9a334bc5808d3aa99f2b0453a914f158553360b8863b0bf14f769ee8016a77f18e49df54cb8eb64e8a925c99b1b4a492a324c0970c9153262bd94470b4d531e41f9446a98b354c53754c38af6511c9c98917012a4f42a60cadf14fa284454854bfa192300aa5ec36306ba0df408151cd8f52200c8e654bba96a29d2a5ccc03131a36a4a5a54b792ee2fcca594cd799ae300aa5ac2471d0952ce3e983bf19be2a12a58c3bf079e2a12a57c1131f8552b65528ad9210a29a2a55c5c5249d529e2fc94a702e952a66c18ac2a94b1f8ca52943ca94f160c2fa54a58e8e527aa51c0d506c552863d0909ca93f0fbc55153b1a7622bc2a4ec569158d526e5878d41153d526631d85f9036a1a0aa4bc0fb26d10ba627a82e8a92b187c54f5493a6263d249bb5491a6d20e1aa47c4f50c6e17d2a46c5f70bf6190448b415b872e0e440d4815aa9172b5c6388aaea913342c533548782ca01daa42c01502d2520ea338076a903122c984547f9582339c555547d80e205a404782b0a8f73e9451f5373a6e60872a3cc66d1eca2862a3bc11519892d5e5ab87b4a8eb0e1c50254738e360c143905471961e2a82a37c251041151b61a58a8ea8d70884104546983ca42f2a33c77305421c72a32c16f01194e363d6938ca8c71ffca2e85f4a8c308b41ae545f9c362a32a2ec545122d516e1698362a8b30aac38e5457866e089c9da5455854a1c82a27c16502de513c03b54478bea511c2fd54538eb21c6aa28cfb51271513e802808ca89b075c1df83e92345512e9e88362a10f0c8c843544995b250f4621544783824f422d8c5b10da5) (ReplayFast.packedGroup 6 0x26a64d491c4a6af16bc9ab571595362a244f08a74ae27005449c5711958e244c5365471a8e22b92b87c57b0bfe170c2d1570d88b62ae2b85c2d705b20d8aa53c07300ea13bc3008e35294d5c26195900ead170054b45520995222a8c90494c0ae0f116cb82cd83189a57aa8f3c11323cd5c0e60f94b4a7c3187c9f051a781fa0df42e591a6ae0336ac1ba4db79b6e2522b7fcd190226587eb0f8920adfb213c4c694b2adf729d41348a88a3330cac8cc56f992924c22b7bc8e711d9345e22d8c550642259c49d890b1702345c2c74c5588b60d7c1ae80d504163152b7ac1fd00855bceb0890e0ade30fbc640c48b19015bbea24874729355bb6393845b2dd734245808f4aadd32a6c5618abf158e5b6c3939256adcf116c35656e58a824c7ab71d3b318e225245a78c2d133a1f84a14845b1ea15b869788a96adbf2ad43a38ab8adbb4f0457256db95861d1c56356d99b5236946389514ad7f2aacb5f8a7498ef122c3938c76992332446b0558dab1a1ff298fc5f5263e17f258dc0e51635440619583bf253e0fa488056d78a8a13eab6acae7296a29fab69cb3f14d15b4656c81d714d15b3e54f865d14b55b3616e818b00ed5b2e83c8b8726252266210842305ce067c44c56a7951e1a24548558d8bfe5a9a797c7711e5d38d6a1593030be903260648e350bfa14442fb5371a5323e4427b92992b1a4dc2a42d459290a023a7fbc607266e45b47fb82d10e395b2627a89eaa61f0cac98743e3964a0b4c1f1414d8372070c0a64b3589de2cd2b63d3cd0ffd5b168448918ad871a44b5f56c1a96a2ba2b5fc48b2d7b52d45a89308ad77102c04695d18b065742988c74118ba05acaba505b8eb61cd4988905b0f195ae62fb8683287706d40c3943aad6f08cc99b954ead6b2a8c1df966e925f06bc49756b38f6625d458a951512fa2d3c4bb8bf30fa657ac745869109164a44369824714e15ac62738076ad5f14442fe56ad953654a47bf56aba0f20f1498956a98eb61cd4a7356a799b647cc0df93d0a9cf4f5438e8a250d754dfe739876908124dfca7396a5867a5532b51c7271ff13aae27a969d1d562c42b21c4f52c855a861958e2cad3f15d43108b4cad3b3c14aaa569b86565a664279638ad2f2a9c1df87d31abb35744c3508f877e2fcc460929f07221c948474a1592ea2c544be8b4f12ee091c1958a14ad2b1d24369832b11b615cc2ba8b55169a188474b5693948e580c519569188b62f2ab47c11719895a362d986d2ad17005c00c8938aa4b116ca925679acf22ac2aa6c5ed2a99581e3a49606ad132d343695687803a13eaa19d6870f7625dc5f992cf28655a1e5499685879e5352b41c6d306d6259ab40c74b107959fe125836eabe759fc96795f2acff46d4547567d95aa1974532567b92ee2fcca9395a1286559e656f94f3157d59de5558a870ad25892b3acaa315324f1c67356738e8a1da44ee8017002a00644b69521127159c604a80970ece10343fe4d63a87600646b1566f86560e4ab36ca7b296a2a826aec5691ab959aea5a8a7aacd32b6432e8a6897b30eec1928bd8a5db005c976566788123dd404755c9a53e2a8455186892b9151464bb8bf3253e25dc5f98b0d150941a600a931320f2514483456658af6598e2fb93d10b5527f61e789fca0b7416c3208564a62301ccb31505b8eb61fdc3fe93112aaa416aa78c4f729e127f619189fcabcb0064af2555f80e2557ab31c0752995579600a95e4acc325d458a8374acbf1e8c1af565d8f4603e49f8565b8caa595a4f8c58113e1596620593db00320054010565798062a7ab2ac237284d386607d8e189637037458d565383420762b28d44723e5234e46989c4abef169cafb964fa12e4e4ab26c2a72519592e180820304bd59260b98090ac8f17242d14e198af6386278dc5cf06f203e40f08f1aac8b47dc2478b4d06e5590e4f5935aac830abc104563f831e06441af563d9806296a83fc79320fe1c7ab1dc56f01cd58e61df815eac6f337c54b5635a36a2a5ab19c5c9249d58c62b491bea71f3fac9c7880caab71cdcaad562f906220cc41e890303a256daa6cc33b29b158b639287d883df002419881ef02b558ae78295f0ac530cec1da562786060ec2b12c32512cd588e16f923cac4303546b0561f917a0dd2b0ec29f075d586e84b91f2a25f00648974f7d9e0a1d7c7be4589985a22a42c488daac3349c40105617868a3252b0ac1d701cd584e54f83251519584630f8aaeac1f028c04f865aac1b0b1c3e8537f9eea15ec9bf89730e723c1427b933711dd582e63e8da51892433c5aa85bcac1355dc3f1560796aa1b4ab02cf491509580e051809d091612d2b00c48b1ed957fe4cd8c7d29e557f61bc8a6aabf711643cc8456abf30d142c74401a09a1002394c729160244aa66cc74519b134de2c9858b01ca34daaebc7392bad57de2bd85a2abeb0f64116833506b94136398904cabe72fcca9355f1aaaa57c400b4d178416345a9b8c01f26e157c63af945885c7088415282e2abdf15a454455ed89ee27aaaf5cc03154557a66018a9aabcf300c54c55e5980624a2af1c16b285655ec0c88682aab713bc92252e7867a556c9738014abc313dcaaa91872a75577e03993a2abbb01dc920819706c9576e9868076abb305ac2fe52f7866a4bdc03b55af8ac256baaebc3d9063a0a9c11682e2abab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104498a9725153e2aa430f96ef174659d2b92c41126e25c92b94d72915795c96ba89724a62b1cd435a86b7280608cc1159314aea3300c4c69751121e5d7639a89acae9738bc9b884112e962a7c9e38aa915325d6e1fa8c80ae97099cba597598e6a1ad435b9403045e089498a5757a8061ad29b8ce2f26e25d563d49753927a200469c4e6f8f5220046468e6ea6e3421c9b893c7150a315cba4caa52977337c3489180a6e338bc2088e6f077e421c3d48c5716be20043b487671f2a1f1c206837f037e368c2b385830b023f4c0468b7104520c7c3cb87250fae26346d4884f0d225b529abc22b16e14826a398a250e41390e19294b3217e390c4c6861d26ad38be20884a324124dc4a5d8e2f153e2aa4986c61f278e28bc4df8c83133626644cf890f18fa2fcc40f8d830b6a1f4c7d5850709220f449904e2f882248249b88e2f0ba60df43e587a10f464c340a883bf180626344c39751121e22fc39a86b508963a748a8530da61a17da717d20908224dc4a5d9749264a2b742b483bf07fe0cac6ac9737116a36a43488bf31c5e2b62992d32518055d461959026a9772a6c55e8ac707de310c4cd8da92e9e174c1be87cb0f464cbca5d574fa79e2a6a9b8d20926e25d3654f8aa91cc252ca9b8d2090822099cb7985d306fe014476b87cb0f425d2c39a93712aaa1adc250822f09aa1e043c5871d145237caba5d0872966409e4c6898717825bbca4e902715dd5c96b928abcade74294ba496f32c260efc4898a8cae93298c8718a6ca14b2af45638a8914be0fbc8528fc918855d1e1be8ec2ae8b332c72a973b8416408a72ace5529655bee0cd81b903cd59de3d382010d6d50e61bf8ec2a79f0fa45f8520988222d7c49e88010ed21d9c2e98f9507ce39bc54d8a9f2626296c8cb8e27150939be4008f9507ce1ea420887c716be1d9c3b48c57081a06fc5f88e6f232f20047ca87a90f8e2d7c3b48c571af209748cb87a50b061604046822b16e64f3c1045197a82e1e9c1a986b89cdf0efc1c08da30b06160404682250d6e1ae4392844b0fae26445e985670b15368e2fb85fd0a2213ecb6b8e6e97e32af45f88a5e99af15a43448cd69abb201c2e687cd28724b8269fc32b1a7d10ee19583c508752136240854f099910466ae84112df621345518aa1278e1a248cb85d106fa0dfca1c8a85210e29c46d18a98a32f2a8c4038a5b232e2a642e6856325c21a143d491cd16be55a40dc87692625465e22d848b08363464538891906f62f246028a84909b1044b7d884d15be0fa41958569232e2cfc533837d06fe48228cbc3bf116a36a45f988db1b32315c5758e2f9c5e1f42426cd5d08225bec42683e90656465c1be837f151e29ec91194b4a32f15a481d8a6502262cfc45a88bb11b622749d985bb18ae122c9708ab0a07717342e88ab114ca122c8cb8b3e909b3574208973b0d125bec403856920760df41bf908711b622d44a49439109a5452a1cc8070ac632dc33e813f09ae135421e9438a0771a24403893d25c240ecb3b52e1900e158c342867d032650ac0f1809501264b84ba1c7970f2a1ce43bc573b9aba1044b7d88070b9a1744b3b86892e8640ee81d83ff2e755d0e8e683e72e770cacb83c5690d12499ab7dca9b2e7e2afc54d837d06fe5bea208cd5d08222a8c54d8aa1278e201c3e685cd1532174452d80550dd6122c34481131a32106c8af891914e25b3611e8c2d2e760a2ab3bc32b1dd9466634488b5117236a446d8b4f133615cc2ba95cf18923a4c5a6503ba93a2ae4536848b23313bb63448a5d0ad2335e81d884c8823357440387cd0ba21734b9f8cd715be299455883e90ad2044c195848b0821335e6ae88070f9a17342e8973f19ae5c1c5594cd7900e1f342e88eed0f8e1e843d187a92d9a17dc335971f1806335c4c98745104a1e541878f789ddb1a2440387cd0ba217348438eed2cee2a5c52c97418ad25cdab3bc3bf0d125d04071834b115a229c5a7884d2ced5d0652e92071b4a2132776c8071dd95cfe52f94bf87d20caca5f8b3eae77082c5c0532593262094033530d8bfa3e442889325261a1852b56d21114b535766ae88011f2a1ea45af87c707ce1d1462b973b06f65ab2b9ec32b228252d2b56d3b32d5a2a8c5608adf15ce1c9cb8456ada76650d44c689871b523694b56856912ce0cac5388d530dda2a82b9dcd5d10023e545af87690e8a315c9d99435131a421c206973b109e06fc26c85670bf95cee4c6898f109e255c2b48abf16ce2b0a69fd2071b5234fab9cc6eb29a15cde19588db116a4a6ab95d72b152d3e662b48f491f322662b9accdf0d124602b66d73106be0d849f496ccae670b7403b52e58ad23eb67d68f48920b24142aa484d8ad21a244268b4108b61baca90939b0d521d14972573181860624081572f86fe1f2ab96c6ed25152d2e190879d16960d7ab79d0e314da432c54b56f1ade25bcab95d21114d95ca6b928a9aae4f52cc6268cf2ae4b438c5634d5d9aba5c828a7cad515ba29e48a78ad8ae432a8c57593b721c13576b908ad5157a2a7cb2b86891ab95c86b9089bf145e2a6c5548aa12e474b8c6425721a1c65c7e572949d18061a241959180ae3b2a6c55f86892d7d5c6e78286150a2e1e5ab8cc6f314f55c5e5488a89151e360454356d7803a160cb6b85fca00f2a845478ae5157e2b5453283ef200d) (ReplayFast.packedGroup 6 0x201c3e68563195a1e5c35b801705ae0a0411a51538f36454c6d4918ba6a2470a7ccd37715ca2bbc425c73519591396bbd88e90c72185c2728ac115463e6457544e5aef623a431c86370c76185c8c593c726262aa454d85df05ca28bc4df89fb2e2a2a6424594f326be40d448c8c7d064e0ca45e4899b08ae1f8c75e83f910362c1447f880f09ca11344255715868232b4392977d1619524ea4987c4ade70e043e651558b9a45528c5d77b11d218e431b863b0c2e462ab78c11314b9462e8c597a6a927049c3e6518b8ad20c94436896711b622744c3899929e64a7ca498725231632b640385631959462e7a48ab8a04f0c6c3c748e9aef65c548138ac10c2e2b5c55189d70f32337c4c690bf1caa243c63e85b50a4e23a2813d18b0682409cba654eb944a1c72813d18b0d121e6c3cc834104ce53acbdb96f11c5e409c6e956f195ca5bc456a54eb86825bca72ac799068252cc72a90bf131a00ac4878c7d086e16d28c5d7bf0c8619043cc8617231620043d486910d121e6ca7597ab2f8b1da4bdc82fd2f87406c743c7951d0e1e3abd5c8010f52005400c801712de5eac49c54ebaf820efca75979f24222992be0d21123955efe32186410d124f2455f97b12f3f1ea4bd797b8ae2b5c54551979f15815ef624597b4af7733cc53657b1802a0064bd857b990021da43fc57b78ba601447bd864b038a06ec76457b5802a006400b896caf670dfc3e357b1802e00827d9cdc10696084c7d95715ae2a5deabd7c73527a95eb616c8792ae93174c49e433f803a007c19f571586825c549e38a9b2e9a462e54f86172316296c1e787a90c82190c40093130ed21fe417e83232e925eb4bd58aa0af5b365c54c8ed70f1e29c4392898aae2b5c54bcf86172f4f43845635715af4e190432183412f3e20043d4875b0ff24f3c20682fd2e2a5eae80d905aae2b2afc3c787950e4a3a1c76b9714af4f5e9c19290272f530d04a5957a78f522004bcf87c7279e406c1bf96beaf4b15cc2478e649e47173c2b18f22af4720c440680dd0695539e39a88050eb61ff43c6871b29ce158ca0157a190d602dabcfc5692f215e6e4c38c02aef71044574979b0d222bb455383412ef55e76072858caf37104456285692f222a9a910c56b2441269601389a48d631bb43584e078dde381aa34c05128d15e6639a878c96630c8c59855218dd654829d2c56b0bcd40ce3b587a910061fdc31c863d0ff2071c04490330cda0c0c39193d50a264c1a990c371022e04549d24edf8dda3b7a910c027244135c67d28d70934b3e9499041839f4a060a358c6b1134928563788a14ad6f15ecb5b52e782e64b9abcbc6f72271480e0509202886f00f421b556f8f3655baaf1c0712bc51ab634d86aca06b124481a49978d62265aaa0c3352a814cb6123932caf2b1ba4962513b866a44ea755c6411d5509163768244a9ef01d4a7b54c38b42530aa07c1c7281d4f7619d93dca72b1a449ca531d803e4c72417c325105d38663038e189efb01c47be56678ee6599aa3ec16b28f95056a0a9298a68715fc9a1408b8afe022a97ec7ad25f9437e2b190deaa630e24a9855a38a06568abc9c54709394d9e19b9366a60b025c98251eb8a0647aa924c5a124914de63fa9378a5ff0cd497f5225836a4892845c43f2115008e1708022af230c948c08dd2af1f027c0508428af1b1884bc5c1d10ca95e2644e88490b6a1874272578787ee1d4c3f24d6b8d1235aabc2c74b049a4f2abc0c61f1d795dee208977b2f015e0e39a9554aef75dec835832515d215a46e98e55131a112c7ff8689215e2b8abc0cac52eff33ec544577d931a421c427577b952a52dea5b87b6aef34ecc46d57779ab2297abbacaa914da5274bb9c32b22823562bb8c54109a95c46b888a96aedf1e5c7958564aedb0d2cb1288a6aeb35d645635763a96a29e2925caa515522a8cbb58a7107ea1bcc92589c4aeb32a5c55490cb14d95b0e6c3828ca7ff144c35a4d458aea351291fc22b247d0dde36583769663038c5984e2faeb242aa6d1c5d12e4910462088e2f1b465d8c4039371262a5d9402a976b27fe548e02a976b2a5a454c6d496c30656548abb5c23106f65da691f9767851e0a2c18d825ead875b0c8a98da91ab1454e1f783bf119a26344cd8421253e1f84187872522a55b0e5348a5d2d86295abb2c5d106fa1f32bb1c7a9239a200c3fb830b232e1032bb0c0e3121e22ac602973b06a15d161058dc0addf481c6d4884f26a24712acec6832b3a17e26d1ce2f1b461042855c7350d6a1adca0190aa9b47368c9b88807210e5bbc5518ac115220efc48992071a7e299c45581090ba20d2c3e280d50f425d84baf572586fe1f32b77d7250f425d14baf8e6b273a5bbcbb0c8070ba21f341bf8057028e07840ef8c5d02ea1ad400e9403199a17d2bafc7a10bee17f4a1594032e971d0435a57458f421cd4bac94a70d6a1adc23b89cd163d5c9640387c70f8a17441c097592ddf421cb778a9b15522a149578a5aaddf0efcb7785692976356445a88a912d2337454954bb94b252ec53456ef9512297c0898d3ea6e3201c2e685630f9a1a1433e92e103c250ac737cb7318ba0b5c3cb4da3900e1ea48e68c5716be24f43e395690ed217342e8840d070206fc6d185830b024e240464e2f9c5e2b04b908569154610447379745152138beba593711c5e)) (q (ReplayFast.packedGroup 6 0x57e40887b11caa5dec3a2815f0d8e2b743d494ed10022d7cab48643225d1b1e3a2874715b21cd4bc186b7230e1c6c38e912f05a205c4b4b93a30b060cf4b508f09038a53a20afc7b11caa5dec3a292732f965eac0af861716bd057e19183cf0ad2057c63e85b50d8e213abe5d27310225f2c54b973b879e337c4c6890f1156360cb9d8dc0af9715a4be2c61f2f6f4aac641577baef6266cbdb87b11caa324c56e87a92f955efe89f82b2af6f5edc3d88e552f565edcbbd899b1a822a5a5e6c3cf0d6e1ad4225820b1b062f346e057b7aef6481aac3c48f2b0d5df640f8faaaef749cc2b488112efa5f14bbe9273102236a42b497b7079e243c2b48d83089642bc3e9898717823504bbd8aeeaefb49cc40887b11caa5eacbbe97beaf9753b440095692f4e44babe4cab50de629fabe3c7a929da2004ab497a723955eae3d497aaaf8b2a340538a96af7f243c6c1844b2f7d5f061f88cc4af7f1ea440095690d721ad47eb89cd18ba4f6c19d816b076d5ede56e918b8646462ca8357aba9da2004ab490792f4f190cbcfc40b0ff55df63d4977d10025eca66ec32319b95df6487856919e6360c22590af14d25dee34895d2a4e720443d88e5524e62b02ba2d52925b10fae1f58b0ca4e72a2455e9775158e35f4bba83cf115649ccb6d87352e8a1ada939cabd2eea49cc56357758f5253b440095692cb25ec43218f94aed349a45c0575186460fd49905273a4e6337ab94c40b2e41599eb8997212d1621ceb33833d02e621cab90c171256a5c82b89c40927b6102c00c9712ae43024c32196bb2e3f13dca9d56678ee60ab4b33970989ee1c8ab2cc4092cb15c1627a875d25662db40485477867a3c2489f8e5701a539664558fb2902351dc4088a2b13762a445448a8d151e5c8c54b4811ae1251dcb82856910222b549d78e5919be29944c68991121e31f440f8d832cf216d4329844b0ba62132408c5692e3e2b5c66f898d130e243c8968bc11822360c81e8c4308b60fdc408571f8ad25c763449506ae2b1f8c3ef83e70e8a3dd2b84d4772a455c165758ae50d125c1280ccac72032294c50f890f1156454458d8348ae0b5274a83ccdf2ba62632a3bc7b11caa1ea4a7688012ad251dc30b86432a0e41e400a89dd2f62005c49c83231b2e5f04ba497b4a8ef2004a768f95081651dc83c55d989ea5764b4e56e9a93a3d4cb71c3231ff1204630f856919be26344c8890f18fa207c7c58d83181643b47d288110cad5afe5608abf2db62aac1fa86eb2dc55a8e00a89dd2f62006400b912f1272231c48f9722ad43024c0b885f70bfa14447998f910c2a0ed40cb92e72d2e13ec00f82b2ad2f13dc157808caa472af456395099bb63212a3bc80129da3e5462b93db08164ecc00a97b100320c8c49c896f0ad25a8a98ac5cd0f994b9608b9476a497045c08a8b069097212c54284110c724b9431b880728865d9454c931500aa492a972c411153618dc30b8aa31542510c6cb8a989097212c97284110c7218dc403976528864c54a915443900e17342b187cd246e49429e7c5cd0f954b9697284110c722bac30b90e0a5cb212c20886390c2e4b9434493cea5cb510c20886390c2e4b9440397652ee9510e208863b0c6e5ec431c8ac70c2e5ba48e788070ebe1c948138cad2e39212e20886390c6e18ec30b8a91151241e4a2186890d225a9c4258a92a887104431c8a970c2e4b945444ca397922fcc6518d829f3308c4bb44e559caa23a454a8f9915d21a245718aa7158a300c4c6890f1b52360cb60844b15e62a028eac1d71ab234c473a4f999caa5a5c5624e5591d239543cc8f9915222b0456b8aa30822185cb908c030f522004b82898d1322264c6bc890f18fa207c4128a7d07d235842da8653062a39fc8ea92558a4e26927cccf991caa23a492a543d8d2a1a4c3448799077e1f4c4c68991121e31f440f8d8318163584a7990ed2006194c05791d511c94956208861724aa5ca43449751279f438457252558d22104430b86410c864954986c8010f5235e4348930d10021ea46468799279e5e7c6c88a68a79f36448e5530d8d121e6c9d98a7b29f21d6ca5a908f11694956b538a932f3e41e272ac8e91caa2a8c5608ad70822185c4284e559caa3e6654d8a9f278e104430b8ded14b63e6455483f519024c327ccc7a90c82190c40097c5262539567cc8e54a18336445324b4b97922fcc46d89b7169521462b48c03131a26444878c7d109e207c6058d831ac243b486083330662433432a880d03ae21440735153af1a33127ccc4111f32185ca989153065615a44278967131a266c485929f0fc64544392925515c9454e2b4869b1f5a5c7a7ccc4110c82190c40087a90fb6185c7cc97b92a12005400b83e9123e00d446396a09f334de420682fd0f1e1c94b844e5591d22a24b9487a9100235e49e797492d7d23a6272977b11d218e4553861721c22bc2474c4e515d223a43448ac52ef6185c717cadb1caa2a9a474c4e5158a2a9cbbd8ae9064a286c52789df0c2e0fa471644e5aef6185c474863b0c6e18e42728f9915464c4c344869115422a9454d83411097212c7174f998c72185c7cc90e115d53e6630b86392f4e0d0434486911f3238be8a994431c5e50f49af8ab4a887510c558935fabfe1f8a8a9cae51c5e2bba7ccc6390c6e18ec3488689100e454c7cc53518b9a) (ReplayFast.packedGroup 6 0x50ac62e831d1e553bc6341959f03c617dc0c88ef0a6f70504bf395e12ff65ff49bd88532ebe1804301942b17d65fcabafc80716863dacbed822b04665d7abffcb4305520a7cbafd55d011d3dae92083db0ac23daa429d7b52f6227748e588532b814deebfe880707025fdcb7987c70f421e8cbaf816b18ba2dcc35a953f139a500c1d785f50cd64deabfec057100e1744bb287c50f421e8cbaf816b273a39ac62e8b73028e1ad4a9f89cd28060ebc2fa922708260bf43398794aff70504af088071b460154bb597f706363144bfc860302d639b2bfcc31b18ba01dc813822f1b0e0a22bfbd7b126ee472c9579078abc3201c85787352806578466684770ac219f42e8959cafcf05044038095012605c4baf87c52fee5f9c3bc86030cd631743c657f7a15e5c7cbf49403199a4f4a8bed7b126ee006400a80172f6a2774ae0896f0ad2122c379917cafeb5d2c35a851300ed5fce119952aafe350ac9ac57ef95d62ae488c8ae4afdb068c21157e582e25f94a6657eb8646482abf4d71f02e2574495a808cae3f024c04a971eafcf05c4a66959128064ffabf2c67f0a1a5642bf1d6db1581387e4b8896d125a25bc4b086f31c3d5f864ed8a1714962c8abefc9d3141e290c59157dd9b56320abb1d763153d596eb1e81d72cb55f6e19a94bd02d6589eb1383b4afb31e5c3c682ff063d5f5ebeb8ab0aa8b2b5c53c86f32a895f5e55996df1a6a29cabeac72715255f4e18d828cafa308e4bb357cf94ca5e6454757cd92121552be5c7cf2f8b337ca938727151d5c8eb918a9696ef297c54483cf16ed5e661919210aeb70fd41b843c187822962baac3231a415cae15983b2a09717f482585f6ae470c8cb95540da81a2912b8dc2dd0475568e17083e4aab7147423f53b98d1231563758c54a4e7574c4cd4b298c3e1f8c5948d60a41b044c5ebcbd71d7930de2fe816b0c292e6611893b89023243c427858b065e0cb490641418f6239544088c3724e6050455f9775299e2b1a0a0d273102230dc9d987b11caa05043d494ed100255a4bd38015002e277400c968b2b8244bc4b7891f118e1c9c37682472ab634220a0d2731022050461b87b11caa0cd42ef95a30ad24ecc8a78b9906fa5c14b8d900f0f9e26344c3893f121e31f45e08d831f1635848768455016632145298a8314da0384358571b8e4e3d4c4ed8a4b2e455c1657293af2c322992939c811028230dcb51927315822af455f8ac72db62b0c30f8dc8ad471ea44008d78a4e7204461b92732b472b7c5758ae7276e1c9c9645273828230dc1bd88110f62395419a85df17322b5456e8ad907ea1d1c790c7272ac12e662b493b31e4249cc8078b4b0f9e24644998999131a263c876893f121e255c6058f8b1b06358422a80d501660d8410586ab2d46294c577978d065a204c47d8b9916ce1d243a5884097331384ad18b98a4e715a49d992731ea55a8e70e86c11a813c862b493b315aa2b94b6e8f211a81556e4c68991201e369440f832f065a4e548a986d2aaab0cbc4094c3790221ec472a8141066a4e8461b87a910e65dd44008c570eb64acc2b495691e22185c3219713002a44bc4ee8d971bda25b4ba497c6a7430cd415797c527421d7400b8171076a556c92053ad822e400a61bc14110221ec472a83352f8a4eb4b51801d0b0605ccaaa95db0f4e0254b82975b01e630dc3df97552c9a305418f971b281d30de19a97c52aaa02542c181732e0a5d6c07980d524860d7403a83b927461d1461b8ac1157e2b1c69a8a7498f715a463d53ad8f6239540a097c5066a0decaeb96a30b0605ccaaa80952e0a4eb4bad93b901aa0ee461b8abd158e373c6424c37986e3582aaac17308260054a0383b1004655529d6c1730b060cd404a97052eb60d6c9468f0927595d6e0b9858301a63d5c973570581de046406956a38f6239540a097c5066a2044b8296a30f4213dcbad9799012a15a4a4e953b157a3c2464283b91b9d5f163af82ad27415e6627b81410f62395419a975b012a4274a9d86171e120ee4920851b13e2120477385b4aeb70064209969d00e656f2b51c971011e0244b515705a5665c144b8808f2d470234b51572190e6005c9ed9720aeab05cc19a924106ae13bc0698f570bf9576e930823705ba4a329d6c1730b060cd49ac95d10bfa0e6c27795da90231ec472a8141066a20443d494ed10025d54ab493ad2eb55dee32196baaeb70cd43d394e90b023a94a0f807709f608ac00b942702d6190c2fc4ea58e7e3a929d6c801127a1ea495990af0eb64eb4bcc4eaf866a08acb2048118f6239540a088111d5d58662b48dec9d5f0cd4a748eaf003e08ac5b98073284e0f6c0b592f7182a0aa4209809509f64f4a757d4e91d5e507aa74c07104662dcaa0fd24100ee05acaa04eaf8e7e1ad4a0f94e90e7e3abaa74c50f08d6146cb0c541f8a1e11ac28d927112e149ce6428f2196962662757c5690d6a143c235851b24e25f144bd48118f6239540a083352f0642bc39a91870d6e08ac11988112b7a490403b941f08263c24046858301e64b9a408c47109de11ac28d9271004225ec4b8896d12c215a4bad415f86fa057a363c37b265d057e19a924124860d7c11980f900ed05063d88e5524e6057c54886c7079e1f4c4c6890f1e421ea449e94ed10021f1cab4813502822774321840b1d5d1b1e56b950915d5))) (q (q (ReplayFast.packedGroup 6 0x4a343d2833b2ae111fe39b8f0508fe05ac9cc8ef0a423488cba25027927e3694b7393c29ed711ec04b849f0742015c0a08105100e2ddc332856108fe3dac1f382fd060e1e3c39290272fae4844b5f50279e0a1ce481386030b064d62908d3b3195632ec22d93c51336263458696e10fc1409e049809713e21ce4047823b27b93dae0a086650ac2024c40395d1023e3dac30186730cd6041c0a396f29ed75ffc936816b00ee0c643c7830d2b463b4412d4ef19eea27c404746658126201c3ca82fd063250ac5ad447b820a0504332847a9ddb0b7ca954e0f89262632655ca8f17a315a4a834b7795d62b1c55c8ae5152e2a0c1e7832320712d6e77885d10cf9199630b86370c765a2cbda97b11b2e277223dc3a1020a0504403866516b6104c04a817116ee1de4b8f93a108f6503c04695af28564904b264b77866a4dd42b09241076a4a8416a942b2af61d0a5adc141100e1994bb2833507420414ae88d5116ee2d6c429855d1e561d7477891632856040ca7b4b77866a3bbc3c792412b7a1d0c8b182df297919961d081050282201c65596f3070254b43e387a10f461994209809502e217dc2fe942b0cd64dd4ba187790e320b641da46658f4657446a886650e8a2d6c5bb855d1e562f447784cab8742015c0a08105100e17443e687c50f4232ac1f38413012a05c40ef81c30bee051c30086032856041c5f5964d1e0a0ee416c878f0e8a4af40934cab8f4632ac6a8c31f059e0b641d74cababa21e8c332874516b632ac5bb937699571574795867d17a350ac011957896ef5704b458d3513b92d6e04a97e90ef119969ba8eef0f1e157462a817102d6570400c80172d1627749bb90791e0a1bb4ab3896e874305044038da300aa0e8430b86370c76199418d8b5b06f61f34146866306121e525adc141100e368c1d086170c6e18ec332831b00aa04145ad83e7244e4e7c18190270f2a3bbc14487250a9e198c16f87c500ee1e8c0b583b5077235445bb8a891d8e38ea5bbc569195615a47078a672dde29625adc31b0c7618dc4038b5b0f8a198c3ca87971b0e2ddc144833b16cb0b7c11c4b5b86361e8c5bb90271dde3dac3d19147076e0ab48b14665af6a5ec44ee937707ea4d7a1d0c141100e368c02a866501260c6c1d0837b051a0a3c9cf8251045a57440478679a85655721d0c6650636024c0a088071b46015408283a107ce489c9cf90270f2a3bbc144854f05be50ac3a193590ace1e8477687c48743199418d8093012e05044038da300aa041490887c5074205acacf86791e0a568c5ad8d8717a20a2416f942a96b71e542a7866b2ffe0ebc18687a5064208f42fa84d916ca2b0456196db16b52d969d98b6515d62ae4572845b0dd64e6a5b2d3b30ad2236c45a91c28cf30c6c0a088071b46015481387970e8a1d7c5bb866b0f4a0c842fa84d90cf22b1c7a997ee8cf319e45618b5b957e2d9454446798ad20fd433c43a1874249b4a15802316b549b6bff95570bed0e8618d8807204e1e5c1828b770cd60e841d9521186361e8c5bb90271dde31547b5c16b00ee568cb0e4c558f4248e42fb4b778126025c1828d87076e0ebcab682888ccb05044038da3020a199419a8d7906f61e843e68b7708265744746822d044650acaae8939004225b44b08f6b0d1215a462a4b77812a05c42fb942b0cd60c74ba146658282201c6d180550cca104cbfb855d1de2180ca15831d1e560b5416f95a3051249b41d746658282201c04a81710cca06e45bb877924224dec341878d0f2a0b6ca15537b8ac219acac8521182e2201cbf287c50c0650ac3d1831d0f1e40ee16a95a307692dde0a0866503720f9c4038da3020a2ddc39c8f05285638d4af186810ace153c7764b77828219941f38171012a201c6d18055020a40ec3d087a30bee38d418e82a72e861e3c1da854f0cd61d1416e87cd051208f45bb8127824e2a5a5bbcb77241b2a248becec71c892dde2b4975516ed40eeb8f8141100e368c08287c50f8e40ec18e828104f650ac71a8b43299a503c3d29697041140ee0a083e702e2201c3cb854f0cd617dc2b38eed9dda2b0455f971d15113bb633c8cab86462dde52c8a8715222a3c089848b08b61bac86946798cf22a449088a668cf3201c81d97071dd919960b88095100e368cae897e902361de40e481dd228e1f14337867929325644289878c820b0504403937b0c6e18ec0828b7710a61994655922705fa0c0c628878f0e824bda655d17d02d65cc462e94f700ee15846558c50a2fb0cd460a83b724820be462846658c76201c1c096f30f8e198c332922721570bf43ca4b77820a05049bd863b0c6e185c40385d12eca1f1485587a122fa199491382fd0f2a31443c7865f18ba05ac2fd940309f627a600f8fd68ccb1e8c332816b16e654fc4f446658f461e848a383b70c060aa42fd94031fad04160a0937b0c7618dc4038da300aa5dacbfb831b18a25fe4301816b16ee0ee4b1387a3067a1f14082866503352dde0a0937b0c2e201c6d180552ed618ec31b97f72a0235445bb879b0f3a4834a838a88a41b0c8c52c8a91241a2a4a6a8cac7152e35445364b77a9760fd45bb8c82a97715a470794bb14cd540639a9186a6f7050440397e726f6025c2ae84132ba25784bfe8ef10c02180ca158c5d2fe63cac1c082cf05b254043e355e18aba201c6d18ef10c06) (ReplayFast.packedGroup 6 0x26145a1439d820a145c3d58f9f19a64eec80c81050f563e7c669833b003e145c1f38b6102e24f0c2b38853112e120424e8b7510962f841cd924107b20e742af831f19f21b6c3c84cf987721eac36f874504120d5495e8a31158e2bbc5728a6d0d16044c5a58cf897c30cec00d83b503fe52f403994271cd9212e752884b045618540cb941296eb006c1bd822317c1225e19d81eb07121eac36e86e30e8a07f410183b507720f6c5b992bd158e278c50f8aef15ca3d4c3e8868b16c626344c98811104a225c5ba842090a73e7c28b833b020a1eac5b093c30ace06e40e181712032334c00f83e724b20ed414882a303fe080c37186df093a1d14713831f10a64ffc3f08ec9abe62662429c6b70ef6214a713c7ab0dbe1d1437184811d924c749ff8c7f0fc2389c4cc87270d16534a98ec7ab0dbe1b8c35c86b7097a1dfc14452599e6639b4798c0731e6140667cf833b020a145c1f387ab27421d641578f630dbe1c740b5823d0e4a1cd41da83b9263a2a5c57283232032496298ec7d126be26346d4861f215747145464c7f98fe2b527cfc1050f564e6c7cf876318ee1b742fe849b2c913e7e28b81050f562d840b8939907ce4bdc9e194170bfa0c8419e808d08861b7498e86e30e8a42ac9e28f9f27ff2a5c5778ae50d165ba27cfc7e11f3e58c44cc53c58f561ae435a82770ef61f1a9ccd39927da57629ccc1050f564e645b04beb85460ed24c2d6af17d5214e3d587c70f8a007c00d885320360e044c28253044a130c14453c3820a4bdcb50539b8b02160c9be539982e25c7c046858327312d86776808916c21b7a9ccc10525ee1eac2fb85fd1e66144427b861526fa065c19e962725cd34b6385958f0fc1145eae881050f56145c04a80970ec646c449186dd09360244b7a833b1eea094c1018ed1076e05ac1dc84811aa23a443928c5d2b462da42b38d2d158e2ae45418ae508b63304a224d2d8fa626344c38c7d17824e6469680d506c20df470e8d1914c54e666428abc8a2f574408287ab0a2e007c19d8cd31ed6005c3ac8171227e0ec41db81ff04061b8c24e939900e60664736539987ca2f841be8e8d823607a40e44be19d863a3228bd5d1020a1eac5f0937d0b024dc49a884432a7617f43b2816b0dbe185417d851f0a2e1e429bec043008a1b8a9b8c5f50bee05c4776909f888601125f0d5d12fd2427c3ac8f050cda28640b593eb17c14d467c881050f561b8c36e80430eca361c2c082b302e24bdc79983b29613126c58452f7866a2da2970c33b16d13e7e55f8ad5275e274c5078a8f1f3e54da713cac315b20fd45498e2714d1473655f970515a9471e1918a8e93932b1c55c8a97150629b44e48ae4a13f5744bf48cbf0032005c022909ea157548c544509fa6fa51e2813c49726393dae36f82570406537499f4c7f95ca187c63f8d409ddb1b8c6c386dc88231eac24e89850821214e24e885316e131de2a285410db9214eb7a86e2909717e4736850f27fd104624e80430dc5041608281410f52200c8c98141020a18e420887a910061fdc3a291cd0816102442597752ad2315cbda93db00325a2c00a89dd18ee25ba425c141020a18e420887a9239a200c42995691096174449e4853820a050431c8411239a102c20487a910061fdc5bd80552ed6214c2a2853f2b3a3bb430086032856160cbf94b7b86fa2dea776c5fd074e1e9a425c40b08120f9c83c96591096472a728c48b238d3576b6f8ab28ccb201c6d144e58a821332142c33b2aca0ebc1db82d929c504160a087b109ca050408285cd100e158c3e68665050a510cbb2863725c11996776863b03721a12142c665028204142e688070f8a1e8c3e685631ca2357431b863b24a23dac76b82852fee1e543cb830522c6568c1d74e51900e4dc431b863b26a21d0462e942b02d645540c883b08ccb050408288070ac619947288d5d0c763bb691390ab082539469b8863b1ca119960a081050b9a201c3e287cd0ac619947288d5d0c6e49447768f6bade604fc8aa86010bda48e2776ced7050a5fdc3af87949ca35e0c39a935099770b549464c5f8d221c325adcac7152e29b4425c3cf166119a6b13928d0676023a332c63b2fd1197e19e8c5e820b05043d8810509cb1394425447f997619a4558447b85220c321d0cab115be520453d41079ca22b82082c141100e04141d0847b0126041c19a847f0ebe0c1418583af077249042b0860116b6185c40397650cbe54b223fc141100e04141d0810708f611fc17e83030cc932aea85950496ef1744acf439da4820e7401185130bf11996777878f24824bdc94680711dd911fe0a086652482158419a88072eca11fa332c335182a0ebc0b5817324c252f223fd52d012e127c0a088070cca1e543c6861705f211fc1d783b90cbf5f5cb5f865f197619a6b8c8ade8cbf4f6422d909e820f11ec1d08105020e1d143af93b316ee5f5cb5f865f197632aa32fd0271336324a083c47b074204147b5865f07ce0bf41818b770282185c02b88070f2a1e3c33486630e4a5bcc3e287a3020e4a341dc935f8fc63bc65f787d08cbf3dac23d83a100ae05044038ef10cd2158432f8663012e5bcc3e287a32542041c00e9572820f3d0c0a38e6b020e0654b1352a18f460ab47514ef188f6025c24f8141020a201c3ca878d05f20c6423f91630e86568c289851d075e)) (q (ReplayFast.packedGroup 6 0x1edc4bb88a92e3251b27f9caed0e4e2b8a256d7070f6e25dc4be8975185a2fcc454888d162a51b4b8c97451fe65cac5438a9314de12b41b78d3b082e09c2a36d3e528d95c66b8c97458dea1bdc53957198f7625fc40f972b151a5c6432c572b879e2d5ab8cc975162a25dc5f98a9306de106469d5707952a54cc8ff4f33a66e18142f6829f0632159479983b296df18e432186410f5a3784ba586b92dd23bb4b5b82352be62dbc9074f6fa0f20f3c7b75705927e307435587bb04322a52b77c49709993e3698f84fb209601cc7c656e98c82190ca3c4de19bc2534e3d488010ec2534ab73c2550dc1534ea6987f70ff2190c5b04e799cf24cfab6fc33528260f6416883b4adb71ffc0df904b23da17f2b6cc49d0db95b1e3ba96c6ad7f1ea4b5dc8010f8d5abe3b08b5ead4315ec00e833d02e65aec08e8b430b3a034ab26c40b02e23a32b24cdb7018156162bd9584abe719043218018abc70f3cbf550c7879e2c3419190c6abc3351441855af8226447cad755d98b965cbaad7c11322ae2d34966559d8c821dc4b215591802a006401f4db783ca063c0c985a697ff1a241919309043236da4b5c8732ef625ac83c817317fd563e41882131a8955ee75b8948aaf31a249864de190023782ab9c3e9262555c62cd974a9cb303c42d44e1b877e386c8ff9101131a05f472c556d8b96559e1be87caa5b726345f98c7d25b63db2ab2c3bf2abb262445a50538b8e2f1a7afd087131a264c455882520a63d7aaabc5cb070141fe4f89595011d37866f087a92ad24d4c3ad8c570ff2190c31c83e720fe5a8c49e8e870b960c6c8e5912f20f2548e0eb811329170c8ca45507f8f5237843ad87f907ce315c31c86430c2e4d4cab4857b20fe53b4bda89dd2b82122c1238dd520f20f3c77589a923960c3cbe154e3a61a472a83fcde118ae18e49a9905b0f521d6c3fc83e72ad215ecaab830305fa41fc39287391e0a4cdca9f955f0b4616ac06a85cb2a4654b434494e3253e29c454c930d14b5538e4c694e3127e295c6da8a58aa7f20fc3914de18f5255a46f049c18b9627028cbc37b2be937866f085cb127937869a9953f1bc21ea48cb97a72f8e277400c8015002e44bcbda811312de231c48f81d709161a4498695c12d465eac191948b07ce0fcc3fd86170b7a3bacbd28e6518fa15d449a92151699522e1b88c1f243d4c368c1879d0835465ea9f8de10f5215ecaab91972d46421c98687fb0c86472c897931307d241f659f8c1f20f94c3620687f5037e39c48255197aa7e555c9a987a929161f1c1c091970ff6185c32189dd26264c34aae5197881a1fd48cb548baa7e555c3a293531bc24ecc23f948b286955764ee91cb2f6a4c4cae0832b2305555e3d48b5f0ff2190c206553f9bc21ea49a987692f7254de17e8e86aa5b2b5453291d51541548e5338ad723aa2a8aa71c98d132621746d488252d9e41f4bb1548b931a264c6d296d9104a522c533806715455306a608aa29bc315ec2ff970f0c723782a6ed1bb076552362bd948d23e5534e3208c4097ff19045ff54cda306122c3cc8d18a307122c123811323064c22a5dce2718ee17f2a4cc33916d11dbe3b7920ea8f31274776547796e23f5c11a807508ed503e63b84431dd94f162c084f71fb54f0e3b78722a77704143d58b6327762004bd3525982e2102c3218093012a5dec5f08581066a17dc92c8f912e554eee5b181050f562004a76956927331d8499f4f65803e005c24e87771ec94dee1be8a309ed70cec00b93db0eee3daa9b8c777011e125c36e5351ac7e079298ec40925f940663ba849b0db93cce011879099f33cc4799957298ff024c046833d17c12dd66698016939352744e44b63873a185c08287ab1c4e2dd400f833b19a6005c31d8171038e3c241db92b51ed60ee414882030e8a1b8c240849d19f2159c80c92411d4a355c63f8b6315dd40666ab8ac727fe328c764c9190b69355e6e787de99f3041497b8f331e62355a5bac1050f560e74713861727364bdc76487591cb6214c24093a302d62dd467c937d09ee1c6c39292c9293a2a5c7cfc5b51dca2c325bacb6116ea4cfa764c1050f564e6c97b839d1f3e024c31d817119f24df47648443213a3e4479982b323553b26082839d1f3e024c0b881c70f564e6c97b8cf90c76389c30b86dd0dc64d443a282590bf63fc49e293ff1d921f7a7cfc7ab1c4e2d847cf937d002a261432f4f9f8f56389c00c864b0eca2d6c40386630f29389e2a3854b0db933e60e281c728ed2f86bdf83b696ef1744b974b758ede0ab4391865f09ee01125adc2ff05f61b7a331c6630cce1f124c2c301060a1b7a208c99919250e761ce81050f56104440387630aba31dc3ca878d05b650ac341867d16ee17e24a5ca8f112f2654532484b952e26545364679927e1abc1a2884e8cd75eec5634411873a04143d58807109619ac00d801f0676334c00b81710f8e1f142e685d126f6104424e86e304060ed41db81b907021a0c30092408cd70e7408287ab10964e6c28b937d0cf24dc4335953b0886225a335c8070f560c643358cc6912f04143d5939b073a212c28b937125ee201c36e8eed0dc61d143b28171047a1e9c190894b0f8a1994337811b03920f9c6908b5a8cd719ac3e2484b900e1eac3ac8e5b10a619e44254853854e1ce438e484b8f8a173424e451782e6) (ReplayFast.packedGroup 6 0x51209dc13b1bc225842bd83970bee17d49da94c3107e517448b850f012a14e42d385dd29a25234a70c7a329d2505403b831f02d21e44359944aa9a304eca5b548da79a518a9dacde102761fbc799413b8af60e5c2fb85f502d604ec273c57b107e502ca6f8c5d027b08a435b413b8af60e5c2fa85f702d65fd46f0857b2a9e0e5c2fa89610bee05c4aa3816b168612b409e813b074e3dbc273853900ee4ed418e87950fd631baa19c6e927cf1bbc55853b588fe50ca7b7c0171edd04f63b39673002e5a2c9f38948827715ec1cb85f50bee05c4aa3816b168612b43ff87a30f6e47cc2d18977212e04f409d948d09ce14e4aa4807705465dec1d7971b2769523600b968b27cf4b3c4b74b198f6e0fa458c49619bc215ec1cb85f5012e245c04985f72a9e59944a3c769012e10240b597ff0ffe1e8c1d795a307ca3cc41d0c3192e310e5e31c8641072e18142b293370c0e3784256864312c2419c55b8aed15d21da418c83a109161a447438791154e0efc3f6872518ba0b543ea8ae3061a2634375894692c312b431c8641072e18142b29337056e181c4b0876906320e843c88c5d1e6753f43db49618c72190c32086172be6277400a97b5002e44bc377848b12de231c01a891f2d010e8631c86410ed210247994397874218e432186410c2e12b46f0857b072e419c55383bf27ce443c9c9846d08ea05442b289610e4a44029f3cae9156e2b8c9f386eb2a9e112ca704397895a37841d086390af60e5c3f794c3272611b423a86390c86190430b948d13ba0054bda8017262644bc24586ef12de231c48f87b30d2225dc4be8975169e5a5486e548d8c7219042b289610e4a31743598169011e506c0c5833706c5506ea2887b692c31da43c687910fd20c6403b81692cee023a3f7c57b23e6168ca2385dd01f65fd21cbc3a11bc218e430b84ad0af61fbc225939302a2258456f8ab115c22a8424586ef077e1ecc4bb897517e6230462290dd253e339c381879d072d25864b08ae713b6285c5258ab5154a353c374848b12fa25d44788b15188a437425790cf0a564c3a4b0c72712c2353c5accb59267125865598aa3077e1bd4a6847efaa9e52da1d0c6390c2e12b46f0857b074225843218de10c820e8483386390af61fbc719910f1fe211b4938808ea21f15ecbba496195da2adc5718ff327ce2adc57486eb09161a4452789df2a9e4b3c22589191292443c8678960a7cf2ba457186eb1fe6122c5768691149e277c54a9533161a53844c68987089e31f46d290dd12c3581c2de43a192c20e843f7c7ef0fd21e8c31c86410af63f4c3c6873f18ba05acb6d948c8743190431c84ad1bc225843f487ef1d0e190cb61844b07420c6c4ee97b50dde506a4b0c6390c2e12b42bd97971fe24e4c938816b27ce11b423a8e33123e01dc4b7897b12da231c01a8961056e1bbc24596819d2e1edc08b8975183a437486b87492d014f9e2bd8dd527cd0e8623f87b312fa2d3c4bb93b307424b3ca4053e782d6112c25686390c8619043db897712fa30b45f98b4f2ce65eac2b2807708f257cc18c87910e4a343c99c93e69a1f343c57357ab889611a479896e9127225bc4b686f51a5d5e5e6f086390af65b0cbbad1f30b46177407d8c5d0d6959ce3b496732d161ba44ee56db8c8205ac0ca85fb2c4e57cc27d56c38c7237842bd954f095a190c32091f30b46177407d813d02765dd42b280772db648cc18e96c32ef55b6ebba85650f6e25f45a7897717e659ccb6d977b863a0a3c16f8790aeeb1edc4be8b4f12ee2fcc03a8f312dd25f4423f96daa9032b9c55a948114fd5ba619d801705524f6c1d756dba7665a141d0541586f24cbaa07c3c5152119b60b7904a895b15ec256866d0bfe18e45ef8b1125324e340df849d011228b2336c4ad0ed619b43d6857b281e4e34a0a8eab2db1503e256876b0cda1eb46f086432ebe283451c940f2dd15b1e40287fa895b1d84256866d0af63f1c3d687ff2d8e2d827e3c7ad012a5b6a254c4a901192dbe2bd85f5012e024c48b9664895b2dbc3b08de10c72190c32086170cda4cfca2f84ad266e0adc7e394fd0f6e2adc57186f9150112b632186410ec24cfc6f0863928be1eb430b866d281e127437082fb095a11e48a185150f21503e02b857b003a503c36e94470bf610f42d28175273a553c1c185dd030e05127e3c2e529fa1ecc4ef8a1b149e2adc5768adb15c61a2ca1a898d132224fc40f84590caa194cbc681d51f8d590e94f8aa114e25e5c542545f8f5a1ddc9074b6f8f5a19043218f6516de11b4b744cbba8be2a7a336c7ad19761dac439975f2c864e34205866caebf1eb432086430cd95d569f29685ad0a34245494b0996120062b52c4092d4a023aaf0cd4521ad49ee74a95e09cf349ec2d14cbb8f5a15ec65d8f6b1cf21904321953ba7ea3bb27b5c46d1c663dac3d34e79a63a510441f90192a7532ee3d6857b1cf24c743b087ff08164cfc80c8cbb2e5617d265dd33f0af64cdc7198cbaad0b3424b425705956e2bb45718a811fe61a2c68486f92e0a263265dc09102e617f429c85410dc2096418e879105c232ea80cc7ad20315cae3d68c769ed70cf49be4e798f5a378430b86410c8618e47b58b6f0ec239e499f87ed1e6612b2b8cc5650f2112b62bd954f23e603543d386df16b628e4190823d095a1c943c8854f1fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd491687b29c8753ac35b49f5816a02ec4b6c75b128f214c9ad44e78af6586c2fb41ef8d265e9205dcde1016a190431c875b095a02ec7398ae912da4dfc55390910c86185c2bd81ef2a9e112c27394f12be225cc4a3905b0fd23a824a3c83f08f21c7c28a8e4283df2ba44b68ab709162a9c24f8a95128e07ba4b6cab70de61bac5408ae306361cd47e98790928f112c5538ae9156e139c4a3898f2859251e47884af0a9e1e443f7c2f90e39139e392873527e62b8c5a086890d5107be1928ab70916293c50d89df13e2443c57186890dd639944a3872503de4fcc5a0845883df1c9478293f302f22d04355821b2b1d02ee25680b50c821fbc22581ef0c86185c4fa9401072e1ecc4be80bb11e20054bda80172d26139a1cbd4330dde1bc439a8c7314e502eea0083970dde02ea1cbc975162a25dc5f9857b016a19043218de1095a18e43f7844b03de27d43ad9091230a2a6494f87252be225b419c80f70b4e17741cb9514817718e430b897f103e51ec4be88f112ee2fcc2bd80b50c82190c25687ef089607bca0089f50eb642448c280bb0e4a57c4047833901ee185c2458e97095e04242a780d30f2217c4adf40bba53e26fc05d540183de02d42568ab328021ecc37d86f514fa31ac56f5401895a02d46f086390c821d6c84887ef08964614551864313ba2b5c4fa81ef0c2e1bf42bd85df12ee25d44c08c1d17e6230458a88251d2a4a7c39295f1011e02b419c80f70b4e17741cb8a7d15460efc1f4832b1efe08fcb5a82bf11320e424fac4ad016a18e4320875b21221fbc2259185093e15ec27b94f113ea17ec392815125de50cc3d98977185a4ce49dfd10115414bbe8808aa2a30b190c320861710e65c84a0395f32f6a277448f84e7918e02ea0f7c0b50c8218e43ad84ad2122190c30b84e7230a4bbc0f753b58f6e25dc5f995e4a5df4bbc3db897717e6579a977c6ef1b994a2e187842883df177c4eb8a13148e2acc56b8a911546503c4ee941b0f6e1c944bb897512fe307474a95f111522304622881f011e2e1c8678fd9015a0b24418886503de20328c2d4f10e4a506a273c6390c86190430b88732be6139a3f7c0b50c8218e43ad84ad1bc2424424f86430c2e15ec4f8954f09ce1fba848c607266e18142f58f050aca39e638f881d859e1e423f7c49f13e21fbc40e94330f6639e4bda94510e4a251eaf889469cf31fbc40e94330f6625f4478969312fe207c4ba8c4512ee22a45f9849f13e2514439295f1128e44bc989801520f25a2cb6583c91fb2231c01a8ce72256563a4a3c947011d390e17c8790928f15ec73c91f2903b15ec295ca9117b22a8a273c8732e4244bc00a97b513ba41e4191891f118e00d4377848b0f6e0f3c4bb897d12ea30744548b4f188a0d2467387991e161b4c16481ed2bc10e5e07e93f1103a4fa4118847881771bbc3d98975188a25f45a788f109163a5c8678ce7095e437405d81170f3214acb4440b58af60e5c05a85ff0bea2f7c0a88de11c86201427389470aba2a9c48b83bf06560fa4ac683930ed2230ca1d8da90d0235642e28a6a9c8715ec1cb80b50bfe17d426c84ad1c86424440284e70ac2157448b955f2b1a01dc3a294e927661edc4bb897d12aa2d3c8c28b67276a2b9a8c2cadf15621bbc63850919c8615ec1cb80b50bfe17d45ef880509ce157448b958d0ed250ec34085c50aa5390e1cb894701692dbe1f98b4c928f2f7c0b8857b0bfe17d440284e70ac2157427d954710f31024a9a44e7900a2f7c2ff93bf0d061714acf41eb84661d0435e413ba802424479a40b5895a378409d80b503d621e499b82b729d2139a44ad6c11ab257f454044e786822adc5748aed15b6293c50d84e715c521e61cb8de10af617d42fb954f16de530c287883f122e51742d380950a721774a708551881a518a0f5cde1027602d455384ad15da2ba43488ab7152a0c94a1696fd131a15cc6d48aa7152a0c9456d8a4f1436277c1f48e430aa24c8205ac13b1bc212b45748adb15da2adc5278a1b03d6181c99b82b7016a0d0427394e915c5139e24586eb1a1226344c8893f1b4a207c945952118925e343a5874925de21e458240b595da1a4452789df152a54cc66f83232fd6263442780b5115636a46d285731b823fec10584e716e62b8a273c48b0dd654846248749169907ae1c4813b1bc212b45768ae90d222adc5278a1b072e15ec2fa85f7168613640b5817109ce443caa78ae31fe62a544a386eb161a419c394898d131e148caa48da91b4a255c0f58c710e1e1d2c14d8ffb112904eea4691850276338ca685513863a08b414754d1a66e53a4a1a548da96e461609d8605266e181c6f094d10b3616848c28335248253dcb6f941306be102c9ce822d03ca015ca895185827653443029337072e15eca4687b7262211b44bb813d17e64614b03c1730a2e5b5c2fe85390f220b3c16c928ca9a3378409d8605266e0e5c25696070812102ca6892412ce64c44b5b86bcace70cd43db82b712ee25f44bf8bf3169e207cb3b94332cf64ecc55a8ae109165204b398bbeacf71f4c68487cf07a62ac456a968b0e565e346e185230e965f7ab3bcae71a122b7ab39c23d063a5184116828906f20152b03c4ad1bc2534419a924129ee0ebc07e829f05a20b3c151805524de36e2a68d74b291b59ec3db53b5956a5484570496180ae) (ReplayFast.packedGroup 6 0x2d41d0846f272605a403b831903d63fc43b494c9098a033c3ca45ed8f6e27d44bb43a181760e842f683392b2a03dc99b93312a7917b66f080bb0742190432180150ed2007400d86170bda181c99b96a518ba0c643c8854f296e2eea2f6c0b50ed2007400d857b03d647cc07a944718ba13ec35e80750abe4d8c11a43a1817602d42bd83a10672565407b958b0bda49925ddcadb152a42fc55343a18c82190c05d80150742006c00e96a5016a37842bd948d28b50e8632080bb0c8600540f58de10af602d405d83a123e603547a641eb803a05cc938833d08120ec479884fa8177190c32080b51bc207ac225847308ca02ec7398087002e2eecb4580450dd255244ee40bb816a07ac237846508e602ec32186411bc21da404783372222530ca968607266e0c64998879122e63d0c26390bd28b554b63208643016a11bc232808f2222530c19b8de10af64e4cb199071289653e41af41eb8176190c32080b52abe54b4af98087002e0114ac8896f2a9213442af807703d6190432189dd1bc239ccb45958dab42353aaa4c7610dc154b605d955f016a54b4a9acc5d18a554b605d80b52b163784a96910f28b537162a794fd0f6e2b6c3298dc52869443e204910eaa5b02ec848d1f3016a562c6f082849e9b54b4a3187b712ee25fc5f988612cd23d34b67428581aa0a146a1caed15b62b8c535865d259e216a142c7b712ee25fc430967d259e59a205dc6430c8202d46f080bb089611cc1428e7317765a2c374939913b90a1605a80bb08ca11cc6f0808f050a181c99b85ed0b4242448b98d4328b753ec45a89770f6e516c553550f863209441108286a1231024a87428581764e4c0a880b508ca023c2398de1050a42448ddcf33154e3fcc8805091a726425c3b480b50c8619042bd96e902d6568c1f283191c373dc42d3428581764e4c05a8465011e3fc42e482852991350e2e48f430553052485e805107050a1605a85c90ed2190c3208de108125ba40b582a92b460f948b98285063209443c88383098e030205dc6430c82185c05a8de1017639ccaf9912f002e0114ac884d10a9e1edc4bf881f0ca512b63938b028177190405a857b01764c2c62986b91d4a5d2c2e4872518ba4cdc8f99097237617ec27d801f046a4cdc8f980d51bc212b484397070f6e3c2c4bf83bf10c25b3a256c31b212e03546f0857b08125b6c1d9838506420c046a19706817715ec05a80bb0bd612b49d98de10b0e424479989df14362bb454a8aa715c63fcc68483252dfa15cc2ba898d1b520c946ac8e1aa9ab48cca7f5469a8d20e0c0a4509181764cdc18c85eb0bda1da405a8de10af6102414f954d21220ecc186832117be11241dc8023047a12043c884bf0b520354a6a946d152a3fcc8ff54d5a4162a3aa36cbbf1e3e2b9aa2dcd5914d5132e3b4831b051a506426587ed1ced50661438983061943c691987bb12ee22a4a6a92cf1ebb471ca3645a5945643c451344ad97be329412b808e8177190405a8de10af6168c05d84ad23e6172406a91bb031217ec27d801f08863d742d2852b152a2a9c7f9882e8a5714aca2d86e92a593d762bd85fb09b247cc06a80b50b4617243b48de10812589c7ae83210f460a4418094192a6a3fccb8355358f6e25dc4bf88a912aa2184a3696690e4e1c3aa7cc223070d53ae17082df1b7953860289250a90f521caba4897912e2a3aa6ec6430c82005c3b98a0c96b32d643d94a198f5a1dacbaf8cd114314cc60119330a94f5674b948014a91b172472c5485812a13d47ed5467870a0a1aa28d4070169128625084cca50f421ca2892872d9d516ea2d946395b62a9c8ea8a6aa8b71ecc4bf88612d9e2f64a28ca8d0cba2962a0dc7ad28c6505c206540f8a82110c82554078af6591c2735401881258729f9c0b50b92006cb505185881605c489f4d438f6e25fc430897711520a1c146820b008e0d346a18a589ebb197c7ae5111a4825ba2887c3352a9942462f693372a1e5a927aec57b0b4647cc2e4909729b933463d68cd09c87110c7aa4e258a0e194a5efc4970891225ea7c889693eb2fccb2145a58f5a3892256c07308de02ea1d0c0f10b92169205dc57b0b4644448f940b5874202d43ad89f5095a02ec6f0857b0bfe2f7ca53880516224a6482d958d20ce510439a9484874302d43ad89f507421cd4bc18fd30e3a1adc3c882f914490e866f084ad016a02ec3ad89f5154e15ec57183a1012a416c7ae8607266e181454a942d1e0a15944c6879111560c745088a808743378425680b50eb615ec7218607266e18147828eab0742419a721c0b5017627d48484dcdae52419a256c0bb016a15ec25685ff17be2c4494c85f509de1d6c82d894721221cd4a428e42895b02ec05a875b13ea37347ae84ad0e6a5e0c85794e91e1a1adc38e951f2aea52145124f5d8af6025482d8607266e181478290050aca1e4416782d905ae2c7c6de808c895b27d405a875b0176424430393371e0a12b4802809709ea3d724bcca2528b512b605a80bb13ea42443038f05266e12b48c2910f131a5a2c4bc89dca0b74a642fa85f709de0594782944e9b9b02d43ad89f51b9a1cd4bc18fd30d6e1c743c88a25063627326e6c9f520b650cc6e6518593ea02d405d875b2122181c99b8f05200a5794887d467016942462bd92992882599282dc9f5095a2acc5488aa315be)) (q (ReplayFast.packedGroup 6 0x2ec05a95c5019e1fb428b459d870a0f7c3db897712fe2fcc4548861250e03540cd85f10e4651cc1808725283257222a8c1692105145e05d81750192190c3208de10eb615ec85785ab01aa511c07a84f7011e57c41558cd129ca1c94142c52b03d505d605a857b2c8d033e2bd8787063257c4a788077011e03d42d540c98c86190430b8de1016a02ec9bf88732e42529caf9912f2b2201143db84d109a625fc2a785c9103e34048e540bb8192033c30393370c0a02d40ba84650b4201046f0847328b602ec06480cf0c0e4cdc30280b502ea11942d080411bc211cc2cd857b050a1d84a2e87690ece17f498f943b14423a04a68898d1b5230741f584e5a4661ed21f5c895154d0a1605d80c9019e181c99b8605016a05d423285a100820a142ad93cd0ffe1e8c998970b0f210a1605d80c9019e181c99b8605016a05d423285a1008215ec825828501263f1c0b781b5011a3a0419b822728ae4d3c1b142858af611947c6904b0b42181499b860703ca38c46b190bd26620c642638790808302d46f083352482504cb6f918506be08b4113817303ca0e1c01f8041217905d606793370c0e03240ba8c5d2a7905d66f08175016a0324ac5945a82eb02d4064958b019e181499b80bb1bc20cd4920918528020fac27281750ece0a12272d3112a790a1619a9241280205d42ad828528264cc41d0c2d70f210a1606a859d09ae014c18e87910e4a33d43db8d4282eb444400c90672d1625bcad087b6819f032405d80b50af617d42fb9633019e245c04a8097050a530c2d384c907421544a618917012a02d423784731bc21e8c0ba83872cbe28248384175922e025c04a817502d24fe4111944a82eb01dc0ba822d063a006c93743a18af617d448b809728350a166f0857b019202d4b1980bb019e11cc23783352816537c9208227050a0d8a1a2cde102e2472c833912f0cba0a8e61487b6819f0324aaf857b017617d4bfa9091019302d40648473017637842bd82a329860d143b0945d0ed21d9c2fe931f2876033c878805121790d1615180b5019211cc87880c9068a181c15194c3016a119405d8de10af60e843ff94170af64f347c68f4c874303242cd86070546530c05a846508e602ec6f0857b0f5a033c02883a1012a156c7a696e509a90e862bd904b1f1a3d340da90bc827704ec56d43459bc202d405d857b019217dc0a882a308e646ea151c0b50192119423980bb1bc215ec151945d0ed21d9c2fe851702e23dba151c0b5019211bc239844b1bc202ec1518607266e16847af83a11e9a13941f38409068a02d4356c7ad124513966f08385016a11bc7af933708ca11cc2bd95d12a321ffc2f787ad09ca2eec2ad854d097a5dec85f44e5870a023ca8790be874315ec9ce811f067a40ecb0342a3817602d40648473089637842bd85f50bee245c2a0972b02e205ac2ad939d0742425c15183e7068b0d1456d8a952a4629aa1a2d3b30f6e25dc4ba897f185a2fcc58a88611296343c3748d2f177a2a4cb3483452da50a8e2bd94df28160a8c19d80b5075e0b8416c8e1a874317247a684d501aa01446e292330f6a25dc61688a90d5a3d72064c3a1266e5d2c27280c921e101b656d8a95154e29aca16806d214543c66f0945a89cb0e8499b974b016a17242724f45a81e17f2272cde1019215ec2d480d51e66371209dd533027629aa064c0bb019202d49888c528193032405d8de109ca0e8430383eb1e8a1d9cb268bba9e8b378405a80bb07420fac272860501923d7c7a243eb816a15ec9f983ea9e8b0e1499b86070af62eec2ad90f11e8a0402878c05309a2126485fd0bf152a2b8c7f9953315d2540c54050bf8f6e25dc5f992332eaa33da7a2c55b063a5dec3c884c32b460b7c16a854d050e17bcaa396290085139606480bb016a15ec2e484e50c0a0fac7a2817108163d7c2fe92390ff6503c3c084cc87d7145c0b983eb0bf93d1605d80b51bc203242e484e50c0e3d127afc171081648e43ff4f458b9207945dd855b09ae133402884991e8a0e0c06a811f02913d166e287b712ee2fcc4548f5d24665a125ddc0191edd13962bd85f50bee2d0c0b8954707d6005c27d80452b22157c7a243eb8ab61392064cde1017602d42bd809701260e8430383eb17760074064904b02a24f447a691bb18ba1af41058f5f29653d360f285c928d12eee1f583a10c0e024c05d857b1fb65fd46f080b50ed20e8404980bb0af60fac7ed860702ea503c5dd80cf28b6172488d40cfa9aa033a5ddc7ad0db90fae1d09337063202ec3b48de1016a15ec98e8409053e1ffc18687a3047a5d2ca0083b900461e442a78bbb19ee2b6c54a8ff314d6075c1f54bbb8b9216a406a8bbb1b8b2a547f990c697771edc878897700a222a42698f5d090251b21d0c0bb28a1033e7f981ea8177378405a80bb0c82190c00a83a10ed23fc40678dc5221e11cc5dd945a9b8b11bc9c99271299205a403b831929d63dc25ddc0bb019e03dc19c8de1016a0e8423986410c8600543b486170af658cc99b910f06324cc46e28790819f378405a80bb0c82190c00a83a1019e006c00e96a508e62eeca2d4d3f85aa1e425ddc0cf0c0e45cc05d801b0c82190c00a801d2d4a0e842d0859b016a3784a348109296e2a5469f8aa693eb09544f0c051051107ae54a8aa715c62ba44f08a80819f190432180bb002a) (ReplayFast.packedGroup 6 0x2b8a256c4ad0682132c5768adb154e1a2c42844cb8f5a1da4265451792ea311485d44cb9d96131e5d790ba88f71da420481730cbe305417c92410abe1e44011851324e10aa6020945f055211ec5718a7b15621beca7f447b895a131c55b8a810df211ea263d74529fd12b65628ac315362afc1df8f1e88f72adc7f9845b2dd62bb2186cac515863c7c55f42a98812517c06780410c2e0aa41868ae315aa29ec55885690df61ee45e5897512fe311440f8e7f21750c360208617019e517c20482a9061a2bb455a97452a490c360208617019e1904a2f84090f5a0aa43218f650ed254ec1868ab708b6383c684430dae8a15a419a93eb0c2e1ecc4bb897517e6311480190bb02121204186817301a6305406a83b9192a116c9b6430da7d6023c3738449060217c41db42a9958a271c51b8a03157a2b0c55f8aab14ea1edc34597450e4e25dc4ba897f183a3c2c6af8c2d188a3a541dc82c7041e11648678c1521ae00a40a88d4520c20454197883a819f1eb432086170082033c6699371020e0c341548769210e11ec2568ae320d62a3a256c4ad15da2a4c7da8a7e895b1a2c0f5c56903d511ee84382a9154e2a94550868b1f390c363d68cd30636095418689f528cd0c363b4898304720c3416f87ed0f1d0d1655393c7175e16d2083c01d008205cc19e8cf92c4d033e02087ad0c8619047b293eb28be033c02082a9068a185c843838303ca041c23d8ae3151e4424532447b8d1615a47ce8d2314d5079602b80410baa190c32080c103ca061c0c78073032646cc2fd96871e850d165538aa515422a647f3868b1af50aa65628a9b157e2a247da8a74819f10241548383019e041cbe787271ada5c12067c0570baa03040f28187031e06448d980cf07610aa65628ac3157e12b454442859b5231f41b78c97217507ae1f48e650f3e120445e8c9f0dc105d62ba879d16de4c8208cce85153d033e0658f4281931b7c12b8eed27d6125c9c540bb861e11ea05ac4810dc1022e56b8abd29e62aba036cd611579010605a80410c722014acc404180824cdc05d875b0c0e3c1480295ed019e01b40ba81eb011a0f8c38e8a251b7901b6020933701761d6c3038f05200a57b406780c91bc202d4ae2896d03d60234a2794b701161ffc1f381b91fba0464036408b954e1e8c04583e900d904662e480f10551022e08c808a83d702ec6f080b50192033c020896d0eb64cdc3038f0503d64014128d3b520cd07ae2ad84f51cf101062bd80bb01921d6c82d80cf1622005c6f090670f6e25dc5f995e50af602d40f59633017603240678b11253217dcae2935b02d60d1406a804083d715ec05d8b11019e03243ad905b20f2378483385f702a21edc4bb88c102ea4c4cab98c6682eb02ec064896c819f02d405d95c5019e181c295413b952a332c55340cf819202ec3ad8873012602d4ae28de10af64a642fb93d1019e58ccb3285a703d605a40c5808f1e820cdcb2f94f906c5033e067857b019217dc0a880bb253221cc04980b51bc22a9c1f482850275033e05a80cf0af603242fb80bb25321d6c0ba887308e6112c04993d102a257142bd82850b4e1edc0f5897712ea05a46168b15011e225caf8872526724bba0bac093012e1eb45b0938c819f02ec43980930af6598c064c6430c82185c6f080b50af603240678e73001e44bc00b959117f6472c07e85c91b6e051a067c0bb02ea02ec43980c91bc202d4ae2875b0af658cc06784cb00e203fcaaf85a708e6131425d878d0f2a39dc392830f05f60e1c5168f3f07723c2c5538ae913622a02067c57b019202d4b1980bb2b8a1d6c3f48f41019e1194047833901ee169c0f5816924c907ae782807706323dc2067c57b1e8221cc05a85ab2b2a41fca2393711c85032605d80c9019e05d699b85eb1ef9032605a80c908ca11cc2258de10c86190430b80bb0eb639cc83c933f002a44bc00b89dd2d160c8c79d88c7006a247c3db868916b22ef44bb8c1d0e5e1cc4109927b11b5033e05a80bb2b8a1d6c0ba84cb1c3202ec3ad80b52b8a37840ba84cb019e0f7c064846508e6190c0f383850aa2286404795f10e4a07ac73b831b04a2131c14641eb8bda07aa265cf0500ee0c643c742ab8f0e1fba0bac7ed019e0f7c05a80c908ca11cc321864101761d6c6f08175050a079c2658adb154e145c2a88973143257c415594e50e4a07aa28bc0b508ca0a146f08a6b0eb615ec7828f710b4e03548ea44cb8c8602d405d80c908ca0a140f380cf07be05d43f684731bc21d6c265855114321672265c0b5017657142954285a6863864b15808e82eb57143c383192be201dc0478e1903ce1542067c0b501921194239844b0c86190430b8de101761d6c37e857b0bbe4dfc4399721294e599c4b5933f225e27744638035123e353c79d868906460f3c4ba897f16b22d5c5c78c45103e1cbc39890cd20c2084c41883e1101a351424797888193190c3208de101761d6c06480cf0c0e4cdca6e8ff70bd63c14af68f7d0e3e39cc0439591144a0b3c1449068819f03246f086430c8215ec44a80cf0192378405a80bb0eb615ec0ba8517060e0bf43ca878f0e4a1cd41c285ab0b46035426584bf145a0a1228bccbd215e145a067c0c91bc2190c320857b019e2256739907917b24c4a067c0b501765714067852b9e0a520a28bc5ab01aa14aca3140cf8c86))) (q (q (ReplayFast.packedGroup 6 0x8aca0f40ab95da1a442b48a4f1436277c5718ff31a12403c4c6832f065a31f4408865f10823314055415b8c820104295815b112a1da428b838f274e145c17289bf13f628bc25687b70c3a18844bb88411792360c225895f215e2a924afc7b712ee2f246c185690d2211444b4844d042d0e3e2b48a9f06561edc1f4897712d2423c56c40b7816e0e3a0adc6410a56010417285df12be3ccc37e815b0a2e25ae4b586e912db4e9c550496b8ad21ecc4bb8bf312d650743d989771792360c22a845d08b635842b48975188a43b4310861d181625fc40f8b1512fa2d3c5f98c0322e228bcb17881b1082036c47f85b3842e16ccb22496b953e2b543448f9a92bf14ac0208895a74e2a6a295c6410082025c0648873081222543b487ff0f4214ac497894b0d6a245c28d8c369297317439f816b18a924be04b926d0bea05ac2a8c9172fe914ae43982e5276614ac44c86ef0dd2290c56a89d3141e11463db897f103e25dc5f98bc90aa23e7430e8621065e0cb4582880f0fa6276422883d12c5d226667196768a5721cc9d9856905ca01043d9897712fa25d44bf8bc917e62d3c622881f2cee4a745d2852b14962b64a548ae108b61174bc6917110365f8448481d52b6d14ae2b487b312ea311443993b312ee2fccb3b897d169e2e944bf881f05ca14ac4ec88971a1218843e987cf07a21cacbef4897a59e2b5244ac0c9081221cc320804105ca2af456093c909961da43ff87a30b621bbc3788aab14ea3a9462a816b0c872dcc11780768b631edc4ba8c45162a25f45a7897717e628dc4e38643151216c446d832d065e197c66291f710770dac369465f8c42477a2d8ca37138e15cc2d8952902ea5054248915714bd190e1e78b0d220a2e3a320c0c90f5a4bf43bb85ed860e1b7a2eaca9b077e1edc195830d211e25da2d9c6210d1215a42d981150da62d3422a9788855315a43d98975188a43b44bb8bc918162c544be8b4f15ae28fc54f8ad505521a242da91f5174a24ba1c7c3bd08420ae41c7459d8b02110c7ed40c98082190432180c90b3a4e64082459d8c86190406495f3225e185c739859d00825ec44ee8017002a011401f87b712ee25d44bf8bc9188a207c6c194f30ca6112cbda854f09a1167606487612ebd15462b48bfb19f61edc672897712ea25fc60e8bc917e6311440f8e951b061f4c830865301ce141c1e88fa8819303243d497b9008204143d486430c822d82074c56912ee25d446d8c450d2a42ec9729002819301040748617019221cc72a85df02b511ee409895e82b71bf40ad847a8a2f338caf544ad953e27ec5178aa30f6e25dc4bf85171792207c248848b1b065e34329881b1c4a5f3223dca9b077e0fa43db832b2b5a25dc4ba898117e6230458a8c45104a0afc1c883931efe07d48288898855300f456b8491091e4c3a074c041019221cc30b82a9158a2a9c2b48c0301d2261a154c0c90666120430b84c705510cce3d68e5a85531dcc439804115360efc78587250e3a0c0465240e9988a2c542da83e90902436451640cf847a3a12064c64100821da406481050f525ee4400830705fa38843708e87097e331a064c0c90082033c72a86170bbe03a40adc7b712ee25fc28b8bf3103e57aca3d84911792302c01e8bf305ca595c6c187d31c4a4334bc6925c81d3271c51b8a03157a2b0c9e48ac115361edc1df897712ea30745f988c1188a3a5494f872d0e5620c407488db0b6a0ccc19882a881d321943ce85751a8a0a640ad40cf819e128c064804105ca185c0748a1b149e2bb456d8ae9158a1a442b484ad152a11ec5718d09131a26444878c7d103e3e2c85d86532f1a124475d44ad95d2293c4ef8cdf131a264463e8fff103e12b485d40e98082033c25180c90c2e03a423d87b7099615a49d982e512ee25d44bf8c2d17922fcc622881f181642ec876947b2cee12442958ad915c2433437495a722e25752295cbf317924b3c56a89d91b061f4cbc68e2507a25f7a265cac31582563455f447b8c86190475294e92222507a074c7b70082185c06480e90ad2033c25182e512ee25d44bf8bc9188a207c60590bb200643b4a3d847b1b06194c32a8e250a4e15540d08b12895b0ca4193915288f72fcc2b48ad715b22a342478b0d12d23bfc396872b06520c9c58e40e9938e28dc5018abd15864f245608a89079e1edc785897712ea260460e872d0e5622a462288251d2a206441c883110ae229407489670b6a0ca419382a9891e2032074c79d0aea35141a4834b041a03a40eb92d483d71a4442840cf81920b9430b80cf03d6277c50d8adb15d22adca79891918fa2fcc49a87d32f1a0f440c141eb819e010406486170f6e25dc4ba897f17922fcc622881f29ea022c85d8d830f9e194c6b08e251cfe1cb492a41e5a8662acc083c6f515bd033e02080c90c2e2b144e38a3715864f245608aab0dde122c3db897d12ea2d3c58a8c4521ba1b4c67390cf0e9205d2064c0410ed2190c32086170f5a033c34d8cd31dda1b7c240823d03ca03249b88107068a421c15485170f6e2a5471781ea85532b1454483e90f6e2c5c8e241e5819e1eb402086410c863bb42408cd327d628e430b93f505521e9c35c833506a60794ba785170f6e2b6cb0c8a6a8553190432180cf0f5a3bb49fa8cd314723f5a067c7ad0082185c06782a919a64dc423d84ad1e66) (ReplayFast.packedGroup 6 0x329205bd76315ad02ae055838f0192010405b8e55271a0f9c3b587ad154e0cac84788b5194102de05b80ab071e056a0d2c4f50f425b24391948500360ac20add3cd034a1e8475540b7815602dc020838f112a1edc4bb8bc92eb902de020838f01561bf40ad87db0bbe175428b88950552225430a85690f6e25dc4ba89811792230458a8c45104a302c3728a210cbe0cac1f48e832b86474c1b8824d04962c1408a8867016e4082154cad50dd20aa230aca9f137e27ec517931315421edc0ce86e912ee25d44bf8d2b17e6311440f845d22e228848da861d07e22c14419896b21991756020838f015603243d6938d0ed60f9c2ea86df047a18541a0861d1a061eda30ec569137e27ec5178aa10f6e25dc4ba898119ca2f2458a88250b66360a30ad08717cd12b6101825885531ecc4ba8b1515ae2a7c25682a9065609341b7438f8156056c0648041071e37343b884f516da4fb49f785fd1f2205ac59a8076871f02ac1c784518ee213d45b693ed1d550e3e1c7815b0156102c02096590f6e25dc5e48d8308960f9c4c0882523a625d458a856919ca005400b8019123e00d446391b5162e42bcb33438f81560e3c3d087a308a21dc47978b1100462cd4add4451871e0324055804102b61d6cbf487a30f423a8c153935925da2cd430a438f819202ac14cc75b0ffd0a160fe825e81b720d441888131616045489040ab80820a1406d8ac515b6114448c8ae914422bb43488e55129224cc45a8a4f1436277c2ef8bd1152a02ac14c898d121e360c22594e90d6a1ae439f838e85331a443e987cf13b230a41e8872b07e209343a588330dae240c24585552b4a194a055caed0d2215a450d89df15c602ac684874b131a263c487881112ae360c47d91eb16cd0a16064804101b6114445a8aed158a18741f382850682190455383bf180626344c3890f117e358450d89df1ab20cac1c98391201205f405882991f61190614280c90c3a0f9c02080db15b62b140ad845112665e3446585df0816419c29186410ec21eb4388464195da15a45278a1b13be2b8c7f98d090d1626344c78811121e255c47d88411b06474c7c591eb106a0a4c387461d8f5a46a2142c04101b62b1456d8a9519be2634487903d0ad25e7445595330f5a032422889332f1a232c45a8a4f1436277c3b087ff07ce0c8c8e2828506da017c019861d204111460208ac517922fcc6c187cf08961c9435a8ff281b701042ef80db08a1132e9d38aa488a322cc173ca9b07d2190206dc2e7099627d444c93b30bbe1edc4bb897d12ea2f245f98b4f162a311460586e501b61bbc3748ae115aa290c3e9845113b21f3c1e88bd881b71edc4bb8bc918162604412897f103e25d46228b1512fa2d3c5f98569174a225c32f8d8319ca30dc5258ae1236a3e2c8b8845b134a036c2d9d1d3162d036e3db89771792360c22a8bf322e215a47c58a4b19ca25d4622865f162a25f45a7897f07e241b4bf0884111f2036c2d94c3797e62f244b497851a121f4c01789d9065a290c1e89020912f225c56c45b182d65ac2265c04115821edc4bb8bf3099616c43788a75008233ec3e78a890e4a31ca2d8c04115824f242d8852315861edc4be8b4f2f0a25fc40f897717e62af45018a37138e56b4614c7d30f9e5e341e88da08b63010456187b712fa2d3cbc28abd02b65ec492c833b0b61132e02084ca97b31cac41a824d07e21d2c5ac42e7808203242ef87ad05ce1d843ff83e70c8222ce3db8977194653f2388c9230e210b9e5ec82e7116627d63db8ca312ed22ce0ad87610f5a03243ff840b267e0f9c4fa8ae10f6e22cc37b86f512ee29a453f8ab51792014424c855b216a13424fac76102b61eb406487ff08164cfc291856907ce1edc45995ad12ee25d44c08bc917e62c5462288251816570c61b8d090cbe1f4c6b08cfb0f9e0f4439588192fbe215c0738115065e4482173c04117b21eb406487610ffe102c1f3815b0f6627d44bb897513022f2458a882518160b9c52594a91ac246d48e98a93162e2b84491933f0e2340643884b1797e62f242b48f8b22e2115440c883510ae085c1b88b3f2aa50b9e3d9897717b2328c17347118f5a010461442e78f6625dc5e48c0b130220944bf881f12ea2c545f987ad01921d843ff83e70bbe225c6c189d91a121f4c6b0978d0f9e33ecb898a4307a21cac2918063103220d4bef88ff10ae47ac58b82e70f361a5c34c916922410b9e4c0882512ee2554017871101ce0b9c77b4b17962e0bb41979615084d30de6848ad497b31eb406487610ffe102c1f3804102b659643db897712ea2fcc58a8bd90ec21eb402089230dbe406411e91c5151230a66ea8b7104564e6a5ecc041179b2b0c6848abe97770b441594b598dae0dbc247821696af20ec2dd4a218922288258bc6ff1f392c4e1918f9c8dcb00f401c86e4961720f440681151d1d288630e90ba94330fa455249f5807a00e48fa498384a646c24b9c45b1929257e32e8a5e92972adc22d8ae2925f2af45858ad482b701040ad81050eee03245af46218c422a7a320c9c7146e2a6c56183bf0f6e0cac4bb89752b5a3c2c4608b150e561cb483783928c432b6456a8727220114ae04993c5011d12b61f48a9e82b70b9406480410c82056c56d8ae91caa2b1443984090ed21ffc3d080ab12961adc4978bcd0d6a3e4454a851b071f)) (q (ReplayFast.packedGroup 6 0x2abc51f8a0b139e22d46d48bc9119a266c18a8c83182e3a4c7c08b052abe20cc55e856908ad25ee73c87ab0f8a201c3e5837d14c6044c49e8add07ea2f1c53c897b0dba39cc36f8481087a125c222823d155e16a402496ff01aa1e749004e798f561f1440387cb06fa298c089893d15ba0fd43a287e1133636a463e8b3f06ea1e7411e8d1b0dc525ee3d587c5100e24f456e83f515aa25ec3a287591e422b624bdc7ab0f8a201c3e5893d06fa25ec739ca6302262b741fa87ab04ca26344cd8c831f024eecb2b497b94c6044c56e83f50f561b7c11e83751b52266c64190c529322da419b897a9cdb1b7c3c88b5b04b130d61918c349cb30f3c8ff4e55a27e395c1d84e35a28a2a5a61ac3bb186a33f25f5ca8d07ea34424fec33b17d50d2e5728c1d1c6a0c8c57284a31b4a22ac4fe92bb079e2bac1a583490d121bac06a820b04322a0c67f87cb22b208f43d082870b4e0c7499b4e438b9615fc72c49fd95ca22ac1bf89fd150538d65788e318dea1ed2717c90f158e128c711c1a5293a162a70dc23300ed38660fe8fbc99bb22ac66e8ac69c1f172c8a64489890a12245834e09a1ea1a5c3994de1a2520c9c3998dcd8d32236a6e2c3cf2415357e3d587c69a8712047044d2f8886343e63b84fa9a03071432347e592ee26643f287b715e133e624b846709a132866b08ac4986f1e94224464b8d12357a323c6470082192a614c01d023d14fe29f854b0d092e660598185163925c64b885c708e6309c76a822b1a0525c661480ff00e22ae461b8a6d194233e46808363173208ac54180491a1e4c6499b818d15ba075c6818ed508da25c40698109025a217449a8f810ca9340e2be8d029a1f16b42d3846d1a0715fc4b84d01985230dc5368cf901fe01c403983b92482301c55491490afa15fc1958971167e08ac45a86b717e658b267cccf9185232846374cf98b862b746148c3719a3325c5364ca1985230dc53680ff00e21e949b0846d2abe16ac56993190ae227d456e4c298f461b1c6148c9f8b8e4ca2614cc2917dd325e569857113e9319e9928aa8986f5764614c057029f03fc1be85cb2666053a5f7cab914da2a0c3d58aeb29ae2f9e3cc930c898b2f6435a809705fe13143c64bd98d6a3cac3cb84c5898a3f4a5e8c56b15a52f165bf90db02092e7e1dd8b3096ff0dec54b832306fe0f3cb884b358f3a0cbc19685bb0cbe331258bc33506be490c07f82df00ed27d632789f49623193c9dd949d13eb3e046f6494b95a62d8c474c57b25ed21e64258a6d1b52233479a487399062fbca594711879e0fd466f9207173e264a31cc041153914ae911929a88a308f437043eba93a197a173c32d14a10a6e14d870e834b2b1cb868ae48157252c5624041808202aca698104815702ac31c82e707d6025c3b88451034a20143fb43eb8a5602ac31c82e70e2216c4020887910e623a454a8aa706561e8c562856915d2422445a96c107d62a049978ae30d125a6243cc711015618e4173875b0fed21ce29582e710e63732295c2e7015618e4388852b012e1dc422881a50fed14ae1738711015618e42d8887900821d6c3fb91e30ffa1e8ca7388971c6a50aca658089081a17dc18182fd27aa05440b487950e4a14ac2b192ef041250cc3d9820b12ee30b45bf93be912f1ce45e2878e90f302ac31c875b23c6214cbf8486784661ada2d8c7ad1c4515662ac8ec485cf02ac31c82e70e221d9c3fe93cd0e2202ac17387670aba219c9ba871105ce55a43b380ab0aba1e842d8831d0f29132e0cf817b21350b9e173886720ce1c4444b8aa706560104562856915da21e457486912d310b9e58880ab0c721c44b388b1105ce132a4b5ca5b19ba2a1241dc22f16e50b9e588871110ce21e402080ab0c72177c173896b0ff61e842b480ab0c721edc4bb8bf3259e57ac41d89690f9e158c19587252d721e5c55086b705ae50aa4b5c0410bbe0b9c58b874507ce15a43db897712fa25d44c08bc917e62d3c58a8c45104a302c87695c313ea2cd4348896b12d12cd65f995ea962f02ac31c91e30ffa45e420685fd0bee505c30197f51e6521e6388887896232c443888867112e2c5c45945b1815618e42d84b1190ce1c4443c889716222c5e05586390aba55a43b3878d0f2a1e8416d942b0d0617d42fb81872d612c4602089dd2f62006400a80170d2215a448f88c7006a1edc7ce897706460cbc5e48bf313b227d442a8217091e47dc0898b0b81ce35824fac9d90f9e25be395872d106925ae2b4821716b2123c1b591f69167006400a801712dd1c1e38383909133076421345b1a85617d42d885f6912f02ac31c840b02e25e9c62a87a10c0217da43cc0ab0c7237d2433c0ab0c721c443bb804110ce21e45628aed15d22a9c2b486912d3521e643380ab0c721c4444b87690ffa3a2c17e8878912f177c02080ab0c721c44433877705ce225c3b487fd05fa1e542b187b7107715a4348897712fa25d44b48b4f188a0cac54c86ef091620ecaac489795461da43fe889585fa0efc43cc0110f1d1dde3d687770fed219e38880ab0c7221e2388c80501551906b568a8481935d3c644858a81570104055810501925aba30ec09502363a340e48073032639b230acad914c62b541958d590d164502018ca9b1d8e00c4bbb45d59f8a039a1c7c17120950ac63a0879085530cd41af415b84a6) (q (ReplayFast.packedGroup 6 0x251208cc09b01920e7408c937b0c2a124c53690e314b5185604d80c9073a04649bd8a9f0c2a1d647394493ae9e3a0c8e684931552019c19591bf1195124e30f9024873b0e74208c56915790e769e390e306a50466064809b0f560e7409081031d0610445058a3f14f22abc55e8ad5125e2a7c1df832b0232230c466899b07220e4c211949b182e0bc42654119953e0cac51f8a0b139e243c6d48c7d109e163c08c93451f86472434680af0486204c08b884088233a0c30f8c431336266463e8bf30b6a120472d9434873b032404d87ab0bae25ec74191cd0926120472d839d0c3e310c4cd8c7d27fa3dcc345841089275d3c741810306ab187c6218ba32175040e0d28aa922a2313460140cd8c5242ea064c7ab100e35e4064801f233e110c06687590dbe09644c28722819b1eac4038d790192007c066919f088a1f142e185cd0136040c97b839c819b201c3d587610dbe096418380cd0cc61ff21a9d49d00823ab2081c09b0f56201c3e285c32eca257c9dd8103278e0efc2b48ac3157e5ddc8648d3a82071eac40387c50b8635e4064801f233e12044af93bb2eca00c404d85cd0fb6103c1a9849b0886007408d83550e8a1d9400c8d4902a2059408183b9077e52f45508a5b15320c8494d845b12350d563ed8e83233e120436f823d04b20d542498b5b131a0efcb16878e92bf1eac40387db01361f142e183531af2032400f919f090200742e697651d5a39b468387450dbe08f412c8b5b019a3bbc3c7854f0e4a458ca95803112be27d43e84e6d8136201cbb287ab1af21f142e180c9003e467c2408ead0fb60d4c00e8e6d0e8a1b7c11e825916b63bbc3c7874322c60b84a9594bd1d060c848a08cea9cdb3ab43ed8eab1de20fd47364ef19a3242ec3148a6086a703243d588071af2007c8cf844506a61f1a755c3f51cf1341e3cd83f50fc2266c6d496d325361a2c532495f877e2a8454c8a71278e509437c845b21a503263d588070f8a17346bc895f0192341c3d588071af21f142e6895f233d3a361da83af037e489a4afc49d26d6025c4af40c98f56201c6bc80c9233d0eb658883ac9cf32b1c7638abb135e39b65d187e088233a0c195879f109e22f44cd8ceb047a35bc370439d95720694541949d15de2aa45728f530df20cac879410388222fcc4608e9d1cd903263d58e5b100e1f142e197650136006c19b811b0dba1b8c3b087631b0e08f4064863b073a103c081836307724fa46878d4902a239e4741c3f5229139e667588b517e62304b378e6d954234ec5524d498c7617e433781c899d73dfca12837482075cc4081818f039103263d588070f8a170c00d833701912c465658727159d25867638374875b3ab45658abb14ee2b3c1d68aac8b0b1584bec43ad8d16116c37c8cea819316145b4409b8f56026c00f822b0d6e0eb436e877b0f8a03242e685c316e103263d583ad0dba1d8404d923f04561adc3bd87c50e8a2dcc392837d066e1ae475589611a9203224b0c59f12e20d8c64983b91de10eb62408961100e0eb24b0c09b04561ae419b86c70f56334c00f87c509764dac24e895f8ec64dd21d6c09b04561adc39f8725247e0df45b983370f56334c00f88010f861dec36f823d0406509c1d680ff12e2169c1b190c5077216767788c82875b1ae422587ab16e2248c0648e731d1a2d8ca0981631f0203541d683e70fc6266c487885d0b26257a064c44b15ba52745368b110191026e04d8e83087a2bcc3d58e790d6a1dec36f8259047a1c9440084811cda201c2ce90db06fa19244b0839d1d1b1f3c4fac355131925864fa89609d071eac36e8e8d233d167673c88070f56026c78f8e6d0bae1f0c400801d15e61ad48cf80570e4a317439f877b01f2057c36f82590126192408f8145039616747c08e830caa24cc4988bf31782320c94f8aa89d5b15a47564f1f88ce125c579919e9cdb39e44038801013653a452a846d0afa01dc35a8ed52abe25c43bd85cb1f023eec2408e6d190539e604d87ab1af21f1c8cf843d088a1ae41a9c35316d139b64cd8c7d0b6a16f42b88f3c93eb27d455d8a610ad20fd4b7f49f58c5215c42da8c7d2a092586a4e8a6d24ee3462249ca5b278e5bfa1aacda918fa034452d93c71a310346a988f7e81371eac9be83390d8e026c3e2919f06aa171c2e680d086ab4dac24e80cd04b246c2068c7ab26fa0ce4363809b233e1f1c3e28c8d29d2175c75280770976126425f90af0d720d54066801504b2058465294990ace160caa089f4819b2d6c663409b8f564df419c86c729d2033462e80770d6a11c428a8e6d0ec61d9404d40cd8f564df419c86c7233e201c3d5937d1d420ce43d385830c1a200406880cd018e159c363849312c2079c0cd83db13e925861be937b26a225824facf812e9e5edc56e89f514d9124e3d5937d1d420ce43d3858301a2031c36380950126127412c88070f565d1c30688011f0253a436f87590ef61adc35a844b097639e486d8355033655040e5974f0caa124c49a4ef7812e0c7a765c7ab0dba1d8c77643ad87b60eb275dc065025d3aae3d586dd0ec22b7474686e3047a1d943a283f504b248fc1be8a6302265c043f04e8d9af21dec6394e83847a1eac00f843d092e126c57986b51fa629e412c8c5d0e7e0b945ad8cc710022b741fa8e8306ea0464089815f14c53a0e56e83f502f2) (ReplayFast.packedGroup 6 0x1aea4adca3b0082294a1a1cbf3179215ac3e987cf0b160b2c0c2850b10622064031885711c6256c5e68c6701ce0d0c5b38e0911b5319e00580b3256d2f365e4856b0b16142c46c845b089a1ccc5b380e7016602c446d870527492d9e5e4858b0a1640f46f0880c9413002c05893a5221627d629784e292cb146c30848458b8643f21d6c0ed06fa0dec064809b0f56124c4228ad515ba298c1d68c8b130d211624980ed06fa0dec06488450c2e5abc08c90c525ee24be554832b141123a62b28075063d211624980ed06fa0dec4228a6d008220043b08a610ae223a44c6899118fa207c2da86530902153c370937505f61e52474c0ed06fa124c5368761127a200404d8a650f5634243e7963d14d21c9419a8c571cb62cbc3c684bf088a5e4a422c49301361eac0eb865512662fcc49a8c7d1eda2c9c24087cf1cb61a7e7a980411621124e076837d0136211430f84931c9a2992249c7db01da21141bd81190d3e0df406487ab25621f4c68483b91906266c4cf885d1b52207c49787590dbe08f42498e8319d5124e2e38e2101da48dc1be837b0192026c3d588e9066a006c07b857f092616a42d38fd10a3624de038861091d30cd436f89f5092e5bd41b180d501fe24dcb34484581da0dec3ed81190d3e171c422469f8f5603b41bd87db0232099447480c912ca1a7c669801f066a1f6c3d592f7218a3ef41018b67012a127436e87451d1a0ee46ab4b6784060cd42098ed1076e0f6c0bb49658afe4bda497d6d10ca91a7e3d580ed06f61f6c08c937d0afa4bdc1324493abb636f2132c0ed06f61f6c08c837d019209942bd869f1cc2026c3d587cf286a1c9472d8759249a124a34fd657131a0aa66d4897a84cb03b43d5837d0192026c13242978c364382132c7db1d063e04641899b13322fcca1a963d0eb2044c1324103852e0e42076d6bf0d3e0324154809b01da24bc4b2937b0c3e040a4b2d6bf01920aa404d80ed0d3e24bc30f8aa918062fcc45a809b01925afc07682a90d3e24bc30f894b94da3564554492f957a595c4c6890f1b52360c497937b12f51a7e15480ed2d7e03249dd8f808c2b396c3ac93070e350aa6154937b013603b4b5f8615158e06941a981031b064eec485890f15a623544c685e30f9e136439294531ea5185604d80c92d7e03b4154937b0c2a39843d5809b01da0aa49bd869f286a396c24090e11295257e473891892972a8454c8a9b278e362a34fc7ab013603b43e983b901925afc154937b0c2a0cd41af80d501f203bc49b869f179924de72d87591ec6427c7b0469f9ac2187672f890a8c2b273c5058a3f15aa2b7455e8411125e43846c18a9f1216243c9dd8bc111aa30444c68ac90fc6178c3e791710a0a269a154c09b01da5afc06491cd055218545369619158d18566be8e4d259232144878a5f1332360c2b4869f16950aa656e8a63082237f464140ed8f565afc064809b257603b456a8add14c60fd408982a92592320c393899b15b21d6413242a994c62b743d58f811a7635244af90c92cad03b695d96bf019203b47c085df0c3e29b44a58c6681db4aecb5f80ed14da075c32a8935126621746d48bf30cba35643e980d515520ee415440ed8f564aec85c805501da479449b8655190626645f987d30772300c0eb8a5b066a0d7c07b8f4712c903b686d90b925765afc064809b06821ec430e80ed073b334456e40ed9f0203b456a8ac90ae20e72076cf810b0e18547c08571190a26644cf88d9103e178c2f286550ca614040bd80ec92f7298c6ac8a9e8c3b4aecb5f80c9013618744bd87450eb22da419083351d062824a8887e094133a0c56e8a6d20fa2aa24bdc57b14121eac5b3897b26f92d9e2bd87ab003e1b7436f843d0936557c5b3864716d20cd4a104b678126096230ed0b90f56187448dd1ed18ee5b6230ec09b217220fcaaf84d90af6282495d96bf01921d143b187650eb223a4207891b01aa47cc2f786050bd618746b1491b96ce246c56e4b698af62da25b3d49b133226844aa8825295a2d9c56a8a65210a2a82736c5810b064df41298fbc9a930cd46a4495f82262b744d78ac91ab24a6c4af8a9f064235269dd90c516d134ee08983f5124231f445e899b06ea341e5f187e0991701045648571188a342c30b96ae981f3e045698a6107ea1f8c4cd8da918fa257a4fac6dd0f0213524bdc33716d1211604d897a81db0fd4642861f1336267c4d0885d1b5231f440f8825004a3e944af8a5713de29749a28315219e20d4418885510263514076832f022a4144422495f9dba4a6a48dca6d23aa2aa2421c43d233d185656983f51cd22b4c5308a771e7a012460781d71d6116ce5e08cec89271eac72d8f41293201121d6d6570f9e34243928ad90eb232fc36f84ad0e390e7664192c913321c9439388d915b2178c3ac90988233032404d811927763e041ce83ad15ba298c55e937b190624bc42143ad82324eec0648f81073a3ab41d687ab01362b1c5418a6d26f633040d28d83288a242c6458e5a875b026c7568341190a0fd44cd89991342243c6d48825075a27bc51189b314be29946c185b30b190eb64cf881f13322fcc4cd8c7d121e026c75687ab06fa4dec02b85b90b6a195408484810396396c0a280d5075a05745e6439d82324eec0648ead1f0237b4064811927763ab47c08add15920fd46858c7d1336))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f245f988d910c2162c66c85e50bc624e40be842f08b6085c40a880d10d2215c414815901ce013c0e681a70259335e00c8cd704ca419c2659377008228f42b58017002a33943db80d512ee2fcc66c89391ad315ac8df4cd980324bfc83c823123b5335e1328cfb20cd30fe2659377008228f42b5826520ce006400b8015123e231c01a87b712ee2f245f988d902ba162c4ec8c030f9e1f4c165850b106220d443283e123f210bc297821709c61c1446d4925aae6099483387b712ee2fcc265937700820f9c1f883f3124a337c00c8017002a41e497f8be102ee01c41ed8ece924b099483384cb26ee1edc4ba8c4512ee23645f98041147a15c400b8019002a011448f88c7006a021c51689dd173620f466f9079124a0ee41e883d3182a20c40a88bff8bce14143e7492584ca33dc83344cb87ea1f6c2098bff19b227743a98cd712ea2f0460b8981104a2c544bb88c1187e006400b8015123e231c01a892512520cac1df840708460e4c6d684ca924b335c60e8019002e0054903907917fe25d45e087451ad222ccaeb8945124a577cade4dad988a2c5459f81130f3a0cbc1968cc50b7535a666b897517820fd44e289dd19b3335c4ba8bc1002e006400a8045010e38543704cd784ca1edc8334c3f84ca02648334c01859e0a225ffc2651766419a5a8c7b916831a448ec4af59bfe364c6174951864a3002496c37306ea0cbc19697c089a726bc3148e4684cb005c00c8015008a00fc13297b51e3e44bc32389510b8e4d4c2699377082611bc49689250af636dc5a08af528112d0600c8017002a00fc00785a1217a393c8e54af58af6336c2d380d527a256f4778492d8032005c00a895104ca5ed401f80450b8e3c7c897935326ee13542a7892c92a3005c00c8015008a00fc13297b51e3e44bc010856912a2174c8e586c526ee010428a8a3c92a3005c00c8015008a00fc13297b51e3e44bc26a8ecb0a9e041449e8a3d26ee24b661f8cec8d8b044c6bf902a892750e43d5828484cb006400b8015007e09945a891cb0b96124c49695d90cca0dfc5a0449384ca2d448e585cb002a005c00c804509265a2c76589dd09161b149bb83f5048e2ffcb5e93091252253c4a8889d117a43bc8e2892520f22bd423a815e97ff091c379848b0032005c00a891f118e00d43cc879b0d2a1a4434991c3116622e445d8735111a2d3c44e86b70daa16ec8e4820b2022492a5a8c017003200540228ecb13ba2d44ae08911a61a1e6420d44939222472c5a895c12af227743d58015002e006448891cb16a25704abc89dd02261b140228e5b11664ddc24987271c7641e25a8c6c526ee0994727912f100e170c3e6837b20f22456191852a92231a6c362937704ca006400b8015007e172c4888807225e321448a837f0f962d063d09648922b005400b801904ca1b149bb803f2b82469c83a90789223005400b801904ca172c34d803f1c4227743758689091624443d097252b82469c5ff9078922309942e58e2113ba122c362937707ea270464795c120f2091c9848b51238922c618e976e8d8b010451e82650ae224f42e185cb225e472c28ac6191bd9099600b8019002a008428a893908b6011404386c5100e20048979377116224940828b630dc2099449496ab19b122c62b58d6919d91b1600b8019002a145449c86c51162277448893772d4641e41918cd70041244600c8017002a145449c80210d8a244451e88b113ba1a24375803f122a41e41bd976704165da487749158032005c00a85151272008445889dd0646335a458c0170032005402280871161244600b8019002a0114043810511631eac37146c58032005c00a80450d8a249472681048d8b006400b80150a2a24e4ae086f90042116c251856b0d8a44bc47487450b16242c5e08b8519da4ddc9cc8dad13b91b1600b8019002a00842b585151272570437c845b0b16244448a8b4111621b1483c8219079e485a362c91111e2242c5c28019002e005428a89392b821be4010845b01925d944ee91cb048e3b647fa87450a9e4dd228ac0170032005401084a3008a00fc76589dd020a28f42b586c520f25dacae08515215e22cc3488e1f1e5e5d94a714f2f8d22570437984a30032005c00a891f118e00d447487451aa625245e48bf3005e236c2c589d90f9e0cb4226881312dd387e00c8017002a201c400912f26ee186c70f4515802e006400a8021008a3b2c0828a3d0d8a41e401f976b0ad6112c23b85150a3a162c03a890b2fb22f044038801225e33b49bb46c5802e006400a8021008a3b2c0828a3d0ad627741e795070d222dc4459820b215e370422586c49e4b1eac72d4f21848e0c8c08994cd1b3e4b3278fc5cd21d53bc6af190789ddf327c4f64edd81f607840a34ed18032005c00a8f3a9d631cf497a4df38ae61a5c46d41199cc20462142c5cb00a25cbc76b837f0f42592404a809324a21e2c6f98285051d3aae0cc861291d33a1c47493749ce748843ef4e6186f603b272fd3231ef139363d5919b1f75382602984d69bfb33ac6d48f249bc3266c3f34dbd8f46558a6c5d251012a3dec6b1c67d0d0a064c0f14d498f5617342b1880728864c5404b923726ea152426a4d3b81aa03f42c68ac6991720c489b83f106460cb41ba824326e5319e26e87490e152f3601181990a3610fca8b807696cf15f423685ab0046) (ReplayFast.packedGroup 6 0x1e2c3c3831d0636010c33a867b01a201dc0ee81e10322061c00a841314da3ca4569857102261edc8fb897509022c5472d91a50f460ec455440d186360c743ac8a53143e278c03993a315a603443d08f0d0e362b9428784e90ae2168c00a87b7158e077c4bb8ce514da2f245f991711ad203840598d83065a45da068c759222a1b7413e871b0a1e13b463b84d70939010e18d831d0eb23a2403b80431e060052021c31d0eb23a249d18ad300ee02540218f1909021c6c28784ed0ae2127476c91f700a24532021c31d0eb23a249d18ad300ee0c3c11e825304f609d413e80d10e362aa42768043067a3b4276cc481093a15c426b85cf229a47da768c23d0f6e25dc4ba8bc911522c5476c836101aa03dc0ae8ac69d130c743ac80731e5e3b4438d8f150eb23c6436f87a11d113b4618e830f15523a0c19583bf1ef20344465823d118242847684f2f861e3cbc9318aa89e5f0c6c00a8f2900e61d6438d93071e323c5613d827524863b3e67d8a96983f1d645788ecf0636307c00a855d1bd61e3260fcecf063a1d647788af1183e3c6436f87a11d1237ac38d4ef18e6e15843c64c1f9d9e0c6c18e827b04ea09f4578830f047a1d640688aa90f6e25dc4ba88a9162a307c39b8f050f12077476c81dd07b647bcaee8f090d053b6654b8e35259a03540848113028a29b260fcbf30eb21c6c3c6850d248658da068cf79183e0342767c7591d9e2bc2768c7591e321b7c3d08e890e453b3e3c787950e4a158c39a8ae515721bd47014e89a6064c1a715c58722a2243c8894e1f8ba201aa70ac7650ec60052703c6830d02158c2ed49dd950a421c4ee89669b6f2c14ad588329b5b1a2c3448a692066299a66ccaa31ab2299a4f0c9e128cd335e2d185a708de30fe07f80769727170482a4a3d92ea2f044bb88d9250127765e08b151e9216bc7e14959803a040249cc56b1ff124a64a28ba3135d249699b9632830b084c0048e8906920614831491f91aa261a463c37900a208c4a0a923f1f321ae43d1833908ce4df2459c7050bc51eee3148f148e674cdcb2846d58f4a11b408046d1807200ec96642f78fbe0bdc3f145338c5238aa265ca23144e293c76b8a3288f736a442786892cd910b68608aa087fb4f343fc854b0ff50fee22d8a5c842f29a456780878ae237b2022ca6715d62b043628ad68033168c2d3851d0c1d005e7de84450dc500560439377002e006400a8045042e27743d68afa810f099483387b712ea2f0400a8087002e006410b89dd19261d1499e438b8e561f3a161ce250b150876024957e842f0994833821d2b821bc400793770f7625d458a8bc112fa2d3c12383f506ea470c3cd968d190500fe1238fce806b31843a885330da900862e090ea801f0874ae0826520ce1bc40208a3d0f7225dc2b8826520ce0874ae086f11726006400b801504ca419c00789390d12236c61687db043a57044638035111a2d3c010972d208e1a2437882471aa60cbc1968e9f189214d4216847b0ead008600c8017002a0994833800f12721a240208a3d11b60c8c83c8321185a0874ae08a4117e62f24378891f118e00d4105820f007e00844db8db8807f0574ad3858b08aa1a9c5cc87d6801f0994833821d2b821bc400b8019002a003c01087b312ea2c544bb88d917e62f240208a3d0ad6247c463803502ba1f4c3e78bcb030a0b2c2858833007e24a41238f7f07164e5c9d2852f0bc900fe00b8019002a003c0108041147a0994833821d2b821bc43d9897717e61f4c5e4815d030a1f3c16588c7123e15ac5e5850b107225644188865106a236434d8035071247e4217821712d21cca007c03f001e00fc10e826500320fec1dc82c3079e082c83c92ff1b710b0e1e9821d2b82091c13290670f6e25f444686f1058625fc40f8b4f12ee2fcc00c8017002a247c463803504da09bc1898417083a4204402879b225e354c36987cf0cb614d495c84ab2c5d0fee10e95c104ca419c128c6f1079900fe00c8015002e24a413290670f6e010451e821d2b82247c463803512ea2c541238f7f07f60ff41958c451736560450a400f807e003a0d6c975162a091c4be8b4f0de21b443cd837306de06b434986d5196631144468e0702260454662880d21d240fa01fc04100321cd43ad871b09f214343c6400f843a5704123826520ce1edc4be8b4f00821bc445986910da609441dc821d04ca006400b8015007e003c1e7907925fe36e41199541244a47741af8387217a5ef2128c265079a419a10ec26520ce1edc8db8017003200541288021043a5a2c2659377008228f4132906720f208c449287a30f5a2e444ee91cb0ae2044c57a8c272f69249604380170032005402286e313ba099483387b7130220944ba8b15043a5a2c83c8231002e006400a8925123e00fc463808705160a241bc830f2396109c0e681131b5a09341ba421d84ca419c3db897717e61f3c492826520ce1edc2659377008228f4ad68015002e006467d8981104a25d458a897d169e25dc1308045123e231c01a80870e5e4a543938835106222cc5168ed113ba0874196967e843b1a244ae887b11b208747f48bbd11b60cbc406842d085e1b4c36785e3049a14dc3ab4251802e30fc1328250987f09948338c3f09964ddc0208a3d0ad6098400c8017002a231c01a838919ae0c8c197832d19ca1edc06a897712fe)) (q (ReplayFast.packedGroup 6 0x185ca888c828c434ffc741862129f6266462144a99cda02542c18e71095119e6082804116c61d1473093ff2a22324a295c5d121b510ee884804116c633cc843843b158e297c2958a88887710ec54b8a8514b240c4ba0443b8cf22aa453681a5087519e684386790a56297a33cd087255e29a452e8a65240e3714345872708b615a433c4cf3a21219b4082804116c633cc807c5cd00d5401e36f827b0f2933ce8039435131a261c5e094490d161c9c8078cf3214a2a6a679cbc1121e15a4427961319e6187cb02500f94be296c52c8325201d19b60208b632eb1160e2c1801d012a19b2884ce61020944163d58bc695ef0dec57b51038af657da620c37f1abd1dde7ca8c410eee37a620580148cb319646f48d0aa1e70ed4b1382b2860f0c1c12e4cf186461c42626d2a519bd2f3e5368cdf189a33c2595c323179d074e0e98b2b10b543c63b88773002943ae0b183b690472b0c5348acf10462a4a5c3ca59170e296a874c4dd268d38a62458e2919cd438e53b8629150543761f48d9c9ad335a455d50d9959615ac55f50d38f3a1e642b88aad14ee29848c18acca19315c45694951952e2b945548a8312a22baa728c5711ca143062168571159542fe545856b151142f604a80930ef142e66218a7887832a341e08a8481a7034c0464e51950a2a845518a9f153a2a6430c8e509d372a3474d8d9114b140c68188a8e88a3120422850b5802a191c3b48b5ea147071c3fc4bd197a22b1a850c7ab06462a4284fc6291599426e3148aca88f7421c455847b298142466d48cea9a472a6c9e48d2285f70c2417d878e898b2f6426286b6a11f29fc3938a7aa1131a5446d81f70da50fee1fd8a5ea10b0de4ac450839d36187c0208a96a0ef03e483b507f803e4d5a83ed2350bc541e62358076a0e3071c32344c5898a0b5c18f506f863e1e42836c33706720232079c0f30119335666a97d8a0d712e49d546698c7a19a2726cfd70f561f1c1c0900b1c9a51dc24d93f4a0d308f44f4454b8a96191a833c3e71e21418e3d186c6a0c31ea440187c4a0b70df49ae46698c7e0052103c6692c4e081c19ec33d0119415e1bf92baa09f168c48b85f8a07f151c0e28014a07b007c7de4fdb8b86201ca494d0395521cd435b820b199523be39a86b50d6e48244e6908b0a8a1c7236acae50daa0d04093903d0af6340c39a82af0d6a3f6c84592448dab0d040938ae52bb229b481f8e330f4e0cf4046846d0daa1ad42e1916d15ba325c30384f711dd40fe3d28d03055e089408986b704121c9411e83cf2aba4b3281ece330f4e3f5c19e846d0119335e2e390530f42019c5938aa915a6465c99b8cd6a07704b409780af01d527a68d886e31f7a4fd44f450258eba1d7c00a4ff5a60642727eec1131251262e5458a970c524b22229c80f08a620ca264c3350769050e3ad84c9081e1cd43af87150eb21dec3bf875b0eba00540df8f050e263f747fa8aeb15ca1c947af83b504be0c8419a833d16ca2a5c04683cf13162a0c0a184c32925050e1448a97070a2784586814315723fde4c6834b869638ba7facaeb15ca1a24392840f1ebe0ed412f87a3066a1f1c5b28a9715e20a1c8d68a8289931d1439283e72ac1130e1bf828900aa130c2648c369b3b0cac6ce4fdfa0ae26627eec7450e4a008c9e983b91fbe3f727f3c98d130e36a45e087e710953f7e1ed840e9fbb0f9c95e87d915ca2a5c575898d0d120c8c8ac4fdb8e3a15143904fd18e3a1c8c28984f89f8f49cc6414fc58fee1fe473d81c700293f0607d81990b4d3ed62e5837d01fa052a7d8c93f121e213c7d4d5f917013e461da83af037e104a47ed78d0ca6056429288fc9f1b41047c94d779aee33b26c6ca8d1b1a298a7bec40b081200527b9c61b1b953dc630381049edf170c78685a7209e03d607a808c9b5f0c8c6d74b43a5322d0c0464f6d9cd639527b2d2a50f9d3d7e15796289ebb5e0c39a950110a61c6c38e801527465a5c2c18b43032e4b9a7a6d1030f9d3d0e3498fde9e7720143d092ea9e5f15fc2be808d1e5311cc9a64c0184423004a354f15892e11942664f0da6324dba781c6b70d6a08cc23a80769db303fc30585a69da34d7c5364eb585be08da744c7a5235d388e04b876d252d185628993070c2935a630d8abc9ab72b9456a861b159531de6ad815c983f1e8c1ae4b1984a608223c5c975178231143f183ff27f9023e2c18581011b02340474091988a2f044a28f3d0b75023e048808f002919ee5788a6b15a22a9c31485711f81185638986dc8087010c3928d6d15e1010e33d87590f1a1e3c187861503ba010a30acaa91d060cac7bc908f1195010e3ac867b0f1e0c7403b8af106360c3c3c6804315ba1c6c29c92dd002a058c3db8977130220943c5861507620f6cb1a46158eb21c6c38e87a3067a5a5c30a478b87ce070c0dc8421084e0f3c0eb8a9714da0de407c8ed28f0f0cac58c467b80862022150c7590e6e1e440eec50d0e35010e3ac8af1183e010c0ee87370ac21e420eecaf1183e077488a80431472094c6f582a08cef05942fd42a18eb21e4433886670aba005430a939b20b507765788c1f0eb21e840ee86710cce19dc3c2855d0ac61c7438d87b712ee2f2433d905b253251642fb947d002a0a8403b467ba11642bc2d18e23158d077660f8af100861d646f5879081a30c8c1e78eb48087) (ReplayFast.packedGroup 6 0x44263ed97d69733009c5cc45958c3e1652249c6650925435e35f97389edf03dc7b747338af61cca64bce4f192d210e00f8842a05303dc8144c67803e4e225e2c69118cd1ab60208bc485ff1dac35642ab85fe0aaa63fc16d18fd3f9e047940a9bf30cdc7f343398af60ce257bc33715ed2c263ac8f60924b15ec49245818b022c222bfcdf9067905de3b5871a81ef15f40bb408d81ee02320b3c167011905860b0808c82db05b404640f181e20232077c0ef011905ce0b9808c818b031404640cb81960232063c0c7011905de2bf808c8187030c04640ad815a023200ec01d02ed046e00e811a8037006c0bb411f8036047a423c0fb0c16211a86ac62b2759340e19e87a68dab1b5468141918322061c7af50a581aa0572848c32316c9413ea5887d496932d2408d504181f6172c0a35037a91216e467396f0a053182c7b74ff7953e36445314ff58322063c1b14fe7845608223b9c8030f523e543fc87730cd12fc65f88a9a9d433a847a3808c9fcb13d47114fcba8563fd20b4c16901193ed691f80f306bd340e6818a969ce315a4608433d86760cf2233c4672ddd39663dc81ad92fa25d40d68b4f162a31149969309022e1e643cd916b206e3bf44204b578f36122c2b5891912922d5a721c6292bfe25126e8c48b0ae214ce34889692df10ce607d86070b4d06de24585710d2214ca0a7c0fd06fa172c02b814f1ba23ed40db8e43023e469c19c847522ca5ccc1b04e439f6a0df42e58dd1036e390c08f4e4d86461a243768fe49147228c96a4e0f8d12091c3e9898d132624fc6d288251482354c6248423084214d40ea90d49bcb488c8e24dd981263e426ebc689128a497c4cd832d065e36a46d283752d1e31221a8d18906a12c762f285e302fa10bc58e4cf39b562cea0c2c1851a89335e1fa89b899771eac71097b32036172c6468e4d1f9627a262cc5cb0f912fbe1e783231bb12dbe485890f11aa26342f185e50fa614040ac83d120810d2662c834896cb375c66f4b35838e2d82310c57b266e168c2d3939308de183a2bac04115d6041455c85750f46188402b8bef029e172cabe878381fa463a310c04115de1b1c33c8ae515ba0814375957b2a4115d60208ab915de2bac34881052ada01543c18ae50dd615d433c86211bca31c22bac04115722bac082956d0aea29b23c1c041020a55b4536878315d51886082956d00aa01045368ab915d618843c1d76b0ae918860208add15720414ab68a6d15d608142bac9111505081635f80412dba041459a85cb0b8e3574375878314da08140208aef0bbe256c35f96dd276615d408242058d7e04140208b350b8e5b746ae86eb0f06172c53689e30bbe256c24596e10c420f3c4c68205115636a463e83f3223a56ba5b1c3f324392cd635f810516c6160c59a87470db52cd635f81050b060104b6e93b30bbe256c5778a6d0aeb34240898aef0e921d2c4f186bf131a264c6d48c7d104a335c59a8d5d109e2cfc1b9911f0aea2dba5b1c0410d7e0414b6e96e116c6124c6ae86eb0f063fdc3104b6380822d8c36d8aee96c71afc02096e12dba09842ef859d0e961d24393895b143e08143108a6d07e6264c0eb8323079e02144128e13114a10a410d83168cf310ec2e188070f9a10ec1bf837b0cf127768148adc8b3b05bc21d87470b3a2b5c2e18845100e03543e6837b2bc64bc22cec16f0e8e0104b6e843b0c3e1c9c2ce8a910b06393c533459d879e16723c1c04102de357430f96dd27661d1c3a8848b1496276c3c192f107ea0c8cbd2919926411e0e3a3843b0b061b6e7278a688b070dec2bd956d0b9603f492787a327e2552c1b0428ba1ae3a4c41e416f9cc210ec82b816f0b8e01542e187ab0b0640f414587c30db61e0a4acce150dc11e0e02a8289063a4cdc2bd86df1f7a1b8c70a844321391b6e1408b65047201d4bb7428b8f560a2a2c1c16f0876415c11e85c30082160c24d8a968b0701049118323259a470c707428b851a0a2c81e831d047112a61fa8a96893729647278a8c840b2a5c56e83cf10f105be0b7874508761eac88290570af61d8c70a820509361b8c4ac8fbc8937010411e849b0c2e160c2544621952e3d4c5864583930e2f043ef92db14d912a63e787d32a4e3d4c6e493e48937094c24d81018af6160c2fe93f90201126e0b884a8840b05bc3d587c521b61e04102827f0db61352102c43b02de1eac3e287811e2a1e0c70a9057220a1b8c24d857b0f4e160c0468101097a081224dc43b02de1eac3e280410f023c5470a90570e8a44142bd8617038e070424d92e118fd126e7418fe7296505be21d90db220a1eac82b857b093618844ee80150dbe1b7411e825304f6125c046816f16c617fc31d904e96c702340208b6309721e4439291632b463c049468e8319e632ec94f8dfd155133ce741909113192d8e046857b258216a2518c40f0391277624c86e104fe260e2ad84d48937188421d87ab21b6441482b857b0dbe1b74129827b0936025424e8959a7ea256224dc0410af600549cf8e270936023474895d10e4a450c84385a901aa52cc72c8987152e40c44ee4679908a5c3c2ff964e8a570dfc86d443b820a10ec1bf8a31020a19e4295862184aa4c02295c04116c6041421d8cf3002a14ac73087ab13064fb402094bb02a21882295c37f0a5533ce02081050f562d8c73093ff0952))) (q (q (ReplayFast.packedGroup 6 0x18cc68251799d5a43fc436845b113a44a28b5cac30e4e2afa8a6cab50e4e2ac2894cfa12cf143f6bea8a8ea05b29a43938a649a3b19a43fe42fb8dbe0bec96b4cef863a1e5a630c74118a5142632986550a123472414cc610ea248aa25bc45b0dea1e645de8cef0432086c1098feb105220c42848593096e038c0254bf58f662fd477f4e518646101a5dcc7511771323e31783f90fc522162408bf68c73038c626452b8a8641c20cfc19f0f5618e4295809b150a24f44428aa914b65cbc6788a708a57067c29583ad150914ae0cf888514b62a8431c8bef0a5629c231cc6390ba6323a31cc19f0c722a6c54c8c8f0ba22a7c9e38e51154232ec40092ab190a2aa2728c6391536116c6c1890f131a067c1d694b2991f296c442c6391536067c1d688848c73394452d8c8f150a40b454f81d72f52264440f86550c3e186431c502d97ba067a74ac349184f082c6134e51833e415c5388c8f150a172c678893d155138de9bd814e9bfb1adc7818233045640a2647c3ad033d2f762e1806a96f7172c95f49fb8b8e38824f2c1fd046926561dc8424821b043406c80658b1e0194095496b8ba2323a20ccb3b0f36354a0cfc19f13ca041454e8a9b137e28bc4fd916b08320484ba48aa91906241e8a089988833279454d8a5b08322a7c0828a9d033e45acb0c441993ca041454e8a9b033e17344039193127a1f345549205150a0dec6a4419f93ca2a6c0828a9d0ad6241c551819f150a421ca5896fd1bfa0d220cfc19f15521ea44008c8d0831067e4b58a9f13ca2a6c0828a9d0c3633b44cd890f033d25ae54c89e5020a2a7454d8aa3083225ac5bd8aa91d06390a4b5caa3083219945388247150a201c8168bdc8833296c54c89e5153601545518105153a15ac4839425091624442dd8a7112322484bb588a910c622f4542896b132a038c20c8e749bfb1a441058c69154927964f28a71154637f44009353127a394454c85cb150a3c8452d4dfd93ca29c471b8a851ca2201c54f8e831552241c55182471d2a3bbc1be8dfc9d2b27945388e37150a39444038a9f1d062aa45518247029e37f2728c907154627945388de71532053c4888a5a9c6f2a8c4f28a71048e2f726f3cc9f174d2f767418de493cb27941bd8a8506fe2a8c52d891515523f6c0209353153e2a7454c81d71af927964838aa31dde2a644f28801100e2aa47418a9f1c9e320452d85711d2a2a724f2c7c70f9a1ea42e185cb155238dc54f490797ba27940208a9d120e2004b519353205a39425eecbdd14b62794538890715464d4c4888a9897bb27945ee8a9f154229c45bd8bef150935f630c8de719392f7655189e5120e2a8453893531532010454e86ed0ae21864123910e93cb2aa448389e5153e170c4038bdd0cca1f3452d837b122a2a125eec9e5153e201c48385c315462aa453882471afa2f743e68e83133641d46d48a8506fa33aa6becaa31542241c2e18aa90d122a642459309129e22748778a9d0af643f4b8785ff298d2f764f28a9f100e241c5548e83190625148a649e595422aa44838d7d153244a45388bdd1546091c3768aa90c3e26fc5178da91b4a09144f29345022e04546628c48a253193c1428e379c9e296a6becaa90c3e2a8c5508689137e28bc375848b1c6e582c5eecd7d15510a2e30f899b05152796551824715523a0cb808c82920f2a8c0828a9d13ca2aa45508a9b0ad61a244df8a2f13f6241c3e789d922e21cbc41a88331022266c88b8c83192618bc5ee49e58f525aec89487a913ca2a7c401919293cb44a40828a9d15362a84551917906f627945385179820a2a7448394b293cb2a84376864f0ad61a244df8a2f13f60df452d824713ca24d44c6916b2cb52796487888b10223e2c2c689e501c220d2894caa1020a2a7454d8a9908b615ac55189410b161c9c4858aa5188a315c30b9674a1cf172c3e54e9580822824332974c9413160c08246cb8f361b2c1b945898426162489449a58ac639da31cc639155114de29b82ed1079067e2c3856b0b1a26fc51783ad134a2a6422b96750ad6246463e8bf311b224d474a87d30f9e179432a82cb0162067c9c149a58c9e15ac2518a9f137e28bc1d68aa3134a242c5e4890f11aa24cc4c68e950bc6194c3e987cf0a0a149416590e6934b15ac54f858b0946269450489871322235440f85e30ca6389421785251db7118476d855494132a842b592a6934b15ac54f858b02ba161c25189bf145e3e2c22a89071a1227648b8883110ca0f8404188d912662664b2d89a52e92445c55440838ad617942f18a0902b2020c2714907953615ac4c689871322243c63e88d5103e05742c5844b08b6117454c916b0bca178c058817d22f22a7cbc5865302b2149448351799c22437a8b5c619153e173449e8629155145a60708ce4a2b3035406951578f6e25dc5f995a91219454e4ec838b1062269c8fe87e0a29b2a7430b9598964756acbca8b22a29318940d18654839f18940e7514197920d0c0ae45898f321e742c4512f8cd21fea816c7a9127a464c2e185d115322a6c52d88852d460324538891115452216b938a84849f22141274453a05a1aac354821308a5446e8b68f0282070cac409880f10824e5c08151138b8a169c92d80f0a22303dc3d3510f8d1238a275dcebb0b192dbe0518b6e963b009c58e41758ae605d20e9c0e103a5) (ReplayFast.packedGroup 6 0x44a48a6852f230a158c3db8981104a25d45e0897d169e25dc0fb808127661c9418b908f24663ccc414890707f2068c3f084270e8a26f2297c1f70f6e25d45e092ad12ee2fcc6ad8bdb1df627648cc431783ee1edc4ba8bc1255a25f45a7897712aa02049d98c9b1ab60c5c3748ae114864f0439689c51d7a2c3c1fc8f331062466489288930a5e566c612431784c207dc3db8975178225f45a78081276620a41fa81f70f6e25d45e092ad1302209464d8d5b2b8656b494a8833233222840d18316a25344a425180811c7e3fcc08381f7276646263d9848b12fa25d45a78c452d0637fa8c1c6d305ea1b3a8bcc3f92fd944a625180811c7e3fcc08381f72766326c3d9857112ee25f44ba8b1117e623c45a78bc10082580c94e8c711ea65b745dc8e930e6227645914fa3a4ea1f4a71fc4a303ee02049d9848b1c7e2c440208f5307ea3e8c4cd8da52612423c33c91851c9e0814816952103053e8e0208f53010204142bd8c850fc6461430b970f0bfe4fda71fc1f7091602049d985711c7e46144038fa3211e4c244888949169e40b44ce90d91ea6236c3d4832312d643f27d1ce3f230a15c40fb848b01024ecc332902d1a32246463e899b21b23d4cb518fa321f943661fa89449c7f07dc245808127661a7c5fb8a19123a31f487e8b4f13364c24641908f2d463d4a34fc61f0c321a7a522d3b31936356c0208b11034318644bb897512fe2fcc622881f0fa60b2c46c85710b7238fc32a960f11b617940d080b910620e349c049138e5a3af44e291251489241e04093b303ee4a7464d8d5b2332460c9ca8ae090434c6490945b38ac61e5a0fbc907010307dc3b08f530e8a0fd43f0899917e65f1404083ad1fe507de0408ff303ee201c8c288211ea616cc727902c8b6702047f985b303ee201c8c288211ea61eac82b90e7211e0df4a9c90fc8e0b05cc7a245b381023fcc0fb8807230a20847a98119235e5f2c58885b3130d07de41087250f1a153c382891301023fcc598916b0f56323487e8e211882423c5f781f69663172c71049139ea602047f98913205a46140408ff306822cc4588816f1f1b0e046af4b319bc624d463e8b268e0b02047f98705033e2f74064916b277643f45888b310c7240b2598c0811c3e3fca382c0811fe620847a983ff0e0a46145988e1f20592cc60408ff3019243f41e28bdd166245aa382c0811fe61c14489c3ad21f920860408ff30f561c94400878d104246143bb819f0e0a43f4646932520591dde40087ab0eee14f47e2482181023fcc3d58bdd0192419c8b590fd210e067c1e28e1f122640b2040c821230a02047a987610f5a419c7c694fb11953e367c69184a0cf201473d86690fed3e3640287250f1e1e34187855d1ef23f14833408181023ccead687b681032ec40404317862e109a040c3f51ab6305c040807900f64662040c3f50f6e02044c08825252902066ad8821193620cc43883f50fc21edc4ba8981162a2094799808105ea0bb41ba842702260762799c3f5182e356c749919890431edc4ba8bc1104232147a948219e660e243db897f103e25d4622897711b22fcc6ad80410f5a2c443e9960f05960f4c30c8571116e19542f288211f19419e55287271541356e397872b15c1349e2a385410be9318e3db8bc322452d6670a80890dc128662b88d270b6926a6664867c820f50cc083490795be1c9c57347058e0a241c7a9470590020f14192838900822c443e9898711aa263439285710c32213c2f193b30e0a1d84652878f047a0c3c50c89a8920f193c8c490e08f9324f413346d787025afa0fbcae10e561cb452189d3141e0c8caf18cfb01c63fcc81685d1230a46a42b48cdf18c626346d48c7d2012213c7fd869901b5060e3d881211486274c50781f70dae19941bf9725230a060c400916b020a3d4c588890719d91b5e8478ff315be1f24123837d0dae43f458e97491ea52c761fa8de48daf3fcc56f8ae1163a1b5c1bf837d08fe471c9ec89691ea601042b88b108daf3fcc0c1810521b21b5a58ecff3163a26647f981f715be2b840c181050f921994b9288011ea6356c75e4b1d929222d456f93b306fe0df423f94ef21fa1d14b6e91c51002419a36bd14d03ee2b7c9d98ae109161b5c4a48c250da63d4c23f88012e491b5e9d986d722d6060c1be91b08daf048452189d3141e161c0829141162107de56f93b315c21cac3968a43141e17442e585d3230a45ac082914d235215a42458b11225245e463d8919123a02cc5e488d9169e360c2f18b1d0e0207dc36b47c99fe6060c08290d915be4ecc847824716b23d4c40087c90ba2174c7d0914d08fe38a23e4c7a90f9146c68e388da96b34f0456f908f048e3fcc0c1916b2766290c4e98a0f15c20fd44e292bd133626641e98da91b4a2d644b741838b96060c6a0c8070f99060e87392bb0f525b747a98adf15c21cb44e98a0f230a4ebc6a0899b133e26846d48da5103e20948d8849307ea45342458595184a045c12681831aad46c656f8a4313a6283c570908f048e30941fa8491091e470c9a28375065e203c08b8813160a25bc18991d6a35f01040828119277610ec8d6c267033d46a630f8fa100823d4a6e6c32d1b99466e70a8790a30b461456a5199a31e2b8439897e0a31f1cb439397dea313187c9d791858e4e2b628c1c7270e62292c5918ae69a0b)) (q (ReplayFast.packedGroup 6 0x2cfc1ba95ad062a1e6c11e8243145a02145828a93113620cc87482ef0e561c3a523c6692f3e0052522c51517ca2a5250bc515152a2a2c5f28a5902262a540208a97105a1d14254929b06ea1e7411e87b712ea3114473c0b50b7514561c088e70a2926f61338907a776067a473ca5911ce2a24b5f8a59152e393c5ee8a8c91cf044c3d585870ad25afc54b84a912522a2c9dd819f234a22ec6d4889d133616ec76687e0918b1d1436e4515870229645378a91118a091c0828a8b217e239c54381130a2a1ea454b84a92c3e26ba28ad3cf0a2a2a32473ca9114b2244453748c594de2a441238053070229644738a8f0dda23142e387cb0f522a5c25481131c9e0dd454688b9169e31242408f1e918b29bc54888c514b1239e5488a591dde23164888a86905b1f6c2548bb290071bb412382451bad1dce0ca83b28e0f1da43344453861650ba1e1c57124cd040e08190608577244455841038206032438381030786067c15d83e70fb6170c1a985d10f521d8436f823d08a629946d68d9c88a70aec3d481030ec21b7424087070786421c819819f07ce1f6c2e183530ba200c45cf90310226114a383c10307860aec2e685d11006357c9e68381035f1d846528fbb04ee4fd435c41038786067c15d83e70fb6170c1a985cd0ba2200c3d480410206216c45a8919206e0cac0d78d7919b25ddc6ac80250ee6288c530862726421a4c22690fe835f1f6c1a981af14e6295c7008a7c835f330c0cf410391820f0c0cf82bb07ce1f6c2e183530b9a174440187a906561c1c5598ac114ce236c0d78ae71be61a640818a7d1af22e7c5484103822601045668a4713ae284c1958049167e22ec430889d0256287474780d9077e040a383c3c3033e1f6c2e183530b9a17440d7832b11b61a443838d8f14d106be0d782bb0e6a4f543348c56835f0f0c0cf87db0b860d4c2e685d1035e2ac456f8a650916363c68c41af8c9e170c2e885cd0786067c47381af0d121f6c1a9832b118a241cbbc41af8fb60d4c45a88ed1232252481b861718ae1c1c0d78d5914b906be87690370d12122c37585bb23065a4c5d281af108255fc416848b065614cc68c804a91cf067c3ed835315662b0422d832b21fe239c9d98919120f315c30b903691cf239c56048c592320f0c0cf87db0b860d4c7cd43c38576102c204801510061ea433492e885770f0c15d48a193d21e7c04b809304ae51e4776843d1fad1e7e7e689e88ee72ab45438aab187a2972383cab51c0229a2229c79f216622f42408ec08577067c3b985cd0ba2170c020845305762b9c5678ab5158629a461e8a932d46244453f42bb833e0aec19584530b8617440cf87db06a60efc66c83e9116a2fcc46088db0e0e1f5a15dc5c30b9a174440182ba913f29840718aba85771a4435f87db06a61ea4020889f1142259c436879f1216229c42c889d117a231481b80250c2e1ff43b48767002a067415d8a571c0229ca15dd0ed033e35e4bbb90dd07d235648d2824d049629645118a61170e0454ac18ffd17360aec81048a18656067a44fc19f0fb60d4c394c6912e790f0e40194ed0785114e4019349078719a47ca42eb8ece37a47ca429b879e1a2c0eb8729161a26344c78993127e22ac89a8957104a1aa488e82131e6a4b54214889f11420bac449880d08a610bc1e1829a862f201c2e187cc83ef2ac45399139150d07c60f881839fe626f40408317205a060c894914d03ee43f45f78493211d07de4838f5307ea07c47f989bd03ee020418b902d03061c9c5258a17225245342e98c9b1ab603f41be87cb0f9a124cb2f8807211e0ee48c286ed1c1d26f64838f5303ee02040f88ff3062e40b40c18727149644a48a685d32766326c8b58105162215ac1fa950721fa0df43e68807128a4b8c8c2490783e23fcc894914d062e5d24816431783e23fcc18b916b0d8a201c8c29129229a4d4c7278f528d8b07c47f99129229a4d4c7a9812101021c943c18e4f23090c5e18b8f5303e23fcc48388070d89241e18b8f5303e23fcc04081212252453439287830d8b1b148c247838ac617343cb87cd0d3f4b7c6c5431783e23fcc40087a90102161c0828b110ad644a48a69193230a1a7c6f641f1a25207dc04093b31936356c18b8f5300822c447998783211e48cc272897712fa2fcc46c888d169e4a744de890722d615ac3e98c031796339446d82cb1062018c432895d11c647e42178b9908c207c465987271d3e14c43ab4907920e0c5c7a980810f0613944ba8c4512fa2d3c446897717e648cc8478f3300822c443d881f72766356c1e68cdf286a0ee487e8335173616e48cc8e9f041636e22dcc5710c5604442dc49079e6626f404093b303ee1e0c91984e512fa2d3c94e8977062e3d4c0208b11193640b48a0890722d526f66ad807900f601f48cc490781021e0c272897717e65f1407e83171ea6241c8c28805225245342b180810f0613944be8b4f111a25dc5f99233211e07dc9d98725079a50d41dc833506c6082c6a982470e8a09b41878792920f02043c184e5062e29147a94783862e3d4c0208b110f06461404093b31936356c0d087b68f0744a48a683171ea60104588808127661c942b188051cee33bc3c686690ece208400a916b0ad633ec87e87b719ca3e744bb80d506422fcc3e994350772102c1d78f3906c514be1bc8782862f) (ReplayFast.packedGroup 6 0xf3c1eb8cdf131a3374536832302bd0f5e1918d5a86a308641e78cdf22720d244c6873106520c9c4558351243109be1378a9715ca2fbc541426f875a09ba15bd02720d909be02f877904de1e8c19a9747125d09be5418aeb00be1de4137829f21923e04569837d0ba62b943448add0f961e84b9e819f056e2b1c5a583cb958e278c48c893307d6400c80f90cd0caa042408a8b6f039634ec0a442b781fa45942d4846f24810a7e1be8105124a03f463c916484df2a0c575824700be1de456e805314da075c089839d020a171c497826f0a9e157c2ad9241053e0f9c1ba88bb103e196a14fd5bb075e0ec4310829f02e20052137c1050af6171c26b925109aa11bc04b93bd1a4e15249208d511f2234fc99b405f80be2a5c1e58a6d15722a0c137809b12a109be02f8a97075a2a0c66083cb14da17b455c405f95062ae41e58a6d00921de456e805f158e0d4c07181d71d75017e1e58a6d15721de402f826f03e20f5a137c3cb14da2ae43bc826f056e1c941ebca8300922b74586898d10ba1b52137c887162a09ba15bc05f15de2a0c1e58a6d06822ae4024877915ba294c4f18a1f07ae264c47a891115d61eac35a89e90d6e112c236823d03fa082c258823504d60adc16b8e911d963bfc0ce8b0d062636821ebc8bd04df2a0c1e58a6d06822ae4790811306462bac1b987ab20d1017e02f8a83079629b41a08ab90e6a31a44e6871d0eb2254202fca83079629b455c804914a6278c50f8ae5198208642da8943111e22bc4da826f07ae08f402f8db515d61eac88a405f8e5e1cc441a83cf223a017c40945b5913a2ae43bc8db718563e0486485b498572ae45418cc1079629b4572857b0bda2a0c10c83cb14da2ae402487ab0f4e4454190823d185536de240848b1e4a2baa2f6c5ed15d51b5608989c887972a0c6db814f152e2fbc3bc8db7029e2a5c54183230b962ae457283cf0daa2bbc6f0832315ba294c4f18a1f0e4a31745868179067226344c88f81219222ac6d48c7d2ba6207c86783cb1ff61a647ec80da9bc31adc1058348915b08a403b46d59b6e2b940a78a971506172c55c86d50e6a31a4575820b139a1bcc123848b115a02a24a6c46d1a0522b638e894d115936de0908ab90ef22b746c781190f562a5c9038ab9121e38bc8a8844b1faa27a26c7cac714a6278c50f8aeb020a2b4c64e914112312cfe07e8b3e842b578c66f83cf06460d24072898d041a085448788ab109e115c34997a29a932a5c1059090995b04640824be79ba62a5a4e4c1d702591de6541806b15721de45ee8aeb0de627240a785ed14d927263bc8fdb152d1de640387791c421de440389c929262a5a4e4c80700d62ae45418aeb0de617b4bb28a6c8ef301ac55c8a830ba229b43bc895192222baa3bcca8300d62ae42e88a6d00920d4c56387ab02322a5c4e480e313d23f54225811300c91b5654b8ae50daa436a2f6cbe70226122c1238d1922be24843cd91e688f70cd475082af164a3d7a09fc71d0e42151427c4139875e3a342f68f9080d7201c2b18d8f00d601d428e97d880d7363c09c8d490b9a201c3e6856300d6455433e813f03be07847bd8f1f002a10f46568c5d08f901ae6c781390b9a201c6a497650ac6040c0359193020a1e8c755861300e20784bec868508f61cd46f493750a7e1de223dc0712fb211f48b1847b003e292404b8f2d277a354223dc6171d5a19340498f0926ea25443a2847a9b5b01d428f97d89b1f437c40385630b9a1f346a484d7027e1a142a386170d0e04e4bb2810300d6464c0828f550f46049c756864d003e024c0e381c11fae4dd43a2877908f6363c39b923888f73a0c23d8de0827335242e688070f9a158c8c987a11b5a16a409c84d69b5b201c8c987a117ba35242e687cd0ac6040c232846f1b5a3c7c09c813f108a4da43428db71bd3025c049864c9b6f4dd429f84f92e861de43bf82cf0e4136b68ad80970a924dd26a4c8070b9a2e2c6a496f29b1f158c4038cad1aa21e5a679c7db15222a2c2548a6f19e625120afc5d3127a057c332880717163524093931482bf174c49e8a5313c6287c56e8d8f152e026cba38aeb193e3a94563810502be3e040cf8e83287a38b26c7c93d079e356c3e98349131a082c48786b91b17112c8a84d5b879e3a52677c09727e9330e46f846099371eac64d86de9967025c04986472639257e4af90ba9937171c985847301ee07f435c40878c32021a5d1ce9317464a0a1f6c3f9039a487a088c11107d9301e3ac871c973f03cc0694b45968a589c2fb85fb0a8600525a2c17116892e1e1ea909322652d463788b5096d3323c41e91fd22192d9e84b8e54967f20b41198c070b520d7c236906c905b0d8441683649497189c3158840948b2da49dd4a178416411a496c57b2b7a4e8427787370c0a17eca78817291373f5c35c86b503fa1dec36f482d96ce41b2177ca6f0a2a2a541778a910de2091c52c8a2b137627dc3dc897712fa25d44c08b4f17822c5441294b5150a226c5458041152e12a44168035255a4bc4ad6831506ea1d14641810f0c2e36dc7ae8a8e913725d46228b15152a091c51589bb022615c48fb85b912590bbe28a8a9514b229bc50b8a450f6e25d462281130ae247dc6f88b270b723a3c4d784810c2e2a3454b87ad05de0f9cb6342ef9ab2044c4c0882512ee255451589bb13ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2cdc0ae43cb80be011c6d18a6d04de044c5638ab906f62a5c19183cf094d049e02f812704de06945638047100e19946bc8a6d152e0c8c8ce439d808e017c403866c824f2b943d58aeb04de0d4c0938ac7008e017c332868915721bac2458a6d00aa044c68c915f2d9a2462171c6b50d6e11d4112822f205201da137c0470b86201c3e281270f9909b6112822f1edd032e7c0826e808f09b402f80470d5a0e74023826d00be1ab45e88ad316fe2b1c56e89e3143e294c09082e3152e3e04065914118060f2a171ccdf0197264440f898d121e0484136805f008e1ab45698b7f15ba454480f844b0a9e3b1455c90db1b1d011e02f826d008e2bbc171905706fe2bac3e587a10f460a1455c848b07be2a5c1e7832307d6032c2d185a70896035486b91ff15ca1c946f043eb95a63e0450c43df86fe03f48b2924f0b060d1e2d48fc112c90b8e023805f04da2b7453682e3220a0dec1ce8575264a1884afa8aa885c709b4023839d0196440a023cadd008e334402382e315a6017c136905706fe3e043e587a10b4e16a4142851b157218446db8fc11432597c54b42e381aa0e7407e95e3152d011e02f826d15ba032c2bd85a701aa0d1c55494c909de13dc1718a6d03ae30d454b80ff00ee44141bd804710750b8e2c1833901e20f7c7828077063a0b8a1a3c26d019615ec2d3805f068e29b41bf83390f963c143d194f105d2461c0788265055e05c49f183b6868f032c136857b0b4e035402f8add0cba216c4549145152e03fc8cb892d26b64de49d1426d95ba017c1f585cb0b8e29b455c83470f5610a454b826d264a325c55480cb0af605bc9708b43222a36dc30b918c8853017c730834787d6172c2148347152d10a602f83eb0b8e172c02a837b2a262b7455c8a6d03ae2bac6be8ad30af6032c2ba932515524d64496864918310fae56384290ba60d4c5e78a9702320faa214c429240e2ae459a8e2e88532a5c55c8add0852048408c8d8e88532a5c55c8055195a017c54b837b158e2b4c5e8811915d63e645728b3d0dd61a244878d17131a26da1a3caeb14da2b744f18a530b8e2ae433589311192229c42c80a914da2b741a0805f04c2287c52981d70cba345490a834710f210a41f88b628cd7122c0898b15188a4b3468c911f2c023be4b4f426d966a172c3358ab915ba0d041e7887907e629b464b857b04da4c9455483cf06460d044f18a5316de2bac4578e351b82035410585ab18d24e4c0b58b72915f122c45388af162a311443095af01ae19725b7c7ab1ed61ad435c87250416384a59ad73b158d19ae2e385d3158e0d4c53690cb0cd62aa448593bb188a3e047d74b0798ba1d04a4b4a319436277c5834971887a15324a1c4731e5e16aa443c7a90206200462b875b0ff20f9c0e3958305221c7c2a190b48cdb2dfc3e645efa64a298223cce271669034606886b6869737ec35a429b8f6e25fc40f861f1f490a3e0208a06851b01d403886128197010402f826d01962b1c082811927761ab454b8aa90cda174c0d28e2a8197010402f826d0af64cdc30385ff051a05bc3ac90570f561ce480289eb2d922834af681e90ede1e9c42985ef04ca032c518428d8af6181c14685c70082017c99b85ff008e0dfc1bd822115ba29b409393251a062aa2110c465257e16a2023c04100be171c56e831d0af61f2c1428a6d02264c940eb8aa9232e2a5ca4583e7228e425c2d4846502e60884a6c828f047a011c69992cc851b01041368ae515d61a2402f9337063a18142bd8ab90dd60a6c3d1812710762a5c14685cb06962634684888715de214c15387451d1a31c423c894901aa22a471a428d94da0154089828d047a4b4c67f483b8b060154a89412780be0dec093429b808217fc02f826d15ba4cdc2bd82610bbe256c4a1837f06f629b454b93250226075ca458aa907ce0a6c39c8e33054e2c7c19e883a85372b944f18a1f15de3d4c14d49438082017c18e90e700aa544c6a4828e925f05cc1da483b82e644fa20bc44b1ca509b6020892f15d620ec5788943152e53a499b8ac70f6e25dc4be8bc917e622347338c730d6e1ad4541820b08961bc4123826d079a162c3ce8417210120ee020805f107604124a1c041068224bc1e78943020a3b3c57849518de22a0a4a1c041125e2bac99b860718c220ec5b98ab900be2a0c1058af10de62e3a497c041125e2bc44a18ece925f010402f809b152e0f3c19187ab12a220ec56386ad2e460d242e9892f04162dc43bd86b9087a1b724a8c04101362a5c02f949318825c8c5639571266d250e0208af129d24cdc3db897717922fcc7338d8b0d6920ee99b8607107524be02086b52776112c443898d121e45422f6c5ed0d6d249684e86470be9244e347833112cd11e62d385a9179a11e2483c819106a21ac409842f23f119de0478199032a19dc27b80d291eb17fc0b8863b19b5221e5f38aa8909b007c09f47798e56244a36ac2dd032a01da2f6c225045e01dc0b495748b6b426c6c48a64896335644834245848a1d4c1fb8ba087af289404b908a84df360c2258653109a42ea0afcd8d1579017e02f826f07ae2a5c0af85c708e63bbc4b8923718ba135c35e855f1c35057e13783d7152e026c0828bd115a61de4563805f15ba12c42e9837d02be3e041958ca3079512c63bc826f07ae2a5c04d83eb820a0e721ebc26f00be) (ReplayFast.packedGroup 6 0x42ea265ca2307be027452780a7020a28ec037807900f6016c03e805900ba2c8404f8103147e35f440084ca87bf01e403d805b00fa016402e80a716420274527806f144e027c44583df14a61ea40819439147e35f451943df813a293c2e5806f144e0dfc447880721ce1e843d183df0b4b1694515488f813a293c2e5806f2e4a289a445c0a7013a293c0378a271476282451585a512b5029e0378a27013a293c0538e611455169604f83f52452487a151c7ad10f9028607f9412813b1edc04e80a10546256c4bf881f0b490a8e1fa82a281434684050487d900a419c73d8767148d0286050809f084e3de41f383f5145e294c4028e7b225d19b679790548aeb08c41ae8caf20d9027604e82a3a342570a04ec2a3013a316a097c16700ed027603e807b00f2017402c805b17a623cc44e83f514a6256c3d68b21025e288c2ba809d14661bbcb4945a5947e1864a3d409d8ae201bc513807d00f601e402e805900b61694bef86e90d12027457f8a3f06d2346c79145a598a60d2c51b45758ae201bc51389e700fa01ec03c805d1356016402d87250b4a1e6c191832d06d20cbc51585bb1bfe123c5198817118e21f42ba97de8b4b35ac521807d00f601e402e805900b61cd4bf08b410f6d15d6037805b1a9e1ba44bb8aff185a265a135c7a10b8a4da407d8f0c8477186430f895a81db03cc076409d813a1eca079cb91044603da076c0fd172208b49b4409d92fe207cb07406f81da293c03c807b00b601f402c805d00de2c8437880a1013a091c5ca827081db029c51580ed2f1e570c1dc83bf07ce28bc19a83f514a61ea408188010ff61fe4784854a81db01e403d805b00fa016402e806f1642098446688d1103e03b43798a3300d6583c51f40ed911601e403d805b00fa016402e806f1642028404e95b2814f0f3c914978e80df01f403d807900ba016402d823b2fc2029c19080ed14560f3c037978f0cda23341058f1681db09ac07680a7066a28bc050809f01e60fa460d8426874311942d1426b875a293c0798a230f6a25fc430812f813a027c68f40f3814e098437d82b71465029e05380f3149e04bc105805b00ba01e403d807d00b222bcbef40f38476016c02e807900f601f402c80a72fc2463c1d6806f1455029e1d08a4f013628ac0538e1f17ba288c51b83cf2ec22334bc740a78742293c097820b01e6029c2ba809b0f560984050809d20d209aa2bac88f103e15d2079c7ab0142027404f80a302061d8451f86df047a03cc32d43a1814e28cc37d812f04161692053c12f04160984050809d014e3a941d08a4f11921eb452987b712fa25d44468bc104d608f437087451c2a1f7c3f08b0f2246185c1f38a2f147605c462a48c984c204bc05386dd0dc61d9496b43a18f563b2c371809325ad03ce6df826a814f125c24c8481025e08ec75284fb014e1e843d587ad0db2293c52980f3098e28dc9c8892d28f503ce30b86290c3e28ec51f85f50ac650ac16b82b0814f125c097826101e6293c807809b147e0a6c51b80a70dbe3f540fe86b320d60e8411a40a78ad21d143b080a714a50a6e4fd8c9b0ef6314a079c8c918a631742398497090204bc130829b14a6256c652857103fa3f5c07980f70b5606348fb810901a50a6e46785c1053628fa496cb390f6d233e985857b01ee28ec0fe86df0e8a318a464ca370ad21204097820b014202743db897d12ea22345e08c4504d616ec11e86df194a1d147718a52915f1bdc80b888d12fa352a097c12f047628ac02d807d00ba01ec02c80792fc219b4037c3cf00de5e3a336c07d00f601e402e80590e4a1adc8c7412f825e0eb452740ed949e0df4076412f80b6017403c807b00fa016446497df115e352c4bb897f13022f24430882501aa027404f812f1446570c07e8a3702ba19b2464c8af01aa027404f87b712fe21845b9812f01f2288a457c7b7130220948b0978e8cdb0fd44ad4575947e294c30f947a847708ec527857514861cd485786b70896082c2d286fb1466314c4868a368b4b19b43da4575814208ec527809d0dee352c4be888d04e208f488a85750f5a294a11dc3ad047616946348a428b4b22bc130869b11921eac52786f71a962ed42d248c984c244544c284ac915f1d64515807d00f601e402e805900b621e4bef8219125a22bc1dc88cf119208f488a87ab149e1bdc5c748cf8772028404f8889111a410c4678a2f1d460f9c20f492d80b6017403c807b00fa016443c97df0f46396c88a8b6b088608f419e88c9145e410c44448af80b6017403c807b00fa016443c97df0eb228ac457823d1192222446c9043145e0ed45b5815109b21c74782892d02d61eb451d8a530ae218a42f4492d9e0a05ac30a48c98432028404e826a915f016c02e807900f601f402c88792fbe1d6488a87ab0e3a293c39286ad8dee380a11dc261139a1ab411d82df180d21e639a8c068d5b09844e690af0d66301a336cbb5202d160e28887208aeb028404f87b5130220941fa8426894f1c743c7889705f20c7a214c7a7088a12742a089eb1c450faea32863b0bed004e009865487970a9c1da439da66e2492137c7d30f9e0f4c3978838824f17043d08c2280bf01dc98c8c20808f017c13780470b9a0e7202fc047100e049c137805f06a62b1c55c80471b4629b41e587c71abe418c5758105152e122c56980e31a32)) (q (ReplayFast.packedGroup 6 0x11c4688ad7155e2b5456c848b0dd60fd4a0648ef9c9e297246fcda518fa5804a908a6491a31ea40f88e63008d233e3d187210e463c140a190eb204923363d091f30b4e171c41f45f1803e450a2f6c7a30f4217b411782251a0217c403b80f501a51f9e3d487a305ba3a321f5c7ab0f4204fc38e88c9204a0fac09e8fca8d031eac34090248ce73174781453f8cca01aa182c6f318e101f602390871d06067c182807d14dd0c161828a9120ea2c3a182c2471a4101a640396f30d02040c182853f0c9a01a2182c673032636b4737807680d3201cb7986810a7e1a1400a877d060a1ad435b87e7051a01a466647e78416040c02387a326320b74746876fa10e067c6658cf28d03174440381030e8a025485e81df0b061dbc34286810efa23243f38c690d6a27348458720919317fc08247e78206011c388888f0e8a1f9a447ca8719e229ca388ca8f238e1c4453d47e78fce218e5488bef14f91f9ea908b4f133a324a3b7c7af0ba2015c0ef80470f46185c31d81c7038a07040a38e551d06067c3f3899b115636a46d2951511de5304a90966a8b07201cbb244b3844608ac0fe81ff0966380c39285828967007c91984b30b6d160e2c181f08dcb24fc82346d1ae8a3f8c53d458383fe160a2dbc0811ad9160e2c1884c89674d043ac8fd0851f4914288884c807700ec574407fa63230fc98d406580b2000c2458e58807b3c441db81c10a9500ee553973d150100e61958aa6806f2bc45538ae915c61a247d6400d8e46150c7e84007838e1932002d06d1f69000e001803b00720dd41fa8a1f0082001c5034003917a26040018004800f001c001c00314160034622803c8007000c5098bdd001a31143728a02801b216400689ff0006284c01d803900fe282c01b89ef26f627dc19183731176227401ec039007a16f445b861f00c900de01b8039139101fe0018a1300fe03244fb407f930e337a006c00d0006284c01b8039007a2f74505807f143e01044008a07166215c446489ef0b6e248443189c880ff00340018a1317ba282c01c803d0c3e35fc2de400d806e00f4501800d13de01fc507845b051e282c372891d11e212cc37c866513e50a3e501807f141e116c2b48039007a360c4858c450b6e40ac464806480ff01fc4fb800d13de000c5098cbb1002201c50f9509141501961478a1e801b280c0018a1300ca283c0068569006e00e4071812b10b231148764065940615a40018a13006e00e422d806501c627dc3688e6113e51b46501845b006e00f437c96f7096501fe001809b1425003604d89f68007000c50f800d1002223c5038571007200f400688c90b7e248445e88630006287c0818a0b0f521dbc01b807f13e61bcc4ff9749139227ba03fcd790da227da006c88f140e001e2b890ed113a25fc002c7b71435000e01e803b111e281c2b880390c5216fc48e8b4f184a246446c8bf300fe001c00280031346178c2f288cd0f9e1f4c398872f02fe0032466c88f140e15c401c803d0c5216fc48e8b4f0076309448c88d917e6268c466469f8f9a1a7c3ca476f911e281c2b8803b0072268c01e876f143623242df8919123a2fcc46c8b4f18921b4c34888cd80b21f3c3e985e30bca0b2c282817f23c123263148619008e040c505476f911e281c2b8876e911f223c50d88c91416010450f803d0072187c5d785bc9193223c50d8039007a23344ff88c9140615a48fb48cd807600e401e86ef0f6625f44ba8b4f188a1b4c3cc8dfe9193223c50d803b007a43945df8a0e911f1afc4478105108a03542ff857b119252ac4fb86d117da4512464c105108a035401d8037007200f44f7920102561e7472e8858915f201c08285ff108a170c2b19155031e44c2447c041143e282c6bf8041143e282c30f8039007a16f2445c0fd1d0203b4028837903be41b4614814a8edf1ee46c990ec8cb30cb4aaa45a5885e237c47c84610e4e138a265c7a10b824c6409385a70d0e01dc07d92f887bf331c17e8bf886d301646229003022a2f0473887e305ee0da487d423b811e05a406940a78eb61c6a051d0831519027e15782a702da058c2768076813b067c03ed045161d01ee47f84e280df01bc1bf96be80f31ae421e8b7080df01e4081876b0f561b7424086df047a01040378ac91e7a01ec7308a8a80f7075c775948b0c2e0f9c9c6406f80f615c43d5876b0dbe094c081807902261b74240823d0b76246449088bd12f60dcc966806f0f362a34888837b16962af203dc08700f3040c3b587ab0dba12040208a6314c218647308a1914b101be3d5876f066a0cf4546806f008e01043b5901915921b7400a84810886102c0bb8571271a1c9430b8f9e80df01bc03c8ac907ea320c4cd8da918fa24a45ae87ab0fb6415c77a84810dc608f408c90aa80f34eec5229057066a298c6438a8c80df1f6c7c093bb148a415c19a8a63122a2a3202ec11306e60dd43ce81b11a15016604e8a4f014e017451d810500de01744ad80591c9e28fa02ec059013e028c2b8805d147e08ec32c406f813a293c0818a5300de289c18b837b0b49017602c809d149e040c529805b82260fd44944059813a293c0378a27144601643328a3e80b3027452780a714460f7c0828a3b0996294c3148a3700f201ec02d807d00b20174590806f144e027c051901f1afa24d4519890f18fa174c0288d831a86) (ReplayFast.packedGroup 6 0xc6a2483180063eca417c00311c9206e02c97509023000c408481980064e3a200c0590006100240bc05900062c6a40ac00300b2381232bc00300b2195a409c0031ae1203e0018059134d203602c80032b691f5602c80032afd1f0602c80031a6d1efe02c800311ed1ef600190f48f03000c02c91fc8e67016497146b180060164893468180063fa233cc003240500a600180590051194602c80031dbd19260018a348c43016400186b08be3016400191368bdb016466245eb80b24492273c0031fd51336001805920411316001881687d7000c40a43c18006203a19cc00310250ba6001880c85bb000c02c8b0485a7000c02c8840856b0164001883c853f000c02c881a850f000c02c8836810b000c02c8084850b016440c423b80b220e2031c05900c5088602c8834840b0164419418580b220c2080c05916a9027602c8b4c80331eac08287a90f461e8404e88c9108a5c3c2e181012726530c0b881850e4a006417082df05aa0ebc102925b01864e7c1044205ae1e112c0238679060e53640b98fe708ca185c23f8caa830b1eac082809d2e1e232408093930896170c42287a9008e1e840c2867900d620fc23f85f50c2e320c4cd81f12a1506160c487a124b63c3409e80c2820302743d581050b865c3c46481010e6a496c23a8c6905c637f44e683ea82031eac08285c30202199418b88af06f62802080c7ab020a170cb878101067214fc340865082031eac082970f11921e84a47915b0b86014c78f8a01107e3b64a5090251ec102763d5809d030a1ea40238105193e1e8c14f8101040a08845318a6514ce295c30f8d3521c21d14479819e8443044c3d587a9008e041404e8c9f020208141fa8e4f15ae2b5453c932b1a6a0dd43a288b511e62fccb2b42058f56041404e85c7020206143d1837b0f9a08147b893372d3a3c148cb9461045a0f8c16983610f022c7c2d084a0840b1eac082809d0b8e06143d48101040a011c3d187a10b46169c23280ff011a01dc78282a527424014a35819f1d061d1411e832b1a4106163d587a9020a0274110823b050a1ea40238185122a298a0c2c7a9008e327c2c387ab00b2000c1e783f50646321430f8e4f133626649af89b314ca299c4558da917e61cbc398918b1dfe0614418423b808e2a3414282299c9e2962110c7ab020a088499b81010f52099c0cf82a7008e1e8c42988cf0e8a409474685eb07725fa41f392bc84431e843d58105013a171c2d38101193e1ea43d18267033e23cc812817127c63952102c7a10c0a3082080c09d0f461eac0808105193e07c42e386210f52011c110837b28c20ee43ea89871782320c6498205276d04063d58105013a327c3d4804702020a14110c1f10f9e261c5e08c83276e187c8a741018f56041404e8c9f03e24ecc2e387a9008e1e843e7898d130e24fc5e08c830c2e4edc9d781010b52112c35486ed07ea1f8485c8205840a2772080c62100e21e84110909719b617f48258f450b4214e4266409d813a0a1c3a0809d0d6a0ad4143809d0d6e08bc02b822905ae08cc03a823b0f5604143d187a108da166c2d082dd01a65dbc3df82e91eae040408e42e98f424b2cb2442dd8f56041404e846d050e1adc117822904661ea40b991ac856b0a1c04e86b704520b5c11d87ab020a1e8435a939308da030c2d387bd17b10a1e11d809d0f5604143d09337050e1adc35a939308ea11b403b860f02d2169c11287bd09890a1e04e823b050e1eac08293370f421c9416e939308ea11b4359807702d205ac15a891712490ad63d48047033e0ffc84381510f561e8c04b82b5041208f49c296e11a410b76392809d04760a1c3d58105266e1ea402387a30f4247cc2d180d50b96139c84b86170c9217ec8bd80150a2613ec0e3801f17c2067ca5294b1134220bc41283c0850f1eac08293370f420a1c16e85fb2726144cae342dd8f56041499b87a100321f0491f82dd2abe47ccbfa80c3124a3d642fa42dd8f4611d4359923c850f1eac08286b704561ad49c9846d02d23c0a11dc09d0f5604143d187a10e6a1adc143933729e20ba449284ef00ee0b7407f822b047605a4680957485bb1eac082809d0f421cd4143933705d2249427794f10d6e17b403b87a9046a46b49ad816b20e24ad2143c09d0e6a1adc3d487a3045e08cc168822905ba2c7c49791ac813b1eac08287a90f461e8446885f10eba127c04e80750e721594399892528621c84a2a819f2412592c16982cf050e015c13391a706c649244f8808c850f1e5c3df82868e6723442f890250e8a1ea402387a30e321ccc0b883b7076a0f9c1dc92bc903b369ca90473391a217c438c883f09ee1d7404e80750aca1ce43af87450f5604143d480470f42067c587899917e61ccc2d494b30f5604143d1808d044e082412e837b10751cce3d487a30f7a1f043cb831d05ae0b641ae8266813b23442f890250e8a1eac08287a9008e1e8c99b94a109de20fc38c88cd00ee521caaf80fb2752185c0cf809d1e922a1c54888df133517c646887ab020a1e84479881d266e24b449285f50e361ccc2f88a48925b234440e93a30f56041499b87a9008e23cc0cf83ff0f424b7441f88cd1daa557c07d87bd2b0a1e3430b8725077e4d7a40ec73913d61c7496e881c91e71eac08287a30f42251c4298a0d274605ac2fd8b45032a2332468c7ab0f52))) (q (q (ReplayFast.packedGroup 6 0x6121bbcadb276218640208ad0868f005404483031bf10d0e8b889d903090b464ba8c4512fa2d3c10bd6830b7505363d18c7304623174a138ff50d05001e00380190f52011c3d5834315922b5c2b8814d068e0aec546414d8f5200640038f81008e0d0c641899911b22fcc4cd8c7d1b522b242b887ab15ae085c3d187a10c1a022c964918b2cae1f4c2f285e30ba61c9454683b902a213641be905b0762589c1da965f06ba104c16881ff01de053403b8463098211221a1c2170f52011c3d583f5190a266c4cc8c7d1b4a2fcc1a1834706ee337c4dd8a91193a2a1c64f8493151e200c5374377868e006466f8a8a868f085c2e5800700321e8c3d0834686871ea40238c8513322fcc4cd890f042e001c00c8f8121c24b243e98cdf07720f441e9834315162aec1be96212cbd0d0e00387a9003226645f987d30772067c75688d91336243c10b81211f021e8c2f285e302a214141d89627082606741a1815910d221ac42a828501ce00ac619434380323ab44cd8c7d13321ea402387ab065e045446d902b06ee2b0210bc0070f52006402382170ede298452f8a6313660fd46428b290686266210bc783000e1ea400c8f81008e1eac5308a6714c626cc2b883f5190a32044cc88ef17e6236464f85e50bc6299426c868922e2342493f925f21c21f4c10b87250e5e0cbc1e9871b030a4094432819d02b11e0e00387a90032011c3b7c05b0d8f325c5644347a2ce03f41a3950c86ef15c43d48019000e3e0402383771232266462785be86ef15c43d48019000e3e0402387a317e623643e985e5077205448f883b113360f9c6d48c7d06ed1a7e466891880f7018c03d4659959a339c556437786ee16fa21cc4390c9b0fac435453f8ae22a2a20ccee115810b265c28b1508310aee9038da92315001e3d4804707ea001a0dec5cd100e01ac1bd87cc800f001c2e687a90f5606f43a288070ac614fc34f41bd808e558439288070a7e1e0a034c2e90309001e00c87a9008e1eac003892d000e00640348ead0f52011c3d582bb037a091c1648aad14ba0fd431488811b3e40da0dec0190f52011c1fa81bc859301a400c8ead000e0aec16487a9008e106c53083f51c850b2653a8a5f08362aaa15dc007003201a43d4804705760fd41648abb05c73b1c49442c98f52011c1fa8019059229847218a5c85931ea40238069255e044c13080191d5a1ea402387a300b6272c5658aad15161a24375848b06f64ee4b9b8d1922be067c48c824b248230b45e48bf309fe474422d8b810d520b2441b42bb8f461b1c003806900321ea402383f5241a09b452c89b914c109b61fa8113255e24a454540078cca1744003837d1a8108d61fa8945119a26620f6c2b5030906f653b8a731c8629d2003c01900d23ab43d480470f56001c03e83f50e221a2408f9507150d047e08f8a8b1c862a2208fcead2e3901f64318ade800f015c03480190f521eac03e8b7116e631a435b842b0e4a001c741811e800f07842e8806900321ea43d181bd028e065c7b692fb277a001a0dec01f0f4630a40498f010379047e4c58323008e067ca589043116a266460b91ff26be009c40d909e80fb1ea400c80690f46273403e87250e7e047c36a80d51cd60ed484394b123fe262a03ec80700d21ad403e82d72fb208d42b0801f08ed047e4e6820b0ba2015c00c87a9008e1eac3d18c5d0e82078411a8147023e06f43b7407d900e31444e680690f521eac35a878f08ee1d1400f82350fce01f2034c0190f561e842e188070576327c32c81ed0cca2c1c13586b50d6e04f423682d701e21e3c03485a683db07b432c82bb193e201c2e180190f52011c3d187a100aa5bcc1718c5d0c16169c1368195031e1a1c97d855d0f1219341448f09047a067c7418ceb116a22ec821889d151643bc54341ed8cb20aec34d87a90032011c3d5909f21422a441fa8c83133626844558da9104a470c5b281ed10fd196615d85c30f423b6433942bb900e00643d480470f561964bb282bb125b2b3402d8a668577196415d831786f60c5a15dc8070cb25d9400c87a9008e0aec53b805b14ad0aee03588070cb25d9449682bb14c924b612387ab00d611fc40386592eca1ea400c8047124a2ab44e188c8924b1a2412390d309164c244a4894f185a22745db8d1914c223261fa8245119119663d480190b86011c3d586590cca14fc388847f111e218c4928a8b137612a45378245048e2322492c48b0d1200643d48047124a29dc87185711f8d249634487a11c9a5be232cc7a9008e1eac32c8a91122a299a32cc7a9008e1eac32c86892d4e245453246598f52006402383f50cb22a2c7ee8a588cb30fd41918e4524be3cf21b4d23b1f21000e001865884df000c1b4405980b209ba335c0590cd5241e02c8a3091ef01648f048f38006016448344b78006016425b48e580060164525477980b21de2284c00300b21422401c05910052346001805916d10d4602c800306a108560018059042914de02c80030a6d0a2e02c80030515233e02c8003164506b600180590359233600180592281232602c8dd6915f000c02c91528913000c02c8488908b000c02c8b988687016400183429083000c02c8e72907b000c02c8c8a9073000c02c9176843b000c02c821c81d30164074483780b24dca0bac05902e9036e001805901b520d602c896e9067) (ReplayFast.packedGroup 6 0x1ccc64140cb800e032c55d828b138229840e78a8b0f8a170c1e786c71592075c99282eb0c2e371a145c1cf1516032c55d8801100e011c56483cf19be264c412824914c20fd479a4249800e57620e7c1cf000e032c55d837b062e20048738c0e839f001c6bc40cb800e032c0e78d791515073e1248047042a2b2c0e78a6101963b5c556845b0b0e3ab46c1890b121e31144c68b0d1ba62c44175806f0c2e1962124c2151596073c53080cb1dae2ab422d8249159218746c140cb84922b240e78a6110020a2c5668e611516337c4c68991121e31f440f8343155a174c065434385162b347308a8b19be2634487821511062b2a145c80104920854565828b155a3e046cb428b839e29841bf80071d8509260e7866514c1073ebcc8a8b2d465e6454581cf1cc22b320e7d7991516001c0e78aad178e17347c085871d5a2b241bd821515961a245a589331b61073ebcc8a8b042a2b2c00389cb1af25a8c7308807008e2b3456486891b021bac6b98731039e24d449989311b4a2fcc5e088290686203c77d87e10ea60ad20e7cd810e621bac3448d7303ae116c0e78db120ba0a2c2c9858b01b203842b6818505d20ad41fb875304924c5c3f0428b9216243c5e0898d101a203c9514215842a0a2c40080468517001c1458a7707ea19ac04d8a8b20ea341c6f2466b959a227c335828b14ee25bc3e6489f842a1f6c335880715920fd4621899917e6266c63e8f81000e3ab466f86592e8e2a2a335c215100e19ac53047cd95160fd4ab5466b8fb61b1a2f7d3950ef10a2e3ed85ef0cd6319c3e68a8b06f608c4145805502325d9a145c0070f9a2a2c5e382310cd62aec2f78aad0fb6272c04d85d11d5a2b345648f810916339c640903518d2387463e83f7159e1cb414547cd800e1f34b9785d12a122b223e6c66b15765e64530466b8bde001caec80550cd61f3454545ef800e50e42f78a8b0646578c5b28c27113d17be003943914c21f6c1bd93cf0aea2b247c083b90a57075c6e342158bde2b342958a61042a011c00387c70cd62a2c1bd8a770d8e24440de8aac8cd7245453045ef8a56298410a80471c42393c56485c315760eb4136452b8a5632ec566452b800e5ecc53b8215008e0fd41238de5191a2a2a10ac52b05d6040c56482150bdd0bae003819f29da0bac3fb4215927a001c4e597b3203632342e58a77155a2a2c55d8ead19760854566452b800e14ac23c8bf88a572b3430b8103159224f42958acf0d22001c4e58a07155a282c53b96a32f662a2c530866b03ae35d2505c24712221bcc7148a610b963ab2504ce691575280e50185b08a57315c39a8103000e1d6c2954a079592001c6f3901b15765864530452b8ff214ac38d4a0388f232f2500cc37067927fe04b80930c8d27ee7058f4093ef2a04535841b156d085e3ce8b85188a085a0a3c1df2596051a4f9ce190d6d27c646c891893df29749928aae93cf018c47149dd88e6457498548e990022d7c474853d8a7a4dd24eac247000e2cec8e183e713aa011a4e4c007066a0abc888496f8b960df44b748f591ea138a4d5c0f70b55269e04b876720dd268e15a8fee926f01d449b499d86f24e1a4cbc08d0b4d25be07e8b3f26ce03da4b2c097012651e24add2cb01a5251e531811317d524b60038647002a508c7ca414b81fa0de42e480512c664cd40a540f38f4a03ca47ac8f905b920b607e8379046220b22b2d7d92ede3bdc2b248c58f42206c07b413188ea04c245dc0070b862e2a3e6c7cd2ed5226e5338087159921a655786f315ad20de6768dab238506be00396bf10021d840d786dd0a76401a40dc2532079200e03882b105ae2dca3f3c00711351f36118910506f62bcc2cf882c8f574d2c07b47a981f6066a2d0cad51b62299209ac5c90b5904c639f86bc82374904b1340198af6010447a85a10f52006419a87a7000e07c43c48af106ee4b2200cc7a90b4204d400c861702622664040cbf304fd00660b887a9026a0104023801911ea168404080950af6336c2fe8f450c0e245c08d81f104fe261c3d585cb03d207241f39561118a50fa3d5c04104fe261c5e081f1008e15ec2d480d5190a431c54641318082320c023411b8236172c09887ca826b04d43d4c0810af65c7c27b909d266e0a9ca1882e1235504d602088f50b4204d43c4cce304fd04d657883771fe655dca99935e826304d409885a8871f48cc701427f83e21f3a0a4c149028e09fc1c14081810205c41c79575054e336c020833d1bb2008c3d487890082301c3d747a9867a31ba3c4c171071e55d4020833d227e02041538dd907b20ee447a81c30af600640238e3301a603543e989871782578c33bcc8515190e3e040833d0af6071c0e2954d0cee4272040c33d0af6020400c87a6810315ec19e8095071e3c2430b87a700820ee42d087af01021f444c68987183a2f043db960915e116860b880950af616843c4833d227e0edc99b9575213a071433b84fb18fe144c0ff86b68cef05c41d8913f09de4ad433b80768f131e2439a8b1f29e20a9c99b478988da007c2d0817101262f8419a974b2aea007c049857b266e0acc2d58e57235516860b881c72aea1684ba58171038e55d40e1857b282e11b439a833d027a034a2d0c171038e336caba85a12e951e0e04781730bf513069d09241054e05cc26444938072259a231c72d0e56)) (q (ReplayFast.packedGroup 6 0x10444e78d8d022636246c896a3123224849958bc911b222f4440806d1b06178c2f2837307e60364070842f065a19340ac415f806a001c0af8ec328720df453c8cf11519057e0458587020a298c3ed876e8117161c20884c1006a022c56e88011c42402c13884bf037a5a8c0af4271800e2bea045c08b0b0e1f6c08c88411519022e2c384c100824eec0238119033e412454640358b0e00d4546808b04e2298a299cc4d0039022e01a8a8d155e161c00388830082200400e856b0fce175cbd98ad7011629e42458921064614cc45e89d515b11f9e01a8a8d110620041e78aaf15aa1f9c56b8c4115aa2a3453c8aaf064640e42c18ad68baf175c41d8883808e00d454688698b0e130442093bb2092067a420ccd7003920ee4008cba8baf00d45318a8d0b0e09c613893bb0c720072138ca8d14c6432c0cf40358bae026c2c380072ea600d20e9cd39127900d62eb804715ae20ec02a858714c6041400e856b0d362abc4e7976b265629e4434804903a6210444488b511da25244cc827123864d1401a8c8f06260cbc244821c90830fd42b58bc917e6236422b815d0b161f3c3e98c0301b20b2c47988f7065a3e3a41dc587020a00744e781210d3e022a2ebc5d715ae2abc56a87e78982365a2ebc5870fce2004b5f8e2106fa175a3f3c5870231022e260808a83d3063c0f447cd86e234c4095470d92a6259c385870d0662137c26d829500d11c1640391928d8f246463e8bc91336360c2c684551081187e0b683b08bc311746c1459d9862268a256c23d22290c0618084ac8b07040c3b096af13fe23a22bfc80117f11516049840b17c106ce19b81b2898313047c088010a5d131606e80e500d113060038041008e13040cf84c5075a028c82188b513324b645f18b0e898b010426284c1033e011c08282490a8a028c82188b50b0515162628105049215ec260819f000e185c1bd90531076015499b976b0a8a3d0494c957528825194b3245458082011c30f81f10b3a495a262c4c1033e010402384c504ce0eb4a5c93b68983001c0208047277613042bd8545276e0eb405183230afe2dbc0b7457f814614bc0238007098a15fc7b587e68aff2fbc9d745458082011c1fa80072776130430f857b138a375400380a3110641d4873837f098913062bd80190c2e4d6c8128e3300ea1ce4af6857f098205cc051913f19be0f9c4c68da91a22578c08491588a5f001c30b85450c3e315c7c085e1033e4eec3e285c70a5d17862a2861f0c2e315c02383890bc21d14846949a8bc3185c2a2861f18ae011c7c080070bc213146bc80a320861b1c45a81051382160a2f0c6170a8a187c62b83bf008e001c36393b7136252d418788b50bc21e3a363c389222a225c11e8a291f9e301c45a85e18e4a45d22a2c6170d8e3e0429e819f06560efc382801d0a8a1314b5786590d2252d445a88c107261784b9e453d800e14f2382c3e71f291b1e2a284c5000e010402383f50d8e028c3e283ad276e27144cd8da5020a38f42e386f32c211b1e020804707ea15142628007068241d436389c5276e1f1c59883808d8f01044de45458d8e01040238545033e0fbc0038d790e0a05047108d5f2f66220c2eb87e10e8a1b7425f90068e0b1b1c02080470a8a067c1f780071af21bf45d389c10f8e220c3f089c50e8a16749db8a550dba3edc80345458d8e010402380071af21bf430b93bb0af600645d389c107ea1f3404b854511061f844e2859d276e3dac36e8e330b021c12441c99b1b52160e2c189468a8b15ec37e87630a8a50fc2fa8987266e181473388b08f9b0fd402a86fd002a0c6c74387451c2a361c3f0943f0512266c453820b1b5202a484189468d8f001c30b8f810d8e14f40cf46c7800e35e41c487c706fe160c546923112f519ae94f9101131a178442746598b062b5a262c58314f1093e262824e8c3f2b642c1c61f0c32011c020801c8a7b1fec3fb840b0ece24b2297c0190af64d6c71990250e720a9caf6857f0e3e24bc96e97ac86875e142f6431792ee25d47a18b1510290bae2af84d6858b01441bc90770a5d0a2e11d88a484d312644c1421587a20b1478541bd8ec20f7c9ba40cba542347200ec1bd019629dc10a8acb04d22a2c00e8b11227100760658a7704d22a2c10a8acb003a20040de80070eb6315c145819f1cf614f47e2428b942244e44538725117e221a134c21515960eb45668689003a20040818ac9019629dc00387b1191a1f14530826905d6185c5059619141109a6b818066837b032c53b821515961bb456681bd075a2a2a0dec2150196007453b8acb0df22ab4ba48a6126a63ab455d82191655007600e819f019629dc10a8acb037a09a454541bd85162b24403800712d606f200ec317003a0df40dec04705162b240658a77042a2b2c06481bd06862b344928aac803b0a2c5648007003a170c8ca401d842a032c19a8007003a27ec502401d842a032c00e83db000e0d6c2c192471d12340a2c1c28b0b062b2230ec80712d5007619a835f06ba49842648dd92e62062400d801d01dd0d0e0658a77042a2b2c37c86ed155a403c566428b85160c5e54582151596032c5f78a768517011c0e78abb000e0a2c4f6837d1c9e2982145c1cf1576032c145814f14c10a2e7278046839f011c0658a77039e33c454541cf8c9e3e042c38047042a2b2c4e58119159a) (q (ReplayFast.packedGroup 6 0x27041be8862885306ec8b981e700e6063c0c985cb2585104623985c10ac60ff426b822f00a50ff623985c10ac64c643368e0887f71edc4bb897f1e163c1c5f99285103e0f543a7874d0716204a1b9c0f916e50cfe26d85e2864f25fc40f897517824522184c1d51b8d0c1e5b385a70b52146c308818d168d0ace1578eb904db3cc442641eb9176074e0818047006a2b049088103008e0d0401a86652419074664791170569032619c88fa80fb266c5874079815e0dc201ac0790b0e00d408180470192041400e856b00fa047e95590d880fb074c01a810300f203242c38105003a15ac003880712d635e40e8804700fa047c392825b03d6067c12ec62921c1096e03a858483d70cd40038d79008e49047c89261054e504c18f80d50f1e05743a28e491215074e03c80350192161c082801d0206011c04981d30e8a409413f89871782448a0e9c58700f200d40648105003a15ac003880712d635e40e88103008e01f408f87250fde1e3a08fc56b0b0e1f3c7b2898d127e243c63e858b0b6a0fec22a845d08b603640708a730c422aca03ec47f03e244249ec89412dda2b9a03cc1d10b0e00d40818047000e07ac403807903a600740828d5f0eb2396c1c08897200e50ac331929926d501e601a8807023e01e40e885870206011c2e88e1f2e4a041423f807d0e220074344856b079e1f4c447898d08b63ec208fc0350206011c25481d1150e01e4547858704b6387c082811f1521096e12d8745006a201c0f581d10b0e040c02380070a2a074c00e8105277639b472d881b112e10a47e58fe5067e51e212dc0350206011c254807903a2161c3f0899b1b52369412d8a5903a612c400e425b900e174470f972515225a9c23f94c483d701e401a8103008e07ac2e8825b151e201c70f972515225b8469a8a6e84b700d40f585d100f207c40e885870206011c4038e1f2e4a04149d9910908fe1c4400e832316f107ae03c8587006a040c023800703a6007421d8381100e1f1a0afc007171501e603c801d0ad607442c380350206011c003825b03d62e2c2e88629206e246463e8bf311b2266c3e9815f0f9d096e01a8103008e001c5bb81d280f307442c3810500f207ae00388a080f300d42c393bb033e04140e88103008e201c70f8d5f00f21d140f58b0e80f3001c36f8fbb04ee01e20f5c99b133236a48218d5914b1074e2ef8cd704da29620e8c035000e1c12037c2191b5d01b612d825d060e0c247ba40458056009c2c8403d89b2491201ac06f00da011400388012d460744ba48053006a0cd429e8e7b03a63c240e3924107b21fe401e855f2fb21d6c159851d003e49f201ac06f008a074426097492d460d040368035033e07ac138cc570eb6200400383fd214642d20f5d6391b525b540f58cd883a7001c4008e7b0a7a42d42a5855b26e90746022880100de161c00381d28137322459e406f80de048403680450082007401a809b006a13040228041003a15ac66f83cf0a6628644c689871322371c4878c7d11aa207c0e88d830bc6179480f8e7f1c4a14b413885552f22240443281a8839f279c230409b952226ec04d9749150d026e34f8c9c80df130401a961900da0114020801d0ad6299c52c832300de5cd4532406f94b20c8c0368a6709820114020801d0d36286466f83cf09160d240e7832680db0114020801d082201b403783ad0a2a5f3c31c8bef14ad01be04d806d08221b5c022406d882213040228041003a15ac01a806f0d36026c0368cdf131a2644191890f18fa207c1b9884e80df3984022806f08221304020801d0ad600d4be7827f131a264448788ab103e16342c58db114b2205c0544411808a2004620900b0b060112193c56b0b0e26344c3890f18fa2354605858d0b163d3c41185e30bca02c4281842f08c21a440be882f11ba213c43283270662296450e815886e742ec6058437203d09c685d8c0b203e41445268436839f082c63440458b0e00d402281cf277604140238119098221ca022c2711336243c4cc856b25520112138c271006906a6058817d02b1057e16585e502fe1c942f1850509b21f8c3ef82f703521d1438085310e365f82022c035008e161c0228373039e4eec741815f06f713043f1437382be09c6676804682bf26645f9827102be0072138c5870fa604149dd81192961057e2c3804713322fcc13f86fd0fa61f3c16588d91336243c2b5861b0bc61794282817f04e22cf41e78a870232057a138c9d311ed057e023899b121e2cf44e187331565037640882d2808b00d402280470b0e041400e861b019b320c4cd8999133e243c40f8b97011719540eb88cc808b011c2c38007008a046426088730ad2328c9dd92ab123200743ef8ecd0199011602284a3006a130435f80470b0e001c3d881190e2221cc2b493bb003a1b1c06688b709022e0c72d81f104fe3d344c58f65131a03748968a50808b022c2c38047006a001ca1c8045020a04641144045803a001ca1c8035008e011430d8d7714b1011601a8047003a001ca1c815f0b0e04641bd856b0b0e0114676899b133231f45a586890b69057e01a80470b0e001ca1c808b04e2057c00e4271820a026c114415f800e50e430d8ced1332267c5f9881f0fa636c41dc8a5906f615d2045c869008d01b652c8ca31232362201ac15f15ba022c26080352e92298c2c38105003a) (ReplayFast.packedGroup 6 0x1c462e823318e636e231fc01d19ee2b4219dc01d15a202445568abb153a07f41df8c0315160f344c386f507f60cec565882d14ed024655d8091159a18fc56983f5031225dc4ba8981183a2fcc5e08825240e34343f08a8b159e1d1432093191806214c54e464181d2158c2e083a10cfe072c21183bf153a06447b1463f81d200742b185c115a2201490988210d0a18fc3b487670eb6003c0ef8a6118c21b149638aca8c7f03a4402868503961ff41f381b91f46358c1df83cf153a2a2c19a80fd2e164cc43c941b18c1e065407f8f5f036117ae00e8ad1016b1ed40408976812302d455d80e90ac617ac0488ad3100a1d843c6882105b61e522f5c01d15760f9c56880f5159629dc0de8d4b15a6103c4ba8bc10bd61f8439281f10e8a1a7c092c853263102d600e8ad1157603d456586bf0c9e272c05a8a7707f6352c4bb897d12ea26042b18bf3111a2f0458a8825037a2b4c1fa8e930fc245c4ad68c170e8a17ac392872f0e4e1e4414287bf061e21d480890a9084e0764092883c8bd7007456886ad14ed06f62b18805037902d62b1809115a620143b08e771a3902462e083f5031225d460e8bc1162a481c3f08a8b0e8a222c5308f3d25360dd43ce823d016a0242265c01d15a2272c2b489d902890e8607b83a10cd903a60748ad30c2e00746b38ad081d3007456880e9097733ec54544b18de21ee2074c01d15a219a425d84b101d2040605d87b681d303a455d801d15a218fc33484bb0962185c4e58a9d054621f49508acd159e132c55686ef1d2e30bc245869112fa25d45a78c45219e370c36987490201132e19a887d100a158c09384cb24825002074c01d15a219a417284bb0962185c4e587b7098e365408b80bb153a0a8c56680e9065a09da05dc981104a25d458a897711820fa405d44fd8f1e199c3c840bb86560efc7428f79072208f405d44bb896212ec27e87ed003a2b442048895153913f600e8ad115a6185c1f38c128977071c3348412896312ec25841b183622a2a25fc3cf1bca0c8ca0244bb803a2b443a286171b6504fead8813e89631c1c56944158ac61e32097c01d0f722b4204fc2ad054e027c00a84e9260a04ba0eec51903b90fee00e8ad10df61bc437b8aad159a03d4565439d8e5e081219dcb1509610b1607b8bfd0cd90a6e3448829119d052e2e482c5029509de08a85ec84030fcc16e41fd871206c600e8ad10f6e48b454e4189803a3e5a0b0c01d15a21edc4bb8bf323f6161c756801d15a2272c16383d304421edc4ba897717920f3c54583bf153a0cd41dc820b02c2163ca518a8a82c31154350800312cd052608b8371036236520a2c7b712ea304415a9157030904ee19187b712ea2c545e0840512ee22a45f988db170e3bfc1b8915723ee17ac6ca40c586765902018c7610f5a1f6c1f380f50dbe1b74907892306a608f41298497038606e420580c5018e00c409d943900a20512018c48101ea2bcc463844b0062162c4858b1519d503163d686dd092e4e2c3d686df0dba483c49181c3037203d409d80510f5a50e424b82530f4e03140a2c145029209dc25d86b88277102c3ed835300820f9c09d8103296233dc25f413b97e200d48438641097e33ec74d40f598a61cd40fe847315e60a6c98585c70d72082c629872518ba08040b087a301ea06241d8813a831306340c4894284f3044c3e640f598a605843d687a318ba29540fe8f2908e62bcc14d930b0b924e44ba586b90e4a0f9c13c894301ea125c5ef839d16b213f40e39406873b105498283fa84f3181c7c087cf04cf26344c38da917821f8c425416198a607f462e829b2616171c2398af314aa3ca42e493912e961c943d38a3904f20c8413384810932125c6978b4901ea058419e839d1286064c36a87611ada19ea36ac6df047a1c141f386d506dd1c160e486171dd2509474286d5916a2fcc827427983fa11cc35c8c530dba1b8c3be827884cf38544914201832a008c4a141fd85364c2c2e485c7272211cc35c8c530e4a128c52a8c5d0e6a1c1411581ff03fa0804652826707f70fec2d5802322950fee84b86d50769099e13393fb292a0fea382cc5318ba0a6c98585c90b8e11cc7eb82b701fe16ac011838706bd0a6e38887a11e5e11ccba586b90e0a279436f87451d32273407b87a518a61c94251875918ba0a6c6528b750ede16b42e085c9218a099c1fd8163076a0edc1dc83e713121f921fdcaa715522a145528a5b153e26fc1fd476f8f4a1c9498c8023031a431413383b51b962aa209dcd6d02751c463d08f2f08e65d2c35c870513ca1b7c629859708e631743be80fb1c111c1623980f704561ae236bc7590f211a7e2b187590b823c54429871d055e03dc2d185a708de03d403b466d81ee265a078c0f1028d198e00c94f1067a05cc1db917b055a0052326d3490cd118e64bb88d917e61f3c45981a08c431c948b68f0b01fe45822ebc7ad140516d602985c713b90bee3cc8bf311b235920e7c3791da6042445b400b8d6e1d843d682fa8003002c00081ce8b0b1f3c3e989d90b070b2c28588f68aeb249c4c68bfe8a672e343404531849a0fc41b7451b930220944ba8bc112ee2fcc4078185040a1f8429b88711131145637882472cc21ed225fca6b154e2b145688c3d152912c653094af153911fe01a8ac0887722a47c3443795be00d4560800718b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c0048b0a80cf2fcc3e7872f09ce46fc4228ce4809b4054009804d083a09ca01fc01d15a21a6c0488a8b001e04a401f806714ee352c4bb8c2d025e03f40ba83b9077e2a7419a815b06c62b341058237208e24dc69e4175803a2b440338a770dee0f32097c01d15a2019c53b86f714c20f3400e8ad1001e2b240338a770122161c4e583bf07a62a740ad8acd1a96260441281d7042a25fc40f88611eb656e432d822100c614a442a89090c7e1552033c587003a2b440488a8b001e2b244e58067159a1ba4344812f12ee25f44bf8bf3169e218440f8175153a0cd468487cf0fa645c439783b907a608840c2806310aa257448481fd14c2075c413903b0cb6004c29484ab23061d5c62541fd81fa4fc20bad28f025d019e00e8ad101222b4c3d680671c6225dc5f9817502b72b4c3d6812901223754545406782522a2c00e8ad1001e2b24556814b14c21edc4c0882500ce375454e403f95a60074568803f07f61ba453b815b159900fe34d803f0bd504a609480f68193032427041c18d9616ea0d8c83310ed06b63958e02829b1cb41e38f0a8253007456887b712ee2fcc01f827f0f9e1f4c66f872507722a2c0d9822b0b321aea087c0d501fa1974530403f803a2b443db897717e604a401f814d1596043c54e82af27b61dc45b68eb10e3a144c03b872503621f4458683b903662a2a087c975162a25dc00e8ad1007e0f9c0878acd20860cac545908106e20cdc1158a7717223cf20a6c975162a25dc00e8ad1007e0f9c0878acd0d12053454e904315160cdc1958a1506e229dc79e8223172105364bb8bf3025200fc15793db0ee2399c38e4129807e0f9c0878acd001e2b2400e8ad113962b4c09482af031225dc4be897517e62d3c5e087e12e2a305c3a286251ec61c740bc87250e6a1f4456586e9119e0b1c3254129881e00fe0878acd001e2b2400e8ad1139600fc56586e90f6a25dc4be897517e62d3c5e0812915a62f6c0a68a9d209a100c1e488ce829b2b4c6b78f7482530534094801d15a21e8c01f8acb021e2b3437487b512ea2c543448a9d03fa28545458a7704462e446ac8a60825304a414c801d15a200fc565810f159a1ba43da8975178225dc5f9800f1592272c56995ab17b606b45458f41218a310cb8a8401153906b600e8ad10dd21ed44ba8bc1001e2b245ed897d169e25dc5f989cb2256410c77f8a9d119e1894b8a403f821e2b3400e8ad1007e2a740fe8a8b066e08ac31087b712ea31cc58a94b514ed00fe01f814d8eb63dd201fc01f007e2a7475c92b5031645b409f8475215d00fe569801d15a22f5400e8ad1021e2b348218a8b029a1ed44ba8b150e6a31cc01f8a76829b043c566801d15a20fec374839714ee3ca4565412d9d724ad40e0818b003504a6094800f0eb61912094c01f001e3dd409486450fd204b438d854309f207743c641299eea04a42a1871b025b1c9454e801d17522b42094cf75153a007c006832b03fe04a438d908b153a043c566801d15a21edc4bb904315163d0435d85671f122b2a094c01d1bd62b42087c10f0ed61eb4094812d16da4d5436f412d821e1dac3d6801f0a823f4410186de82530ccc087c01d15a2003c5648ad3021e0f9c793410f95a600740878a9d15a21edc4ba800f203a2b22087c7591ee903a620287be814307042a2404f839a043c094404b83e24a7a007c0911516012c1fa801d15a2003c3db8975162a2f044bb8bf30c9e272c4ec87e11906305c3e983d11d26455c265851b05ea2202025cad3009e2ab4050854f100a0074568800f0f6e03a44e5804b1bea2b32025c56912ea31144be8b4f11e225dc24595590dde06b48448d19095e12d408a844d00960f0441540a1809e2ab45698805003a2b4400787b712fa2d3c4bb8bf312ea03a44e58c03153a0a8c43e8569159a2bd424586ef035a5a0c53b8689029a2b2a027cad3100a0074568800f0f6e25dc5f98bc90b0e03a42b1856918062a7419a82a310fa2b34027828d121a35843e987cf089603541dc87252cbe0d8c25980a1196e0e1c14085b28143158c3378193050601dc7528236809f128c00e8ad1001e1edc4bf886112ea311458a80e90c9e272c33e86830b9e072c5308f3d1cea362406c91f71d1e04b424786cb1f3a0cb400183c1125620ac31a804f048e0172048c01d19f62b42007c01d15a212ec00e8ad10f6e2aec19d8ad3001e2b2c0488aad003a2b444e5928f153a0a8c566848b035a29dc118813101422dca007c01d15a2024455686f50f6a25dc5f9800f02eb300c54e400f803a2b440488aad0dea1ed44ba8b1512fa2d3c19d8ad3100a03a44e582a3159a1a24a90848b0e8a2efc16887fd02ea102c2048523001d0d6e92084750d7608ac1ad89aa8c7f012481d433b803a2b440488aad157606244bb8c1d17e6481c54587cf0e4a0cec37a86670d6e2b2a19dcabb01222ab4320833b031225dc5f983f52b5a30b44ba8b151782272c60e920715161f843a283350c7e1f3c39283d10772305c33d8acb0bd61cbc0c282210d3e0d8c1058e93136a0ad40018efc8d3f4c6407f80771ec6158404684ed15fa148233dc01d0cda03fc52a80768cdb0d8c1af81b3046203dca484667803a2b4437a83fb159608c453b4641803a2b443ed8091155a2aec19d863f07720f3c54583350c822b2c37a85eb10a60a9c7464641866a) (ReplayFast.packedGroup 6 0x1a3c5c1811502fe01a2103c3b30e422df421f85a282f705ec58f41e98b96057a038c007001a050c7198071032a065c07d818f0766198c5a482ad0e3207a42cf815f053107a6003800d0286340c7a38a011daa15242e185c7093e00543b5820680e3001c00681431a0601c421f8719232216aa038c1430eb6001c00681431a0601c42e58b490b8638cc390817b1e8e0e7ca3983350e8a011c3228f8103d2066c0e587df13360acc4cf41e98b36064c50081c90a920992038c0071c6600340a1872102f601c42d39319032607a414cc75b0c8a072481241e98012050c084875b0e8a134c02341db867a10fca1841bf8e362bf42768ed500ed050e0a181bf07560e7c19e8007001a3dd40bd82ad054e03dc0ed871b15fa13b4279807704ca3b542e185cb16920cdc32281c90326063c2d541db837e0cf40ed843d02860ab414c82650756001c0068f7502f603dc1d485ab0b46170c2e385cb093e2d240f483a6875306fc19e81db087a050c156829904ca0eac003800d1eea05ec15380f72632147c13680770b8e172c0c9849f16920e9e0e4857f0c89076e0a182ad0532099438b8725037e0eac1cf833d066a001c0068f7502f60a9c07b8fb9186e1194234807703b64c642cd819309820e9c5a487c50392200432243a7800e092402b9041038a1ffc1bdd2c9008d076e1bd81db0f510dee0038b4906f61f140af85a71002063c103437b800e170c2cf84c10336072c21487ff008e1f3c4c68991056736a440f8655128d0a6614c8725037e0cf40a182a7001a3dd407b8007056610f42a385ab0ffe4c641b8c04709824b22159c1430e2e06fc1d5839f066a001c0068f7502f622ec159833790022cca159c04700121c9400386450a9a1f3c2a78785131a26443e28da9103e172c6f189468533050c38b81bf067a001c0068f7502f61c940048299000e30dc2cf87c502be20043c286450a990a6600384810a8e1ffc02392771de909b62d18f370a3e144438d42078c8a07220dfc007001a3dd4888417b855a0a9c00c935b266e00542a1917b0f060eac9594143801a3dd4003814302f65c2419e417b9e8e05cc1db4143801a3dd4003814302f63d1c06183b682f705ec0a1800d1eea03dc19a833d0e4610fc2d185cb257e425c3b9417b801a46440df80770e3a0b841d78611066a040c391804706e212a41bd414382f6050c0dfc51f0a221c7a0a1c00d02f646440a1417b801a3dd407b80070b4e16ac2e3894d2a7d050e4298076801b050c1d48007074e3d1c00680f702e6030c0b381bf05323c1438f817b09f2422c28885aa82f74ef42a18b5e801b050c1d480071c6615ec1d38f47037e0a647e8800d18ae4ef20a1c207056605ec1578f5f04da05ec7af872507720abc00f820707ce050c19b93db0ee2003462b433789824d7c023414382f6081c157801f02064ef40a18fd0851f0abc011828e82f7001c19b8f47074a05ec39181430e4105ee00383371e8e0e9407b82b3040e00241f384ed087e13cc19d804702f63cdc1bdc4d900120dc429f862920fa25121b8cbdd03d505ee02383890b86172c26087e304ce266c3e78da90e4a251c38e82290e8a55440bd433b88161024132433781ee001c68143339bda2962168c11d01a50ace1038009000e0f9c159856701ee27247af83b924820f6c23d8745205e0a640dc840b008e1f844cc8bf311b258b4147924509b2143416884c10bc50b462e1867e8567001c6ea4299a1e2489a103c01900820f9c9de8413244e081c66d88bb0032191a103c041008e17fc99b95ed040e0ee43e9898717820dea146d5a3056505ee30d85712246267c46b85e30bca207c4cd885d09a6009432a865302f63e4c280886503090a0e9208b16843b23c410e428183d62a22139c7bb128908562d18b7b0b5506260cf8aa682eb011c578416189be136c034415b9eea0cd4751873506b61c6c04f8c14821f081493c40afa5120882048c73518a6007638d92dd0f19003ea01871a801300745688009001e02645644079816601e2004c0911516002454e8335021d0026057800915960244545801d15a2003c564944d14c220b453b83fb2521043e05780911516003c564818912fe218408780911516002456580af02522b4c54e8b2f159a06244bb8bf31baa26dc094801d15a2272cb2f8363046229dc0ad8386815f007456880911516002456589cb15761edc4bb897517922fcc58a8c4513b2300c3e987cf153a0ee41e8833502c203541af836304620e1c0908ead0b16142c0c2822110aa039c05980af1d1e17c20b0c01d18722b420adc3fb00ca2ab42e490c2807f330c16e4009807e2aec00e8ad1001e2b240048a610f6e2604412897f103e25dc5f98bc9185a075c4e589d9042a1f4c3e7872f00c62424009816108b61bd4809412f8f321a8464a4009825e002400e8f0b15a104be01f8abb003a2b4409786a3121904be00e8ad1007e2aec3d98977025e1e643cd91bc825f00fc756803f003a2b440078ac915761ecc4c0882512fe207c4bb80091396236c017832d025e0fc4398806703aa43345e5865b08aa0f04324412f88464a540ea806790722f2a004c091007e048400e8ad11576272c3db83d107a625dc5e48bf30f9e1cbc11088550012162cb1d85928013048400e8ad10f6e25dc5f987cf07a2272c1e9872f044221540c28bc908aa)) (q (ReplayFast.packedGroup 6 0x122c05080410012046448c8949193a4cac62441198d360202050c05b0916006437584a3117600340078d990d36011c8a783f5190a50344cd8da52901016e45d800d001e2b9c00c8727000e196456b801b008e0fd49af8e4f079e299cab68a908037003c00c869b0082200421b889a8033003c3d8801b02ea0104081805b00322b5c49e85cb1135006602d87b1003605d40818041001200349a9801903e22b545588d291232327200cc7b1003605d408188010a5e016c9a980410012003c49e85cb00aa15c481b891917e60064bb58cdf06662a3200cc93d0b96200400387c729da040c29e9353001a23a41c0854b0fea0cd400c80a11e1253dc11583db1ecd016e00787b1003605d423f80411d5a040c004800d000e2004297803527922af449e808714be5ecc2e98a752a522aac3798e2880370fd400d899b134222ac6d48c7d1b4a209402d81190286058c1919075238a2eac054836d097e092c8c581b1043d058e00681f10e4a0fd40078007152222ec54682292bb2314c537956f1675050e1fa801b133636a463e805b023200340f8800f000e25bc0a190530b69050e006805b03e2003c1fa801b133636a463e811912de0154bb58335000e22ec0948c6f07ea006c4cd8da5001e36a463e805b023200340f888bb2a8a25bc004889b1b4a003c45d800d2a8a04b663e8c9c825323bc5574119806a0fd43ed800f27762b047568f1323162a24a3f800d001e5f8c9dd80072e8e39e202dc3f5181a006e01a87db001e0034a148c831176130200cc0ff0ce5003e00c83ad00361c9402d800f000e03d435a846d13e627a44b2825880b7006c00681f08037016c00d8370814f2cc47c6405b97ba003a00cce61001e415c003805b0f8a170c00d80470936006c02384c1001e001c19195051b5231f48e1823d0dbe1b8c70a848100323bd4004405b801e2f74007800d000e016c2bd801902de3dac51c8a450b020cf202dc05b001e415c00681f10f9e029c11e89871782130400387b10dbe1d143ef801b02e9029e00681f10f9e130400d80a680e331f403840a7931a36a4023826723860c8c254405b8012003c82b80071002011c053823d0232016c531411984520c8c41b40a781ea1b7c7de877b1bed01c62b88b27109e1a2c534400f806a003c00dc0070ec25abc40094ed1f8a1ddc9ba96bf0f2a151c13d86e0801f4eec0048047001e2af4676899917e6046466f8a88801f4eec0048007014e2e2a006c00d003601c40078128814f040c02383f5006a029a007c0070eb21cd440390af2326003a094c01b0206011c01a800d2776001c56081292a523c4c1fa8c83133636a44b085d1171504a60388735003600d40068c73050101c600d8035001a001c038812903a6201c6bc8a888253006c0818047006a003403883f5000e04a454484ad1bc904a600d8035001a040c02383f52776002488280a78ba20b8a038c01b006a00349dd80a71582001c3ac88071de21b7403886de814f006c01a800d14ea2afc4e38103008e4eec00495290dda2322038c301260e1c8a034c72509b23d3200dc035001a271c9dd800907123ab4260801b15120c8c66f83cf2bc626344c383491b52213c46a8ffb03e617942f180b1087206a200dc00d27763ab400484c100360ee43e9898711aa178c26c83db00d23c14053401b801a00d49dd8ead157a13046f68a5f06fa001c4fd833500d2002482d835f06ba03bc6ea8445088e01c44c388d50bca05441da83b1054e0cec00d807703ba1c6c39d854d1d6a1fb46bc407180d21f3c39280a680d300d40068abd138e4eec00486fd0712001c0238d6924fe320c4cd899918fa2fcc46c87d319be0ee41e883d315120cd475689fb0bca178c64b81510a0a297c1d89627030a0df4209886507c20d7c0ce80ef02b210ac08a84e30a5a16fa01ec42f0a0623f200dc77106750036006806901ee15ec0388163098201a42bd8129001a03dc95a8eb902a20ee4096856702861d14003801b0ff6011c3ef899917e62364b16803d0bd1006e006806901ee3ae495a818b1e0a003403480f71d720f640b184c10af604a495a818b003602540a8828f0afa1e942b38007248a0d6c26c85e9124e31f40bd85c70b96165c3e1849d15ee0d846c286e3206d05ee006806901ee4ad42bd92451d72062c00d809521160a3c00385ad06ae1f2a0b1c00d00d203dc95a857b1d72062c00d81b5051e04b42e1867f00e2490428c850d248901c695a8eb903160a32034c143000e38cc034807102da4092038c069001a001c7a383ab00e21c8421f8163232242520b1c069000e3d1c1d580710e4210fc2768e3302f60cd40b186110429058e03480071e8e0eac0388721087e0cd42e185a903d24afa038cf05028601a40b1902480d3001c7198143001a340c7a3833500d21c5438983b305c2008c038846908da01dc11c819516d61d7c3bd877f0b4e097c3e384c32aad01c62d585a3032a2dea034c0071a063d1c719807100d2076c2d485ab0b8605fa0edc46903b601da0bfc5c7000e05ec00484c11e8e050c3a2859b0c2213b450084810a92127c3b580470f761f7a034c0071c6600340a18d0302f600240388f47066a0c8421592bf0b9607a42608207054e1c6403b84ff08d2280435a875b09021d1402385710f621f7c4cd89991b96355c63e884f11b20b2c9f285bf0bca) (ReplayFast.packedGroup 6 0x19f434180c7020a078c2ed92f900e616ac98d883f12e104163ad88050c7a1fdc3d196711e76078409981371ec63c147b0804709e6034a063c0950b9e04740f1959f25f2064406984f3092a1532053c75b100a18f4b3887f710a61e8c2ae8f3b0a46025404f804100124c640538197032606340cc86851ebe031c38d854d0e4a041465b849505a104160038199032e176c08293f12ca9041605094330d7e5c5c3dc8977185a31d41918316818f157431e88052ce21d6c3fb88532632029c0c687a303320ed438b878c814f1d6c02086130a223d82050c007156e2b146c08ae2813f027c402875b0e6a1c6c020878d0aba422c05097af002a102cb5440a1813e1d6c39a80a10e36010401a8104813f0464063812101420ab43ad87350422029c38d84d90082002404f840b002a13cc29c878d0fd6340c2b380f70f6e25dc5e488d90bc63e145cb88cc813f42bc08c80a10eb61cd4108871b013e029ca8f833d0762048e1dc8cf6818f029c3ad87350e36136434d804100121f6c37e80c706a61edc4bb897f17922fcc46c88610bc600947c285850b15031e00380c70f461e84050875b0e6a0464108871b013e010462980910bba1fac13683b1060e143c92040c7800e1d6c39a81190422214c0638c5301ee17740df8d02818f1d6c39a871b02320284108809f055a010430681230ffe102c1cd83a5002a079c3d384f309d2031c0cd813e824701043ad87350e36150c84590ae820b1cd408241198eb61cd438d80a10082041635b83d7215d040e30c9656814f001c4ef875b0e6a1c6c26c869b0dfa032c053892711ae314c4878991158a035e2c28d82814f001c55b84d9008200241bb8571014e2ba467389f10197001c02080090ae20ddc2f140a78f5a246a050c735282101c66a8879080b70cf430f40478e3a027c38d4035900a032c43e401b8b161634070883880331edc0ba400d865644f2003c1192d7e00d4003800d033e00645449043199622d446581031d0a3de41bf826314e9006600d8019023220042608b3126a6175c06b80410012001c00694b1033e029c84389ef035e430471f87d700e2263200cc01900b6011c0508249000e035c00d800d033e130482482288143006c02d8007001a46b202dc019000e035c00d800d033e01040049353127a172c4f7812d0ae2122c0508e9a803300d400380d7003600340cf87b115120414004829702ea040c006819f208624640828035127a174c7568f8528fd001e06b800d033e001c1d6801906fa3b0c02d8035020a2b045558c030246002202dc01906fa001c8734019801a067c06b83ad025a006402d812900aa5dac0f8801b13de13049d9848b06560fa41df93251cca3b440a1c57102830104004412da64a299a02dc01b075a04a4006819f00b6010426090d32d8a40da02dc3ad00b504a60968009006a04a2096c3ad0036001c0a181408253177c00c83ad00360034003812920a6297c7568f851a4504a61d6812d020500660948103075a006409480070287414c096d35300b7006c260805a803300640a180071af204b20a1c00d033e200402383ad003613040948055025a5dac641899f103e26644608bf3133636a406b83ef13de0cac94d8fd907920afc4d9820519b231f424588df0b7a1d443a9811705b904b600d84c1075a04a402dc047001a3a0cbee805a8253001c1be90e706fa001c7618119001a067c0208009075a035c01a8ac11556300c091c12d13190466006819f008e006c26090e0820700d400d800d033e0fa45f840d78036040c02080090ae2035c090800d09823fda081c01b01ae0484006819f008e13047a482a91335035e00d8a63006a2af408180d715ae38dc01a8abd0b9600343e4819e8207006c531803504922af206bc01b0d7e003406b88b5016d035e00d8a63006a2af42e5800d033e001c82195671519028602080090ae2006c006819f100214bc8218ec880d705541ca401b806a040c023800d033e22ec1f7806b15120eb401a8103008e0414560800902be173400d8aaa80d700340cf8103008e46d446588b500d600d445d866514be3f0caf1812319f901ae01a88bb01422a240f5806b1c3e297a035c035117600340cf8a7501422a240818047236a232c0358aab07de0efc21083130846266448c8325138e0fb460b8b651b8a0b4c10680d70246447c19c40a1917600d4006819f000e1874b9f405b801a067c19591b920023f0a00dc48b04e50066081800d04e1003e0ff8bba801b00d400680190d3607c402d800f1586006c9dd8d990142011cbf18f131b9102869dd8ead2d465b8c544401b80b64eec004801b0142040c01a8abd1556021cba48a5e8143016c006800f0142006200dc05b0032003c006801b0143011c01a94ce8037016c081801b006a2af200dc05b2776002400c869b001a006c64e81f124ed016e45d800d00321a6c0f8805b001e3664050824902321bac2458129008e0fd4a0686db15b104a62608041001215c43e78987042e399208cc0a1049222ec260800d00321a6c0f8800f0f6204640ba804100124d4c2b887cf1dca40da08cc2491176130400680190d3607c400383f502524d7c82983cf0935028645d84c1001a006434d81f100b602841bd84c1001a1a6c0f8800f008200249a98571197207dc694814f123240da050c8bb001a006402d800f0dd6))) (q (q (ReplayFast.packedGroup 6 0x1f6c91987b312ee30b463a897f103e2fcc5e486fd014e022456b8ac10c32022a053c0d7157d022691983cd07a20f4c3d98977185a31d45f98c030f9e23641a9872f0d12061457f8865213201c62f185e7035649aa01dc05b007a00d404f875b007610ac38d84d900d2010400480a700e22b5c30c8088814f01040048fa1011315c408e85e280e3010400487db0dfa1ba43448d4f079a25dc1e983d1185a2fcc63a87cf00b21cbc4b1822100060412034c0070e3613cc26c801f008200245718ae9019604043448571124e235c0238f7d109e264419091e88077001c02d8035013e01c401d82bd0082002491987b712ee30b463a897717e61f3c3e98cdf27ca2a34b5380a6807701c40208009013e00d402d8107007a1d6c3ed80690076001c56d83772a6614ac5354069800e098403880410012027c01a805b01122b6c57195330fa6264c412806881131edc4ba8c4500e20104004809f006a016c083803d0eb6022402885c90e36050c28782ea828713e429c9770811333ec5468c9d150d01c60208009013e00d402d8107007a1d6c83680710112050c0a581fd28660f720a1c04100121d6c01a809f007a016c083807101121f6c01d413f891e17b404ec09d07e20dd201dc6fd027e273c56a8a630dd21a246a78571079a25dc4be89752522380c1e983d111b22d3c6228a9f0e5e06145d285b9042221941f0895d015a056401d84e30bcd04fe2b8861917f626cc53286890253353c0998977034234a2044c00720da2b6c044808714d502260038adb029607f455b83b91dce3272038c00700820024083858700e22b6c57183771502001c2b8868913be04a40568103042224640448aa6825315c409995cb026e06144328129091e2fdc48c8c7d17e6236449a8c030bca5e340ac412984422384376857100520ce4120910f08be04a48239269173504de1e9830882671cbc6948f4d126641ca094c0290442043c470865308be1b9449a41039f0615c405c905110da235c2f2403b891e00ecac34071800e48cc836804100120f341dc812900e20844046947480e348cc3d9897717e6595c0818070825341b496892610e39041e0038ad715d2275c56f85710c3233ec5fd8a9114ce41b40838a7d2466352c70183cd12ee25d4398872f07a6236462281850342179482887bc820f001c574814b03fa2acc1dc8107079904766708926820b1ba43da8975162a25f45a788db0a621a041258ebf177e14d43ab4069800e54cc3e9898d11562a54574868913be0c8c6e0884f0426086c034868103aa228a038d23317f64a4452d405b807a1d6c0bb87ad1236001c01e8105197e1d6c10881770f5a00d40208cb5194a1b7417f84971efa422c983833d00b61ffc1508f310a1a01c481f81bb04fa09ec75082eb0bb203bc7694105807a05dc3ad871d0f5a01046528a2900ea4c1c72d4101800e2a9c065891f180500f60208739007a04043d68615222a28a45b54101807a1c9404f8041001235b40038ae315d200e434480c78ae23fe201ecdeb000e1c9404f8ae30f9e263463e8143007a1a2457480070eb600d41bb87ad1c221b72034c0070aee15e42b5879d13be54cc54a8bef015220c4109821b03ae1a04451403d800e027c392803500823fe40048adb0f9e261c46a83770bca02f40a8875b00d2032c1908991103e263463e890f127e2b8c1c48f0502f21cdc37e8b27064629ac54a80f924820ec4205803d15d21eb499d8ea1156e2cf4562403d800e2b6c5938a6b06ee339c55b803d0dda2a048bf81ce807b00f4354406996da01a410840bb821e194a053c72f0341022646c85e517e60bec3e9838d11b500ee8c18756806b02ec003875b013e2014044803517f2029c68e804100122a9c571857107d21a2406389a5007502ee3ad809f100a022401a8bf9014e1bf44028d1d05ca010400487db020225dc4be80bb185a2fcc5a789bf154215c434486e9020a158c73b8a71048e354c5208bbf0a6a1d5c02c8962820313943dc831b1d5250ca053c007100a347457481011545022605380890546047467a80070f6e2ba208ec75b100a02247be855d0239022600380410012029c3ad8805279a02242b88aa306562ba404f8adf13ae0efc0948015033a1edc785897712ea56b4398872f162a311446d812d8d1a1a3c06d4129814e1d6c40293cd01122a8c1df8007014e2ba400893d4811301042d881c70cd202241818a2d2786110c7e840a7800e0f9c04f804100121afc0538f7d018e158c0948039154e2b8c2b8868911b600ec45a8d59023229aa094c75b013e20141f380a71efa031c2b181290dd21e343ca8aa10e4a0c3c72f41298eb6027c40283e7014e3df406385630f7225dc5f987cf023b1c943c6411980a2173c92840c78dfa001c0208009018e0484327811913be00e455b8aa715c615c437583bf0d12367400688db12ce213c126824b022e0454465893b118611641c8839302a60474437818503b20ae420f411d91260ba414e89b4823350cc08c857102090466a19879b0d12274c3d98975062e31145cd4105a3122a647cd8ca6818f15c400380c7020a4f9c5714105800e031c57189d3085a2a843dc862706560c5a063c0070d12031c4ba8d4f0072499c53540c7962a31144b38ceb06560dac6ff8a98814f001c3ad8805013e025431e8f3b0aba59c43fb87a3014e) (ReplayFast.packedGroup 6 0xd3e3b2825506361b843c881db0d690ac618e82b083db06ec7df40e7848e344a06fc11d0e561cb41a880690b0e004c094872501be0224073809f02c6337c4c688ab19e2053c52a86b70c861ad4105822502f211b41a780ad215a0882073cc53019a1f6c06b811d105a039c0a78071000e1bcc0b78b5281bf1f6c06b811d0e561cb41a880690b0e004c0a181290e4a075c06f834101ce01c40f683d306f60d5c1bb437b98a603321abc72d0e56088442a80490de640ec42f8859169e2f042f741ed8fb6035c07380710286075c1fa88d281cf03d4639837c81bf075c094809f02c6371c7d1920b0c4a188c1fb80df03d9004e08e80e701120dec0ba8381029e0e0c1b683f50682161c0a181d702521cac3968fa307a608840c2806310aa0d5c484899b133e217440f903b0092004a1bec6b714aa0df21c1c0e70112029c1c19799013d0e0e1a8806901ce029c1c0837b028602240eb879d0e4a0e0c11986b50896035cbec858b0a9e30ea1c1c3511bbe01a21c0c35100d21c94639836c86ff0d7c1ae9731001d0dee073836182860224043814081cf039c053835100d20474392832d065e1cb43958c53019a0d841bd817486fb08cc2b2437b828604a40dd8c85026e266c1108c7d219e0ce21b0c0cd028604a40a081bb026e08840b0833906c2032a1bbcc73029d0dc60b983b680b72f04608805a81cf06ec0a1811d02521cb4395813700c60a14110890910ae0c8c09b812102520cbc00180e71ac231ec5e48483091a24ccae6436d8646027a1b0c9f1219d003e2649627001d0d5e77d87810fc10d5608e8071000e2074bc0406b8e0601ac3c043518d36060a1a4c48f08aa257a18bc775062e1b721a2c8051a390c5e29d8c7329d2269a051c31701462a343d6809f10fa2a14652823d0f0d0cfe3d6864d0ff5028e3278333006a2a4c051814086671edc04f4317806a027c5488317151e1ba405a4317862e0cca19dc6ef079907de19d81f72a690cee20883fd0e824162199d4b7013d0c5e548803515261a4418b87250e561cb41998a89006a2a4c3488141013e314c2b88a87066f1bbc8c44333813e0e240a0856b1f3a24343db8ce5065e0cb44bb8bc917e623648e88270862f35b404f430d822a0f02126c6990d2e2f2446c8d611b06093488580b1040d028e54689bb01460c262b889770c721cac69443078ad646043e94303864a5db217fc6f512e50bee0f082990cfd04b63cc812c84db18a413642eb8c32286210bc79b042d04460e68110808f084402342e38bbe13e2004c5fb00110b462fb8008857f5194004417382e600220b4c16900110af627880088573181400442b38c0e00220b2c165001105ae0b5800882e305c400442ad8be60022154c4eb00110a8631d8008853b18dc00442998c060022147c60100110a362ff8008850313d4004427d89ee002213dc4ef0011023e047800884ef15ec004412d8f3604b2138c02711e509b62b886c684cf2e14b414265822e09da088c62b022104362b7810c84c7078c6ee405f8b82017a12fc5071db509362b5833e84931ba43254241804e131211cc50b0b4908a60158838842b173c2ac420d80ea5b7a103c02b105d07f69eb8174802f1e8400b41f78b92211a0f9c763196907ae2e28edc83d31cf44334043806a010a0f3cbe90251078e7b4817483bb31b409441db887a41aa0ecc5f50011074e2fc8008839f17f400441c781ae1e32003c00720bd06fe003866c8377001c1bb41b5800e124a0d8c00728e906be00389f68073001c01c419f800e241a01bc007006d06660038344832f001c8534193800e54ba0c8c0071c0d05fe00389e08087001c02140ab800e02aa0bdc007061905de00396c082df001cabb4163800e54ca0afc0072a9d05560038db882a7001c1c3414f800e2a020a1c00715b504a600389de823b001c5764105800e0e12080c0070705035e0038808819b001c55b40bb800e176a053c0071589027e0038a948113001c535407b800e1eba038c00715d101a60038ae2807b088ca37403b800e2b6c562803502ea277c37e83770ad204dc87081890076002402083d1007a01cc27f84ef030a2c24574903500b6266c4cc8733121e2fcc06b405b9df60bdc15a4041a5621f4a01ec00713be54cc1e895bd07ce1f8c1aa899b133e243c40f8d831c4a194c2528527021d00ee01a80cd02e900d600386fd0fb60104004875b013e00d401e805b00760d4c034807113be2b6c5718ae906ee2b1403d8d97026e04cc22580891b0501c63ed835300820024038802b13a6275c4e386e91a5501c60388ac11f0a2af420c8129157d01c60538ad515ae1ba46a78689079a34ac57f897712fa25d41df83d307a2115422e88d9169e31140c28ba510ca0f842718070814f18645fd808b919a2f5203dc0070fb60d4c020800913be2b6c5718ae906ee2b1409981371b2e2adc0448d8308aa022c49a893318fa2fcc46c8b9b22e201ec065408b800e277c3298db10a9e29ac466805112322214268408992162f244878c45126626345cd865322e2043a034c0070fb60d4c02080090dfa02244ef8adb15c62ba41bb8069158a2a040998689026e365c37683512b960614110885110ca0f8442a8189042202b4045890b17922e146228933174a02ea045c007158a0ddc56d8ca11b06039c22a8db1216e020a044c0410012)) (q (ReplayFast.packedGroup 6 0x2af205cc143025206ec0f68bd72f0240d405c899b1332243c63e89551f1642ec62f870b091e07ec064434392ee236c4be8b4f12ea085c0178dcd068506a646c858d0352442a0eec1dd13750b4e0b787e084972f0458a84271926305c64792ad2eb60dbc169824b0d9a1b24361853304cd109e5e08b15191e03a220fce8312ee25d45e09429192615ac7cd9596883b4bcc5474411ab3e0b42207c17105420b42204c62d0a5a178a201c42724a6108a200cda90072213cbad868f0d1a0c2a1fec50b1b0507fe31481fe87f730b45e48fa911b509be2b4826e87e30a8400a43ed8c66045c6ca43e1889a137c2418848843f023c10f424f8066093a1ebc1d517390f1e21a85e2810b02147d343bb95aa1bd455743b58f6e0ece4ba8bc11d0625121d6ccb103b10eae13d800906f70dec0b8902487531edc1d3c975178243621d2d1230fba320a1d1c2530dc10e7e2d5883f001106562548944831709dc0ca818b057a16aa1cdc94514d90e565938a5a870b1e941c280f6871b1ba457242bd80123fc41684275857a09d21c3c61b1acd04d607e8134858b0b1403b438586c60d7c11181528707050c7278088870336c4044413588de04d21a5c631069508061f8820085030a040ec4073803e3d8c5b6807305c50df613d872086f705ac1bb8f6302e50dde13e871a86cf47ec580845886a30d44181975703b10896112825301890bf63b682fc86af1c6c429827b00ed0d4613b8df71cfa087a1a5c4870b790c2e08b8115033d0c160b282d08607319c04742fd85021c6a167c91b103627ac047810903b109e61408275853a076212dc16b001108fe14682771725087e0b982d0832731cc0c9420585fa0c2c27e42038c5253ca0ffc2f711a106de338878e830718a46ab4109851e0a6403b40df89aa152492840d1819a1bcc0db407da8065fd2009c27501a2004c03e828f0532042403b407d83fe1c94009807d01a2060c06f924104061ad4238850f08d6081483f8172840b0cd40a083b70012074c0478c1904564f7a101d24107461ad4287800903a6023c150829d0456080c9ee41ff8e4a004c03e80d103060cd40a0810903fe0ebc6ec83b5277a0d1c0b5817300ee0aa42b0846b0a4107fe084872500fa03440c183350d6e1ad40ff800f030305ac0bed07902e504263928867030503ae16783191f210346068817501be029c08e81f10ad601f41c481290e4a05bc07587010d6a112c084846313b20f4c4c68fa3121e06042c841098e9e1e04468862f20f903ae0b781750e5a15ac0948725257a1f841e9899b13321ad4231890f1b5223646e6844b10ca164403c816123f1034608e872d03e201f406f80a7002604a43928805054601c407587450e921d2c3808415019a04240a78c7301a2027a084c48b0d2215ac1238dd10de60cb4197915f042e2d5c08b890b11b213340ae817d274903ae03e8013054601c440280df03e2047439280eb0646027c639814f0646027c392869102122e1418280cd032753a42b197d88213029c2b5872512160d2c05340eb854601c434880a70ad6259c48589ac81cb02c42c840db888642c2054c61705a101f603e809f03120fa406f80a7023a060c34d90431196266406981410ad6410c45a872d0d360eec1f48129238a08f4652807102ee1a4412596250606229c072821f0151034e0ba9207138a22ac25f407d83061c9435b8231029e08ac11980390312037c0538013023a1c9406986b5047e41b41df807d0f42023c8cf81db2fb2201418386ff0325034e1f4807102ee1a44b9e8da90ad6266c0a089c502e901f6118823303120fa406f80a70026193c08e81290e5a1cac1df80d3019a06f4752817500ee05e410288710ad201f408996531f45034e08e80df014e062401c82310466004c11f83bf0e561cb439286b5029e08ac09484a301d611dc077825b100a05d41f4856900fa042408b80d302a23a7446188c1121e36a463e900911964d148e980da847f1c9435a814f07d204a4215846b06ae01dc3d681790ad205d4231807d022a045c1748781047e348203ed1a5001a36a437f807c81d7128c39286b5089608c40a782330312037c053811d0252022402480eb085611ac03b81790ad2044c0868463001a1a6417440eb81121ad40c483e9007211dc9f4831701aa09e206fc013023a04a4392858701be03340c182750682295435b8c731bee3c0ca74822b029e41b4046817901ee02b40df9369106a490404488550226062401c804901d60fa43e6427583060d9c04f40d182820c8c15180710ae21a444b388a701a1087e10f887b106907be348848b2165037e0c181f70027047413a80710d22037c0ba814100260d4403481430e4a07bc0dd857112ce21b44c3889d11ae337c60187d3193a179404f8189077203340a88335001e416218bc35f06c608c40a941ef823a09d4038869101be05d40a0801306a2050c053856b00e206ec7ff90ff03de24d4732901f0916124412f427586a201a406f81750f5a1c9418b86b7194a1d8435a86dd04ea14ec1bb427590061e4413a89e4862f0d4403480df02ea1c9412ccc730f5a1adc65287610d6a08ac12c86dd062e2d6c3c8837789723f4a1abc8430d69037e06f80a70ad20d4403487250d6a112c06f80a7002604742c5890b03760d5a1b8c33d002a2dd44c2837086af2f044b386ff0fbd) (ReplayFast.packedGroup 6 0x1e849b482ed922a022210dc10b02ea027c034812900e21a240b783230576481c2b98da91b4a573c40a4219864a410c1f788cb13321f8c40587e116ca45e429b82ed0432086c90d4405a1de03321d5c10b080a050404f80350026065c1d5440582160fee04f8ddb02ea050c0b78c42803b1d6400e43ab8ae25b8a1cec7811e3a0ad21bfc73107390dee13b828d03b1042e0858cfb151d0cce3978e0285170ae439b83aa8217042c051803506fd042e199810b06f61ba43da8977185a2fcc63a963704c2068e37487b512ea2f044be8b4f258a25dcad58689185a2fcc1638981104a0f540d183f92b5a0a2c20143d58dd20ef61a6829a86f72f5408591b515210db60a48974858f1cc43e882c70d550cce199810b236e1392199c10b24665a9c1998a9083a31ed44ba8bc103a206141a6c3d307990cce54b87b512fa2d3c4ba8bc1105229bc4bb8c2d148226ec74995ad119d0ca6197832d0bd9042e085813b99c604ea085ccfb02150bfea4a8c8285cb0c6c27e42ab851a09dc208867e84930fdc7f642418e4a07c4114c759094d081e3ac871d0ac610543c882ab252505266228bc10ae218a48918c111a0a0bdc042412f8ac6081a085c12f152e2a3c0a484a902161bd45438d6d00021c940f882290cee2f0c19942298eb21c6c13d82fd04ee0a342b186d726ca0c7400a807705420c12085ca8f13761ed44bb89752b5a2fcc5e0917119061f8460b810a82932a5c5d88194825f2a3c5378d4b12ea2f044bb8bf30dee2a5c4dd812f095245c464187e1182e56b4085c6171c061d140008277162a2f0435f872503e21c9c397818512ba1d541728405210e0d5c159810a81d30ffc20380e8825f2a3c5378d4b12ea2f040ca8a9680df065c6cd400180020522020c17503760102000d77f000201bc09789d30f6e25dc5f992850fa609fc3e783d50dfa455c47b413b806a09fa097c00100de1edc4bb8bc917e622a409d912b1f3a1e64347868d1f1604ba09dc001064601be0518a8d01322a5a000c13b000201bc03480a7013e01c43448fff240d04ee000836c80c3018c0c2890905d2155c2278485095d00060008abf00de2b0420c8a8900c22b1c01a813a80c31ba44e387b312ee25f44ba8bf3169e2f0458a912b10522fd4194400182f601bc124800100c1037e0b58f0506f501860f29542800301bc124806101be48cc2b184a315be274c00081210b9e014479194e10f6e135c2a08f7b092a25dc664847d17e6410c466834d03a614741bd8aa0800315a453287b722d225dc8ab8bc917e622a46028b130d261a5400040df89462b7c4e985690f662fd44bb8bc917e622a458986930d2a455c5c380630482238c230858e80032e1c000406180de092406f81e500c21ecc34481e512ee30b463a8589045101864eb8ab308b61ecc03089770f321a3c3468c2d17922fcc17f95fb22560902030c7b31af625dc4be8213043630b45e483fb11e212dc03087c08653394446740df84920ca42e7856300de550c91980511e46538426b80df1ef6125423e8cc90f6e147433f89810f220f3c0e5882525150ca6124806f06521ba4bcc8a6686531ed44bb8c2d18ea1ecc4bb858904521e643cd91be84531ecc4bb8bf3225630b45fa95a7030a139c57f83290452585c5de424980de2a3c54b841d04922a42137c3eb0f6509264dd95ef0f6640d44bb897d12ea2f245f98b4f178231148e88d05119e1cc4b06824880df01bc0a4c0a70ad2027c03483231b8a481ca838b65121e44b4346821b1f160902037c17b00dd04b64028761006a173c2b183df0f2a1e3433482db199e19f2037d77f00de04b4572915716260fb43db897712ea2f245f988a917822c5473891d1170e41ecbef412d80de07743db897712ea2f245f98b15188a44ac77f83bd06a63e2c1918b13029204b2008c3b90021038e3db8975188a2f04682814480df2a3c071806f0f6e25dc4ba8c45162a2f044dd8121152e2334af78d0504de185c2148a870dea5a42214ca970eb21bf435f85cf0ac60bec2548f0506ae1f843df90871df9109e3db81dd07d723344bb40e381c60dfe0f88b0281c72a5c3db95ef15262a3c4dd897712ea2fcc5e08c451ce234148b888ae80df01bc0a080a3006a0a8c1bf80a70112004c0c480e3078a31da1bfc17b00dd0dbe37a8aaa82f733ec051413b879e05ea037c06f013e029c04492af02e901be1bf836f06fe01bc4e9813b15c901be1bf878907d629b4021806f15050fae1bf81dd077b1edc4bb897517e62c546228eff2256455c1f6812d16250dfe3c48a592bde044c8fb87b7090225d458a84a91e3208f41ba436fa2fa2b1a09dca650ad2044c09d434d83e22c321a1ce71115d0c9e554831194b60b3608989ae80df10ec03742078b82135a000c001040d0a06236855281b7036c12d41579be2298a085c28105a205c400a40bf865615ac0ab810b01b202fa160c6ef155504be120834d0d3a04ba149c33502a60dfa08acac3157a1edc4c0882512fe207c4ba8c4512ee236460e89c706a6373430c865f17ee22dc1eb8c650ca6178c08a852709be05841e083eb05ba080494a82c1052621ac18882cd077a0562161c691068507ee30d856b12ee25d44bf8327179223645e086b1103e0b0c2c585e305ee445c21788f480071e742198002835315ac5e481a883db33b455e40c98132)))) (q (q (q (ReplayFast.packedGroup 6 0x565c1408a68832b1edc4bb8bf302e257ac3db8975178225f447892910c9e29c452d8a991d264ab4024848b13a21f520bdc001027a05ec5758aa915ba3a0c195944d210229b44168a8282f704f428b8e8302f6065423990af0f6e25d45e089c52891065600085170dde0e5c6ae8bb282f73a0c06b813d0f6a25d45e087e10e8a0244948959682e3101c55986fb14f9058eb9882d0828b000413b828d06f609f413d807f26361ce4802808c827b04f45758aa915ca1ba4948413d92da04f44eb8aa3293e0efc3db91a31e1625d44c095ad06fe2f044128679084104f637487b512ea2f04344897d169e25dc6168bf3058e31d474983bc822f00042e083a082170004116822326320b12082c38d15d504061a0800081e343dc753408393ea020a075c7451e0d028e1538108812f103c13c8014800300040518141012e03ac3b087ad0dba120404f82eb028503ae04b8163000200d4009811d01460c8c0a080710d2215c4596409f900a1d843d6833f08f21fda018c761100a06f42b1803107be347204bc17b0001024e348830704a229d202bcc5d1e1e01da01fcae713b62ad4be4806514fd00ce30c8308800303ac0198001013e05bc4dc400180ae00fc35f80330126048435f80010d36109c2b88a89240e0c8c3148b1d2a0e0fd44558c8303f23f2443f40938126027c0449205014d024e2b887b703ba18a44bb897511b22f046228c110292341417b89af1dea0f1c12782dc80af000401f8033021603c4080805705de025c67d817480af03d402b809281e3000401f80f514aa00cc08588c50c86182c1d5809701d73b3c0ba4097812e0bb404f40978f6e25d460e8bc1240e0652049c09703be024a04bca551c2a171406081e118ba2dcc03b813d05ae200c07b81b72225024e2e2809301ea015c04b92d7002e27a4583826b1bee04f407840978b8a2dcc04b81c503d5025e35b80eb25f500fe019803f00e2027c0ba8571057500fe019803f19f62a5c04b8a90807f00cc08580010d36128c0fb857119f62a5c5488a890c52455c993890d098e0fdc1fc803e81f70f4447b4097812e2a1a075c60b16e5034e55186ef153100fe81a848f007d025e3778af921dd01f6acb8c628067042c000814500fa027c0ba803301d60bb2019c07d013e00040a281892086266446588b5078a05d435f869b07fe3f0c7e781171926034c60b8033010901f60008145021652dc0758097054205c407d8105081e073c146807c81f705c415080950002158c3db897717e6036c147829902121f4c62e83b913fa023c0e780fb00a6081c67c84fa81f70c7411786d7122e1af206dc1710542103c0e987a1011e111c7528d0f0e6a0894103409781d6385406d810501f60a3414c81090562317404b8319002904163d0808f04ee334c18140fb81b6015470a80fb002a0be4082817f04360cec102816b04b6062c48d87a32c4d0cee16881d902d615420bfc2552fa503ee2ae829d06760b4452a816b100601da06dce150ac603ec1e780da81f71e840f983b681b7158c70a80db00a633e4752821b100601dc0b5825b06e20b4206dc0f51c2a03ec00a834f2dce1cd462e873f01b503ee9a0829d04ea094c10f40eb81f605fc04982a102e203ac181840f039e01f614c807c86070c0c1a840eb83be05c415080950ac6173c23382fb0cfe0cf462e828f021203ac36b84fb039e04f4047417f81f638540bf82b1012e00541db82f90532042462e831986321e3c3388790876f1e845ba808e85f3385400a82b1067608140b5825b123643e43d186e116b20c041db420598ba13f41028b5b06320be43d183e5075d025e04b855d053a0d4419d83cf90060422075c2d901d50d463d0879e86770b440ec816b00f90ac670a83030562005412a834f12b2317487c829904b50ac62ae829d06760ac4084433b86a20b440b58c5c82ff385407d85630b9e119c0bf833b0f423a94401821b021201dc17d825b06e30a7427d433b83e60cea0bfc5cf0ac63c8c028849909ae005412a834f06361acc0bf433b96c20dc2140c2810f6d03ee52a8277051a171458385a70d6e444c07d88ac850325d458a94ae828b0a040a2809f02ea01c4053856905750516767828119f626ec5448a912bde1edc4bb897513022f245f98bc1188a20948e88d05255a05141e88f0b09524a5208cc56302310c9655184b114e10a060858001050205d40b1832507f6004c0038e4b0fa10c96000809f03120c948218b651332082c5878c69000d0a06085800103ee0a045758a9715720f3c19d428182160004a5b87b712ea2f04146827700f6320c719861722260b44140821e880f1bc43778a7287f70a3413b840f0e6a409403d83771a050eae5838e7d2225042e08583fa861b118c3e7424f9b9a0c3210dc879139a31a210cc1750076084e009800702de5582085cecf013233ec546406f85660ae403b40018216058c00080350026027c0a0857100de261c3ec40018426042c1d5809f0002058c0348175043206240b78323080e481c0098197109e38ec2d7935e8427042c038821302ea027c034832302de2c745b286c30d4a3f7c3f042138216058c0ba83ab013e01a409480010432062410d86bf02de2fbc1918b1d2bc6481c5b2893f1b52084c03c8407002604740cb86a9259e541c4658431049d101eaf180d5163a08f43ac911510a6) (ReplayFast.packedGroup 6 0x842b1813d1d4a1ad435b846700ee112c11581b7038315c43db897717922fcc2c595e8836f042404781ad82d20af209ec1f11e163a2c09e951a825f37ac097417b8002158c2e788c706f20144a8984d70a3a1d0a097c001014a0044639812f03e2051c7858e8b00421edc4ba8b15027a252a0a3c0010ac6173c1bc80511e4647941348497034203bc0a3412f814a158c00886bf0dfa010c36b831d0f6e25d45e08c830c2e052403fc1090dae0c743ac82fd0e3a1c6c0d08a2904f6445403b87a10609008600080a50ac6004407a85c11e2a41b40bd81ad0042458c03f805302a604bc23796230e8501fe000807f05be0b84968407f80024c6409a80768043000400880a502f606b407a81f10ac6170478a906d1d06034c029812f004211bc03f87910db21e9c2cc8c99070901fe00085630b823c5483681c10002158c2e08f1501ea4c640db807e81a7158c07a81c70f221d1406941c7800203f42b185c11e2a41b4b85931926d206de18f81170f42334a02fc0010ac6170478a906d04ee0a3476c81172956168c02f822702a60aac2378155247a0a8416c919a835b06b40db820683830b6416b8154836f00043ac85630b823c5439b8f051db21e8488a81f305c64d520d6c0010b8209dc76c8f05040d05ee0008011014a158c2e08f1520da03d474180ed02f6042c5d8839b035a1d140db9319045a0c743c882d526622c6404641b78002158c2e08f1520da03d408b82530746385c3d081270b4601fc25e8c00835b07c47418c9328e22aa4577832b0d1615c43358e0c834338549b18014821700042b185c11e2a41b40768277051a0aac76c81170542042c02f82531c2a082418e82d509f905ee00085630b823c54836875902f6045c04693192e164cc436b417b800241b407a82531c2e088c3d0812704120a9403f413d8f6e25dc5e48c4712ea2fcc94f8bc115362a8474991710685034e701956103c502de0008aa514e22a8437b8eb6814b000400880a5006a35b4392825903e1029600080111d06034c3db897712ea26045e48bf31782209462387cf016e1c940728c730d6a53a475280a5089601dc8a894a902f2305c1df846322f20e72072c7b712ee2fcc3e7872512ea2f0405b8981104a3a0c06b8011286a1d643c7830f1eed034e00880f50f6e25dc4ba8bf3178202dc02580010f6e25d45e08b15002203d474180bf0296010c621897a817f1edc4ba8bc1016e25dc5f980d70022090494f40b785fe2aa2052c75910f21cd485783010dc212e40e340938f7225dc4ba88db162a31140e04023800211cc07e85c9218616b407b87ab004606ca03ec00106f220142b185cf1e46014473b84d7087a544c33488211351004603e80350282004404980a501a602dc5f28cd8816f1bbc52e8ab50d2215c4bb940a580fa050404980b7027a07dc2b884a30d3600d405289d715462b9c5338ac1017e1eda052c1410f6e25dc5f98c030f6e25dc46c8bf3179215c45528a9b0d2237344ec890d0b1a1f4c01787cf0a16029205bc09300fa05043db897712ea2fcc6228c03036d024e008813d00fa00d40a087b712ee2fccaf587cf0e4a024c60180d2812700044638c530de229c453f83bf0656024a008c07d006a050400880b70f7225d458a8cd925222a94348817a816f01f401a8011016e04f40a081f70f7225d458a8cd92522039205bc07d02821ed44bb897f17e62184af5802525221ed44bb8bf3154a2a7c3e781ad0d220682052c2cb04e1004609e807d006a0294b59800104622dcc639801121090296000813d00fa00d446380b703ee02949488aa2814b01f40a085710f7203944bb8975162a0294b6a40b7800204f4463807d006a05043da897712fa25d45f988d9169e2c5462295eb016e1f4c3e785710c3222dc74589690bc60dac38093ca817f044c195897712ea373446d80bf1fc22c54126833922422392072c9771792311c2b880e4837b00cc53441b7872a2a7a0cac035016904f603e8035027905ee54c8571066d04f60f880b5027a1ba45d48aa2827b2ea455040e592ea31145528a9b21aa0b0a03ec00102f604f403e8aeb15520efc741832b21022a0c6358aef0d220c1c563882d078629b203ec5171d0605ec03e80e5032a4a3c3da81b72f3506561df86fd06561f4c125898681cb000409e817b00fa03946358aa50d22107c3db407da74e05ec03e8001137e3a0c0bd813d0e6a31ac629832514e205c454c8975210214541648bc10f361e74196832f04ce1d4c647848881cb05ec4df8a9b064a29c42b5897712ea307437883cd1c062f245e083d107a6445c64792ad03a20a1c2ba850b10d603940ac417b800204f40bd819515d6278c5548ac71d060cac8408a8318d62bbc3db869106560efc4bb89752b5a2fcc4608969162a4a7c1c8856d1efe118c0fa8818832b05ec0ca8aa31582074c5738e390f6e455c1f6874d0e9e56b40a68b20832b074c0de81d302f6079c0ca41d380f604f472081c580021cd41bb906d0f4e023c11586b6837b2eb40dbcbc1162a324c3618e852b2d06563da8975178225f45a7897712aa2fcc5e4817b286e52944e887470d2235344e286332b26561c179829f0716474447f877909c21c2a0bdc00104ee05ec14694ab0f6e25d458a894b000205ec13b828d295604f411f87b712ea2c545e0819518d63a0c66c8c93138a)) (q (ReplayFast.packedGroup 6 0x25d45e083a5264d070606b8019037209046b641b9a4661e240b2c011029a058a057c00101fa09dc2e496330b520acc15c846500ee504c11381730419006600080af0242004419a801901da06e40b289e315ca2ae456386f504dd05960008011066a03b409080c902ca15ac3db8ce512ee009c46641b98002004419a801901da02bc09081c10372278c0e1c26f158d070600085630b9e014426b844b025e004419a80ed028e32a486841b98002004419a80ed025e007e09087b312ee25f44ba8c2d17e62d3c5e08c75119a2afc5608c8f22e20f5200cc001015e0de40908011066a006400f8ae515721bd41e6813d07724594563401f803202bc0dc81c10776059400f8d6c8383006405781b901ae048470180b5027a1c940b4c01d02d106e6000837900220cd4091916481930e9c3d94019800202bc090814b0192278c56383eb0031032609080c9070e273c11a41b7870e2b520c3c6e9070e2b5a09ec56b027902be057801102361e220b2c36f157d046e00083352bae037c0a68109012f023c004809704f6046a057c12102ca061c0cd81a515ca2ae400c86f512ee51141e6804307a602ba0cdc7890333035c008814d02c607943db8def0039053600080df0299058e00087b312ea2f0400880df066a023c1ee84c92c4e30541f38c1908261f840e781c30e8a058a0c3c00106f2004419a80f322ca0ee4920828b03e23c2a0b4c1e50f6625dc6168c7512ea2f044be8b4f17e62afc5558abd08322b048b891fb17723bec96288cf101a04da0b2c001029605944f18ae5158e00644bb8bc917e61f3c4ec91710e5e0884001963082cb035c3c4802f8002004406f814d0002004406f8335011e00bc2649627182a306420981cf03861c640b1c27d0e2e042c1ab40c98002052c064414d855e3d7c920873706f900be0008011077249042af801101be1cdc13d878d039e1d1430b8d568053116c61682470d12411c5df802f090a00a20a3cac10dd22afa09ecbcb005609ba097c0011e36051c782817a825b0f9c4a2410b973e0002074c61705f5026604c8a7881c7242c5e48b5712cd02fe14e83f0815f04046168c7517e62f245758ae5034a2b1c34482c7005e164cad380ae80bf156c3ae87908043042c02f401f8ad6186c3db8a3d03f50046008801f004200c66b6800b80021c946398259100a002a010c7b712ee2fcc3e7801f00620084392813c804335b4000801f004200c4008907f00ce07443928c730d6a500c05d81090f6e25dc4ba88c117822c5474180bf13c62aa4577814d077e1cac1958d550726030c5f983c881870a14bd040bf811e0eb205dc0d719aa1592035c00115e608c488d846d01fe02fa018cd6d0002007c52a81d100ee03fc0bc80bb00421c9463986b71bee08ac83680f71d061edc4bb897512fe23045e08b15188a21840619369037e252c0188025064e0ee4891806b17e60c32061c0d70ac902fe83684ce8177000413b8011003e00840e8806714aa01dc07f82b30b5611b43db897717e606b411581b319d21ada056c56901c502a655586fb14e9029654186fb1571019e0e8875910f231a48578a29144a33bc370401f8f1200d400f802100ce1b4405292911551029601a8021003e019c36883b30f69019e01a8011076a010a018cc45162a2f0400886bf00620c4200fc0010282008400880a90da21ed44bb897517e62c5405f80e900ce1c9478287d105320ee400f87a5015a252c0a980bb014a58fc30b92fa815b00043d2829903c203e40cd8363055a49845b5401f8002050401080a90da21ed44bb80bf00222fcc07480670e4a3c143e88e8307720a6439c8975162a230400f894b02a6029479f861702c5007e0008f05053209e4aad81e101f2066c0a880ad003e09f475a8b6b089207641b182910902185c1908399033102b67828165002a1d6424e816904ae1b82033c001002202a401086d10f6a25dc5f980e90eb20bf438d871d06ee43e4930906d06021b9c3d080c300ce0b44a13810907c60a9460f836301de054a033c1411d0600443ac837705fa008405486d10f6a25dc5e480bf188e2fcc0748981104a25d45e086170542320ca2c8aa915ca2b1c1a980ad2b5a4a7c94a891300cd030e000837720da1c6c13d871d025a01dc1f182a501860d8a096c37702ca51640b440e98282039606b82410f9d02fe000802101521b443da8975162a2f040088759028209dc05f828d028a52ac30b8c83129502a600080110eb205040108043015203943db89751782320c30b82cf0f4202dc3928f051e160a641dc82d12cba061c05d92fa816f1d6416787a105fa1c6c38e837721f20e8c78c82551452005418e8897057e1b5c33882d0815300043ac827701523c1439c80ff056616ac8a1953f087a28a478c40a980021d6438d871d06ee43e483683a31e32023412a8979145102963c587b880630cac0744021802202942b18021006a1d84402803107be10543ca812d0cd20d1416d8821081a06e46678190804337ac0008011025e0adc01080a5040e06dc0a987b712ee02a405b813d8d6a112c0e040b797e607c494f80b6815300040088021036e1edc4ba8b15178204bc0a98053014a081c2b1813d12963a940e88cf9247e320c03b8109011e05a405441b7802202940978207004206dc09e81d1a9d200020dbc001014a173c008812f040e) (ReplayFast.packedGroup 6 0x6340ef403f80121f6c0088033025a0d4c1518035034a007c022814102421ed44bb897d12ea2f245a78c45188e233453a93c915862b04123939516a23734369832f0bda09943158f828067002401a81410fb604843db8977179200cc62388cd022900ce00881a5003e011400480fd006632946598a5525ae07ca019c01f004600440048035034a01143db8141007e01944eb803315ad019600f802300220694022817104ae273c53c8065155d095e0048141002200d40d287b712ee23645f987d30772095c007815118c900061498000801f003c00041938326000212cc317000100f601e800084af4b44000415b82b60002129cc6b000109461ad8000849f231c00041bf837e0002126c3730001092e1a38000847f267400041b1836200020d9c1b30001052e0a58000800b001400040ed81da00020f4c1e9000103ce0798000846b446c000408d811a0002077c0ef000108ce836800084633b64000422f9e060002116d07f000108ae2648000844f36f4000422585060002111cb9100010836106800084373c6c000420f9d6e0002104d5d700010816aa0800083fb53dc00041fba84e00020fcd3f1000107d6a55800083e7504c000415582aa00020f6d241000107ae917800083cf490c00041dfa27600020eecf410001074e60a8000839f31cc00040ff81fe000207ec0fd000103e607c800083930d7400041c786c600020e1c365000107061af8000834b0cd4000419987b200020c0c3db000105f61ac800082db08cc0004169846200020b3c223000104e61bc8000825b000443e87a1100a0cd407e94ab26d24cc4a7b970b1efa1fc4604401f827600260008011066a00240228121003e04e44f180a502ce04b41378135158d059e0008011066a0024022801f027202943da897717e604f60e88e67017504e6000801f002200240e88139026a41fc3db897517824364080c1010212023c35a809703020af209cc0010012004419a8045003e074405d83a9020104d600094e9066a03f452a9241037d01b6000833500da3abc750412d8002007c008833500120114a7481010d6e1ad405d822b00b204240479403012e0af412d817c8203000439a8c5d07b605ac07c81b32275022e045800081a703242b48d0481932f045608ae70ad230448b788ae811705340478dd4809b1cd42534045a82a000200fc0010012048400888c70046007c2e78563009a03240228a83158e2bac378813c808b00040088009003e173c2b180c9009a008c463869b008a022a064c001118e07442338ea5248201dc07c81b302ce03243ac954081930004752924103a20204aa04045824202c41fa80450f6d02060008735230e07a48374045820215ac008838912ee25d460e8bc917e623645e080450f9e1f4c4ec8c8f05960202058ca750de22b02045c0c90099020660b88af11ee15d428585050b2247e405885d4809b0044004801f0033074400c80478212025a00fc0090022008c090801f008e278c0458ac6808f0044004801f004604843db897712ea2f245e08c47119a07b2014ca790de22b5a00fc00101ae231c19a80190e6a053406f8eb3094e023c077895b204900660008ea529d2490403b816b01f206ccaa04009803204840088009003e1b443da8977185a2f245f98081008e278c5728a83157206945638f5113b209bcafd809700520a645758f050eb20d5a023c0010102006400f86d10f6a25d45e0897d169e25dc5f98009002201341e68e0304fe0ee439282cb01a61d64023812d1829034e0908135185a31d40694135827a2afa069c121027a2b0464781d2809b000436887b512ee2fcc02680108103000400c801f0da21ed44ba8bc112ee2fcc6168009002203f42e280d3295616b404080f7089620fc2209143248a3d42069c001066a4c6413f83d926620a9c1b44081a1b20166000828d04ee52aa00fc009003204840408059003e278c0f181c2803f007c0af8d6c80b3000400c80810012173c00880fd01a648cc27281cf12ee25f44f18ae515062bac6168bf3111a2d3c3448a411aa6098c02c853512c604d43048d0928261d5c1058e9e826b000407e81350b5a504c2258a1681a7000407e80190012158c2e78011066a071c78a8139263218249989413040e1e443cb822703e2385433a866101a605b496583e7039104e600080fd066a04d4a55924128261e849308138803f48cc00f40818002002400887b712ee020406f8097051e042492082a7099101361e6827f0772037c026809780020cd404b415f8e4a081c0f840a394ea1bdc55f409781be053404b404d81461322004c0190242035c0e086d100120134701813d0e4a07c40b48ac6809b000400c81c101ae004419a8cf707724b4493083af1f223a349de9536801300640e086d100121ecc4bb897d12fe30b45e48bf3111a207c02681b9033216da026c12115ca013454140098002004400c81c10da203f413b87b312ee25d46168bf3178207740af844b107e0764004861701be320c7a841dd80020acc15c827f00ee037c10641c18032048400884a30382278c57281e3150607f456e897712fa25fc1998c2d17922fcc46c888d103e0134057861922e2407c2b883d70bc61494087404d95ba0ccc4f18ac70f9e45c41e689d906fe06144158903009a1a9c10784e7179507061d481c083a70f4c14d41cf89ca))) (q (q (ReplayFast.packedGroup 6 0x1f3c1dc87251d6600ac0048011034a0354b988593001e408a045c011034a07a439a80df029a011c0458ea51d66461c04780d7044e01dc18f84a702163cac22940b58f6e33944bb80d517e626dc12c408d80060b045604057802206640c0805680eb00a400f825302d200440d287b712ee25d45e48bf3178203943e983b9038e105c35c403f92a22baa015c1b3038e05cc0b68204805300ac00f800300120044036817108e607dc01487b712fe2184012803d007e18645fd81bc807f09dc01f403d81fe3174117402b803e002400881a501d608d200fc13b0006007c0a3800900561edc4bb897512fe2fcc5e08c4510c2009401e804f03e23c2c2b48e711a0a01d43748ae107a222ba03ac7b712ea2f040158003003e051c01e897717e6013c0048569188a34144bf8861004a0322027c0090f6e25fc430802512ee2fcc5e4800300221bf402388cd21a21f4c3e7808d0a161a8c07d403d8f6e25dc5f9827f0056000c0f280d7005e061c0db402b820a000a00fc13b0f12000c0f2923300220694104808300f63d1c00f93190ac6170408b82af007a3e440f68181164a11bc3ae84a0803f000c3db810712ea1ba45e090d915c9000e00f802b0006002c701402b8012004400f80750056050400181a50f7225dc4be897f13022f245f98b4f10c2209401283dd04b20354b98815d03a62b0452f8ac31efa5e141a6804f0a460ad41864075806a007a02ec07500ba2b0a03ac1ff0619007e00f87b512ee00ac5638ca3000500ae0358002803f007c001802b00d6000c00487b512fe218401286bf130220944ba8c45162a2f044bb8bf300de0924749807513b239c407340758012297c1fa8ec7253647041ba879d0e8a08f4473406f801229a41fa8113009e1f841ba82f50f7d01ae0048011034a01b452a81d102a607b403b80ff038100ae00487b512fe2184001801f004a25d4622897717e62f2434d86fd016a03e41a6802b158e1f4c70183d107fa23da015c00914da00440d280f500d62ae40a98a8300922c9c0898075025600ac06a825900de1cec0f640f9800603e400f40b58006007c00880b510f2094c3ac8301215e02040ed86e0816b000c3da800912ea2f04008806b02a601d40088735016a08d407f806e81f3034c00840eb830203fc12c406b80d61c940e740d384a61cd402380d7045101763e987cf0b064342026c2b90552076200fc7b5130220944bf886112ee2f240018009003e161c605804d00ba2bac5368aef06a6013c161405d8f6a25dc5e48c0b0b0e25d46228bc117e6017406987b512ea2c545e083f52536044c3f082170d9a0dd2026c01f00121ed44bb8bf31792000c00881a500f6013404540e7856a118c701404f801200440d281cd07e6013c21183b901aa096202ec00914ce3434534404d8fa60ee48528258803f1ed44ba8bc1009a039402687b512ea311458a897d169e000c004801100da007c4f18aeb14da2a0c5779395048e039ca8e805d0651007e03d87b512ea2f040088c830c52007a03ac07502da079a072cac707ea50a2036c169039e04c462e80ff03e501363da897711b2000c008825300da1cd41298011158e039402380d7157a03ac02640e598c615c431487452132178a05ac0d71ade0242049c07b003d00fe01f85aa80db01ec036408d8ad645a2023c0470332069406f83cb008d000e0ca8002803747ac3854003816a000c35f86fd011a1ecc4ba801b0126000c3d9897717e600443ac8853008e0392049c0030f6625d45e0804321b2000c0b28042811b0044001875910a600240498153023600240a98011034a1c6c10881b1046e023427681e681671d6442993190b82045c1348072812f0044004822902a6046a049c08300061bf435f804306da1ee2041c01101f2020a00dc01b02922b1a001c093006a07c4001838e812702d437e8093012e00243d9801b12ea297c5638c450599025e00880df0166025c09f81088167000c00484e512ee30b463a897f103e25d4622897d169e22345f98bc9012604845638a8315ca2bac5368add22a232444ec868914425e34adc8f9d08aa02cc328413f83320a9c1154121800606e208dc7370449020e0d282770516037c0f680830455024e0018011034a0e3c1e68725077248ec7c88083a4c20552015c00902ae18a456e4003800602d200dc56b00220e243d983cd179625dc1e983d100562f245f988d902ba1f3c2858063050a23fc43591f9085e020a001c035016a1bf4049826100061ee44bb8c2d17922fcc63a811b0ad61f4c3e782cb119a057486889d901b2142c47b801b065a46fa08dcac7157e068c56040038022024c1308009034a037c08d814d0f6625dc4ba8981185a2f245f98b15104a31d40b18ac715ca2bac5368add22e21a24ad389d9079a075c110823b0772000c45283b10a620f9c20140938126380a08ac3b90391024e0f88035022a07c437e80090f6a25dc4ba8c2d17822c546228c75024243645368df1022615c4313862b012647dc196832f027d04860a48aea822b07c407cc277002200240d2811b04120a2c06f81ed00ee0ec407f82b32df501be0d281bf2632094201fc2b9056607cc0b68076806708340378277073d007e0d282770f4d002600881a5003e0114004803500662014151806502e200fa032c5cf0ac6064c7528c5d03da03e40f081b30d0e) (ReplayFast.packedGroup 6 0x3c053856b1b02178480f88111209003e0048003000e00d4009814100e204740a187cf131e255c5e28991103e261c46a898d1b4a31f403486910376032c0638087193a136c26f832d065e022406683c10296195c0a786ed2729001e001807102ea003c00880250036029c0138629000e000c004864f0ad6094c0a78029019a1bcc101848b1c8640d448c891d07f20fdc10e88cc8053002412986fd0c5215ac34d85631d4a07a404080770e8a05e40c191231b960f444cc88f711b214142f140278006006c10c40078026001c6e5401b80060094008800f02ea01c4036814f004e000c012800f00da053c008817500e21cd462980cd0de618a4245801b00521d14078402990a64c640ad83e704e5006e00181750c521cd462980cd0286006c64e87451c8d009e08e8013000e00a2012c003001e06240128c0304a62634013814e80533dcc0a181f701a100460018175002200a40218212806307b40e9816b2e6207f403b402981260046001800f02ea06240128253029e00443a28029161d004600181890022009200dc0d701210046007807b0389003e001800902ea01c40348689003615c43148031014e003c37e8011029e1bb4ae582451ae600fc86c899b133231f45f988d90f9e276488585e306fe018c16e88ff034e138c24785be80230024001803100d205d400d8629014e003c01d80711b2e03342b1801107121a2401981832246372c1dc83d107a6266c4cc87250e5e0a147ff88d926ca21ac8858151017a074c0ac819d082500ce001806902ea006c3148031014e003c37e857100220e2403886890e8a1d443a9803301122e8c1368349050e0a7c77a886b11fe1b040d48d731332138c4a28f4d0e6200da019c00302ea006c314807100d200c40538d97019a003c01d8011034a04e408c8f2300a2086c2e7816f012a085421e8f051ec6320c060805f01de26840e5830f03f220944ca4031800605d400d8629002201c4034800f000605d40348033029e34d40018069006600c40ba874500a604940274053824a07d407b8f75277a01ca018c00300d205d40a78245028618a409b80308067000c0d28175041200cc07693190112013c891899b1b523694a9080cd022e059c062816f047a2202027c0530ae21d443a987cf0fa60f4c0274053800618a44c6898718fa2f04b8a81170809013e001800901120dfc5d182dc8067000c00486290ae2050c0999035026e00c41fb87532f0e4af4640899f07a2043cbbe40318ae240d43148133006234a448c893313323274bc6859d1f5500c600487310a12061402d89308037000c008807100d205d40198043000e00c40a78245001e18cc318801b05b900c6001807102ea00cc0088043023a004c00380a70ad2013c0448ba3206a006c01882dc8037000c0538569206a004c08e80690d1223e413f898d131e243c4ab801b1b0500c61fb8030809f000c03880110066010c0098069014e05d40039119019a04740278563034a04e408c8f2300a2173c10a817b02de0b4c04a829d0a9210f466487911342030410f830f104a072c0b381150849013e00180a70ad21a2405c40438006011c01d4033800600440ba8033008e084a019c00302ea00441c1800300d2016407e80af028600cc06680df06a900fe88b8751133626646d288d908121b3a01bc00907f215ac40782dd131a261c1bf890f11aa03842c885e3201a08e2018cc0d1389004600180090022029c0ba818907de0efc03880690d1215a401c81b5006e3ffc4c386330c62230c4cd929f13b20e44649837f05e20b72008c00302ea00442b88629006d00460018189004a00440ba807104ee0a34018811700f60772018c00300d203348708617028a1d1440e8b0e805f03f407980ed0b8a07d49b482330b522f3411f401180060624012807100760044001814f031205d40a183ef188600a64cd80279b5205da012c00302ea004c00392568023000c0ba81430022000c04493e1031100460018009031205d40a1829707de0efc03486890296033437583670376310c2458c81239e04dc4cc85950f3a1cc40619064801f000c0ba811d000e3722004c003025100163a28450800700a40078031000a000c01380a5001200fc00780290086013c3db897f10c200944c0882512ea2c545e0897717e600bc35f801100020ee403789d90fa2092439680ac8087009c01487b712ee2fcc002813c807f00bc01380a90005001600280291d4a00440f6802f004e002400040058052009c002402f80d600a609d8789004e000c0f180090052028c02787b7013225fc37b881f275e1682014c02700061b44007800900a6004404180b301ae025a013c0271bd6073a013c13b0f12009c014878880573a4c3c04029801e004402180470336035c0174027801e0ea4021401f834a589c0e98c1905a1003e008800f0012007c01a80290246000200fc00f0282009c2b5801f002200240d280b4804f00440078035003e01b40048169034a023402b87b7038e25dcb988bf303a63df43b3855b0f9e1c9473e8791063a43ca007c029003e1a6c001807502e202c4007856b000a00ac3db8ce519ee25dc4ba802707a62f245f98bc100b900ae01f8002800b002400881e90e6a3a9475981ed00ee054c002400f800601d40148171003e022c0088003016205c400f81a50f6e25dc5e48bf30fa6)) (q (ReplayFast.packedGroup 6 0x342b58015001200d4151801a8013000c004800d0016029c0ba816f21b224a44cc81131199005600180090016029c0068069000e1afc0a1803b0026065c3e7801524fe26344c3817518fa23540dd80c70196040c17390ba802b000c04d80a6801b000c034800b028205d400a8017011205bc00e80ab003e000c066864f028205d40238021001a053a00ec0030012005c0448113028205bc0ba800b000e029c2b48ba3002a01a401280270312011c08e819724ce0cbc1968005004600743c082e9133634b421a9106800b000c0b78175131a261c6d48c7d17820dd42dd800505a5009eab294ae804b000c00a8563000e1c94009815f05fa068436b804705420c7403f4023801245c44ec838b0309005e0018015028205d4034800b014e001c35f8569002e05bc01186fd0eb2011c0108189029e0094148871d0e4a44048e79257035618c41788084804b000c0c483bf007227e41c88313118623042008999182d008e001816f02ea007e009801e8043000c0a08175000e1afc37e8047031200e41df80210e4a440494f91cf24ae06ac4c38631010a22fc17883908043011c0038759016e0b9405f40178006002c0a0801502ea001c097815f02de005c00fc0030012065c08e80a70ad201a413f9561259226343a7874d0c66037200ec00302ea00ac169401b832e062401c91810095005e0018007025e173c2b1814102ea011c10381891e0a03a48e7401580060504005803b04fe00464c389911782207c001814302ea06ec6dd8040801b000c004800b014e012408686f90ad2062401c83ff295e499c45a88b90f7a30b45e488f1120257ec016400b800e002c04f8003001a001c0e8800b002215c407a803d02ea18a486c899b1b5231f4685808926d204d400b80cf0311004600681d100164c6452a8077007a050413b80110b5611b4119818b037d002e003800d002a05043d6876100161b742408003037649dc77940158006050c006800703a203d40ba801519da26646948725039e02ea00ac00d14aa074403b803d04ee0acc2d5846d002206b40c581b28023001c00680f5001f034c033400d8006003c01a8197000e0504006808900220a8c0c4803907d20f0a008c003001a0d84007c003001a02240ba800f02de3f72007c0030022003c0d28175001a02240348007008e04740b781130042033402a8015029e054c02486f9041e216c45a88ed123226640958375268a351c1a58e9300f2090c0cf40158006001c0108277051a103c70a80470026005400d81670746536c87c854703b1006e001816f04ee05d400d8173003d0056003828d04ee09d400a831b04aa05fc144895902fa10f42d5401b84ee0ee40f6935f0c2e013410f4011800605d40068382801f000c0068089297e0622006c003001200340a08035023a004c0cb800f034a04b40a187cf130e264c46a88250022053c06380cb065e0cb426e84df0782080418a816107a607547d140118006050c3e78991103e263463e893f00d2052c11180cd041606ec3578e7f1de5003e001800d028200d40cb80130072031a006c00302ea003402c90d913322fcc13f800f001a0164003875900a5003e001800d00b205d412e8188801b000c06b800d02ea001c12081bb25910036001800d00b200bc0768013032e0c84063400d800604e40ba80070296035c00681eb02de0ee40dd935f0e4a0074009400d800606241df8dcf000605d40c483ef1886050a003c00300e2001c0a08035023a004c2b8801b001a0044044800f0046062400081af1d4a07b2011c0090006029c2b88691077e1f4463b898d131e261c4c980e101b2243c63e884f12ae1c340888b9b06621d2c266819f052a137c387400f80060044006801b000e003c4028071006a04743488013028205a40128321007221f40e781d116e61cfc0fd81f30c1e063c11387f303210046001800d014e006c00381410ae2003c4028071006a047434880130022053c394818900ca033424586f32612374410b80e3129e0cb44c3815d08ae0f843e883d110890046001800d014e006c0388007006a04743488013008a05a409c8321049a070c7ff83b911210036001800f003607dc0668007028215c40388035023a1a4400880890226106c006814f00da062200dc0030012001c0a08571001e01c401a811d0d22004c034801b014e0284011807d0112044c012832f0f9e26344878da918fa20442c58d89143a2e6c4728455013900960018939014d008e00180090282029c2b88071023a1a44009814f0dda091c3e7898d127e36a46d2884f1e965e145c486d3065e0cb422a830b0bda0fcc1ba401b800600240348007028215c4007864f00e200d408e8691002600440448113001a062400d80cd0dd6122c0f78d19065e085c19689191276261c475895508b21f5c5e283d107a6018200dc00f000e21f43d081a5100a158c2e0801b024e4c640f694010cd2358c342840b2b3e44fa00dc007001e20142b185c1046244c2008c003000e05042b8800f00e200d408e8691002604b40da8189130e4a7a007c003000e00d4009811d028201c40a1800f0d3606ec2b88d29123224cc64e80cd0022008c05387cf1e9a407c510898d09be243c12f8d828023000c0dd83810285003e0018009000e05040a18071006a0474348801300d21f3c4c6898f1322243c4ab881f178a) (q (ReplayFast.packedGroup 3 0x2400381d102120044116808f001e004c00a8101081e022415881130002001469240158006003c009811d02de002c053856902ea062401c83bf253e495c4c68987109e22fc3848390801f0044003800f001100460018009000e074400681090016029c2b48ea500ee00440448113002a004c00287d1253e0ee40c4816b0062036c10293bd049500560068009000e1cd412982068023000c004800703a23a9403b800d0ac605d42e78019049e0bec0c48617239e1c941038012801b000c00580a7000e00ec00987cf131a31f400687ad0ec21b7424081bb21750036001800b0076004c00887ce8013000c00580a7000e) (ReplayFast.packedGroup 0 0x3800d013e000c004800b014e05d42b4811f0006002c0538569001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h56 h58 h59 h61 h62 h64 h91 h107 h113 h116 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z3295 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3956,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1549,Z2357⟩,⟨⟨(R u7 Z295 7),Z3500,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,Z4045,Z988,Z988⟩,Z1746,Z2484⟩,⟨⟨Z468,Z3689,Z468,Z468⟩,(R u71 Z1148 71),(R u6 Z1909 6),Z2703⟩,⟨⟨(R u6 Z644 6),Z3864,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1422 u91 91) u96 96),(R u121 Z2107 121),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3978,Z872,Z872⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u43 Z2389 43)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3546,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4083,Z1034,Z1034⟩,(R Z1798 u107 107),Z2551⟩,⟨⟨Z527,Z3724,Z527,Z527⟩,Z1216,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3886,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,Z2161,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3385,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z4000,Z902,Z902⟩,(R u65 Z1675 65),Z2422⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4117,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1832,Z2600⟩,⟨⟨Z572,Z3780,Z572,Z572⟩,Z1269,(R u71 Z1997 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2260,Z3088⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1716,Z2464⟩,⟨⟨Z434,Z3635,Z434,Z434⟩,⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z607,Z3823,Z607,Z607⟩,(R Z1319 u122 122),(R u120 Z2051 120),(R u120 Z2837 120)⟩,⟨⟨Z778,Z3934,Z778,Z778⟩,(R (R Z1530 u96 96) u126 126),Z2289,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3313 u96 96) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z840 u113 113),Z3962,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1575,Z2366⟩,⟨⟨(R u71 Z302 71),Z3509,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1000 u116 116),Z4052,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1752,(R u57 Z2490 57)⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,(R u71 Z1155 71),(R u6 Z1921 6),Z2713⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2126,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3351,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3982,Z878,Z878⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u43 Z2394 43)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3564,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4089,Z1041,Z1041⟩,Z1805,(R Z2562 u58 58)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3739,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1226 57),(R u7 Z1967 7),Z2760⟩,⟨⟨(R u7 Z700 7),Z3898,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,(R Z2167 u122 122),(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z161,Z3403,Z161,Z161⟩,⟨Z911,Z4004,Z911,Z911⟩,(R Z1687 u113 113),(R Z2431 u107 107)⟩,⟨⟨(R u65 Z405 65),Z3614,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4132,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1840,Z2607⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z2003 71),Z2818⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,(R u62 Z1491 62),Z2264,(R Z3101 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z4027,Z964,Z964⟩,Z1724,Z2470⟩,⟨⟨Z443,Z3651,Z443,Z443⟩,⟨(R u7 Z1116 7),Z4155,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1881,Z2649⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,(R u27 Z1334 27),(R u57 (R u43 Z2067 43) 57),(R u120 Z2841 120)⟩,⟨⟨(R Z791 u96 96),Z3940,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2302 u61 61),Z3243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z850,Z3966,Z850,Z850⟩,(R (R Z1583 u91 91) u96 96),(R Z2379 u126 126)⟩,⟨⟨(R u71 Z310 71),Z3515,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z4057,Z1004,Z1004⟩,(R u43 Z1763 43),(R u57 Z2499 57)⟩,⟨⟨(R u43 Z481 43),Z3712,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u32 Z1165 32),(R u70 Z1940 70),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),(R (R Z2142 u46 46) u58 58),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3372,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3988,Z886,Z886⟩,(R u1 Z1649 1),(R u43 Z2399 43)⟩,⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4106,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),(R Z2567 u58 58)⟩,⟨⟨Z556,Z3758,Z556,Z556⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z706 7),Z3902,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1477 u125 125),(R u43 Z2185 43),Z3052⟩⟩,⟨⟨⟨Z187,Z3412,Z187,Z187⟩,⟨Z925,Z4010,Z925,Z925⟩,Z1698,Z2444⟩,⟨⟨(R u65 Z412 65),Z3618,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1848 u116 116),(R Z2616 u59 59)⟩,⟨⟨Z580,Z3792,Z580,Z580⟩,(R (R Z1295 u28 28) u58 58),Z2016,Z2823⟩,⟨⟨(R u32 Z749 32),Z3924,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u62 (R u32 Z1496 32) 62),Z2268,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3470,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u28 28),Z4034,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1731,Z2475⟩,⟨⟨Z451,Z3656,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1889,Z2656⟩,⟨⟨Z622,Z3841,Z622,Z622⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 (R u43 Z2076 43) 57),Z2846⟩,⟨⟨(R u1 Z800 1),Z3944,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 (R u27 Z1539 27) 32),Z2317,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3970,Z860,Z860⟩,(R u32 Z1590 32),(R u43 Z2383 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3522,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z4078,Z1022,Z1022⟩,Z1778,(R u57 Z2506 57)⟩,⟨⟨Z501,Z3718,Z501,Z501⟩,(R u120 Z1193 120),(R u70 Z1947 70),Z2742⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1454 u61 61),Z2152,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3378,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3994,Z896,Z896⟩,(R u1 Z1659 1),Z2411⟩,⟨⟨(R u1 Z382 1),Z3577,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1060 6),Z4112,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z567,Z3763,Z567,Z567⟩,(R u121 Z1252 121),(R u71 Z1988 71),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1481,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3432,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u91 91),Z4016,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1705,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z425,Z3627,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4142,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2637⟩,⟨⟨(R Z601 u5 5),Z3816,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1309,Z2042,(R u120 Z2833 120)⟩,⟨⟨Z761,Z3928,Z761,Z761⟩,Z1512,(R Z2272 u107 107),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3489,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z4040,Z980,Z980⟩,Z1742,Z2479⟩,⟨⟨Z459,Z3663,Z459,Z459⟩,(R u71 Z1139 71),(R Z1900 u69 69),Z2663⟩,⟨⟨Z633,Z3860,Z633,Z633⟩,Z1415,(R u57 Z2083 57),Z2858⟩,⟨⟨(R u1 Z808 1),Z3948,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1544 32),(R Z2326 u125 125),(R Z3259 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3296,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z3957,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2359⟩,⟨⟨(R u7 Z296 7),Z3501,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z991,Z4047,Z991,Z991⟩,(R u43 Z1748 43),Z2485⟩,⟨⟨Z469,Z3690,Z469,Z469⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2704⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1423 u91 91) u96 96),(R u121 Z2109 121),(R u120 Z2894 120)⟩⟩,⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z873,Z3979,Z873,Z873⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2390⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3547,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4084,Z1035,Z1035⟩,Z1799,Z2553⟩,⟨⟨Z528,Z3733,Z528,Z528⟩,(R u57 (R u27 Z1220 27) 57),Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3895,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R Z2164 u122 122),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3386,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z903 27),Z4001,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z4118,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1834,Z2601⟩,⟨⟨Z573,Z3782,Z573,Z573⟩,Z1275,(R u71 Z1999 71),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z729 71),Z3915,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2261,Z3097⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3439,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z4024,Z952,Z952⟩,Z1720,Z2466⟩,⟨⟨Z437,Z3641,Z437,Z437⟩,⟨Z1105,Z4150,Z1105,Z1105⟩,(R Z1875 u5 5),(R (R Z2644 u113 113) u116 116)⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,(R Z1320 u122 122),(R u120 Z2054 120),(R u120 Z2838 120)⟩,⟨⟨(R Z786 u96 96),Z3937,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R Z1531 u96 96) u126 126),(R (R Z2297 u46 46) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3317,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3963,Z845,Z845⟩,Z1576,Z2368⟩,⟨⟨(R u71 Z303 71),Z3510,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1001 u116 116),Z4054,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u43 Z1754 43),(R u57 Z2493 57)⟩,⟨⟨(R u27 Z477 27),Z3707,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1156 71),(R u6 Z1924 6),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3352,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3983,Z880,Z880⟩,Z1640,(R u43 Z2395 43)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3566,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4102,Z1043,Z1043⟩,Z1806,(R Z2563 u58 58)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3753,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1968 7),(R u62 Z2761 62)⟩,⟨⟨(R u7 Z701 7),Z3899,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1471,(R Z2168 u122 122),(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z162,Z3405,Z162,Z162⟩,⟨(R u27 Z913 27),Z4005,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1693,(R Z2433 u107 107)⟩,⟨⟨(R u65 Z408 65),Z3615,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1843,Z2610⟩,⟨⟨Z577,Z3787,Z577,Z577⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z2004 71),Z2819⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,(R u32 Z1492 32),Z2265,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u28 28),Z4029,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1725,Z2472⟩,⟨⟨Z446,Z3652,Z446,Z446⟩,⟨(R u7 Z1118 7),Z4157,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1883,Z2650⟩,⟨⟨Z616,Z3837,Z616,Z616⟩,(R u27 Z1336 27),(R u57 Z2070 57),Z2843⟩,⟨⟨Z792,Z3941,Z792,Z792⟩,(R u32 Z1536 32),Z2304,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3967,Z854,Z854⟩,(R (R Z1585 u91 91) u96 96),(R Z2380 u126 126)⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1008,Z4058,Z1008,Z1008⟩,Z1769,(R u57 Z2502 57)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3713,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u32 Z1168 32),(R u70 Z1941 70),Z2729⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3373,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3991,Z889,Z889⟩,(R u1 Z1650 1),(R u43 Z2401 43)⟩,⟨⟨(R u1 Z376 1),Z3572,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4107,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1823 u44 44),Z2586⟩,⟨⟨Z560,Z3759,Z560,Z560⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨⟨Z709,Z3903,Z709,Z709⟩,(R Z1478 u125 125),(R u43 Z2188 43),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,⟨Z928,Z4013,Z928,Z928⟩,Z1699,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z417,Z3619,Z417,Z417⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1849 u116 116),(R Z2618 u59 59)⟩,⟨⟨Z590,Z3801,Z590,Z590⟩,Z1297,Z2022,Z2824⟩,⟨⟨(R u32 Z751 32),Z3925,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u62 (R u32 Z1497 32) 62),Z2269,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3471,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u28 28),Z4036,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1733,Z2476⟩,⟨⟨Z453,Z3658,Z453,Z453⟩,(R u7 Z1127 7),Z1890,Z2657⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 (R u43 Z2078 43) 57),Z2847⟩,⟨⟨(R u1 Z802 1),Z3945,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 (R u27 Z1540 27) 32),Z2320,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3973,Z863,Z863⟩,(R u32 Z1595 32),Z2385⟩,⟨⟨Z315,Z3524,Z315,Z315⟩,⟨(R Z1025 u5 5),Z4079,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,Z2541⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3719,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R u120 Z1196 120),(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,Z1456,Z2154,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3380,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3997,Z897,Z897⟩,Z1661,Z2412⟩,⟨⟨(R u1 Z383 1),Z3578,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4114,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1827,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z568,Z3775,Z568,Z568⟩,(R u121 Z1260 121),(R u71 Z1991 71),Z2785⟩,⟨⟨(R u71 Z721 71),Z3907,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1482 32),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3433,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z948 u91 91),Z4018,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1707,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z428,Z3629,Z428,Z428⟩,⟨(R u70 Z1099 70),Z4144,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1860,Z2639⟩,⟨⟨(R Z602 u5 5),Z3817,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1312,(R u120 Z2043 120),(R u120 Z2834 120)⟩,⟨⟨Z766,Z3929,Z766,Z766⟩,Z1513,(R Z2273 u107 107),Z3211⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z4041,Z982,Z982⟩,Z1743,Z2480⟩,⟨⟨Z460,Z3665,Z460,Z460⟩,(R u71 Z1142 71),(R Z1901 u69 69),Z2667⟩,⟨⟨(R u6 Z635 6),Z3861,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1416,(R u121 Z2096 121),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z809 1),Z3951,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u27 Z1545 27),(R Z2327 u125 125),(R Z3260 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z3298 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z832 65),Z3958,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1552 27),Z2360⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3505,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z4049,Z994,Z994⟩,Z1749,Z2486⟩,⟨⟨Z471,Z3691,Z471,Z471⟩,(R u71 Z1152 71),(R u6 Z1915 6),Z2706⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1424 u91 91) u96 96),(R Z2112 u107 107),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3980,Z875,Z875⟩,(R (R u32 Z1611 32) u64 64),Z2392⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3550,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4085,Z1037,Z1037⟩,Z1800,Z2554⟩,⟨⟨Z532,Z3735,Z532,Z532⟩,(R u57 Z1223 57),(R u7 Z1962 7),Z2753⟩,⟨⟨(R u7 Z695 7),Z3896,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,Z2165,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3388,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z4002,Z905,Z905⟩,(R u65 Z1681 65),(R Z2429 u107 107)⟩,⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1073 6),Z4120,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,Z2604⟩,⟨⟨Z574,Z3783,Z574,Z574⟩,Z1277,(R u71 Z2000 71),Z2806⟩,⟨⟨(R u71 Z730 71),Z3916,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1488 62),Z2262,(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z4025,Z958,Z958⟩,Z1721,Z2468⟩,⟨⟨Z440,Z3642,Z440,Z440⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,(R Z1876 u5 5),(R Z2645 u116 116)⟩,⟨⟨Z610,Z3830,Z610,Z610⟩,(R Z1321 u122 122),Z2059,(R u120 Z2839 120)⟩,⟨⟨(R Z789 u96 96),Z3938,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R Z1533 u96 96) u126 126),(R (R Z2299 u46 46) u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3964,Z847,Z847⟩,(R (R Z1581 u91 91) u96 96),(R Z2376 u126 126)⟩,⟨⟨(R u71 Z308 71),Z3512,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1002 u116 116),Z4055,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u43 Z1757 43),(R u57 Z2496 57)⟩,⟨⟨(R u43 Z478 43),Z3708,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1158,(R u70 Z1935 70),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3353,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3984,Z882,Z882⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z368,Z3568,Z368,Z368⟩,⟨Z1045,Z4104,Z1045,Z1045⟩,Z1812,(R Z2565 u58 58)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3756,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1971 7),(R u62 Z2762 62)⟩,⟨⟨(R u7 Z703 7),Z3900,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1475,(R Z2169 u122 122),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z163,Z3408,Z163,Z163⟩,⟨(R u27 Z916 27),Z4006,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1695,(R Z2434 u107 107)⟩,⟨⟨(R u65 Z409 65),Z3616,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1079,Z4134,Z1079,Z1079⟩,(R Z1846 u116 116),Z2613⟩,⟨⟨Z578,Z3789,Z578,Z578⟩,(R (R Z1293 u28 28) u58 58),Z2005,Z2820⟩,⟨⟨(R u32 Z745 32),Z3922,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1493 32),Z2266,(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3467,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u28 28),Z4031,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1727,Z2473⟩,⟨⟨Z447,Z3653,Z447,Z447⟩,⟨(R u7 Z1120 7),Z4159,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1884,Z2651⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,(R u27 Z1339 27),(R u57 Z2072 57),Z2844⟩,⟨⟨(R u1 Z795 1),Z3942,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1537 32),Z2306,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3968,Z856,Z856⟩,(R Z1586 u91 91),(R Z2381 u126 126)⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z4060,Z1013,Z1013⟩,Z1773,(R u57 Z2503 57)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3715,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u32 Z1174 32),(R u70 Z1944 70),Z2730⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2145,(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨⟨Z88,Z3375,Z88,Z88⟩,⟨Z892,Z3992,Z892,Z892⟩,(R u1 Z1653 1),Z2406⟩,⟨⟨(R u1 Z377 1),Z3574,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4108,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1824 u44 44),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z563,Z3760,Z563,Z563⟩,(R u121 Z1249 121),(R u7 Z1977 7),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z714 71),Z3904,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1479 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,⟨Z931,Z4014,Z931,Z931⟩,Z1701,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u70 Z1093 70),Z4140,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1850 u116 116),(R Z2619 u59 59)⟩,⟨⟨Z596,Z3803,Z596,Z596⟩,Z1306,(R Z2034 u56 56),(R Z2829 u56 56)⟩,⟨⟨(R u32 Z755 32),Z3926,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u62 Z1499 62),(R Z2270 u107 107),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4037,Z978,Z978⟩,Z1736,Z2477⟩,⟨⟨Z454,Z3660,Z454,Z454⟩,(R u7 Z1129 7),Z1892,Z2661⟩,⟨⟨(R Z627 u69 69),Z3858,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 (R u43 Z2080 43) 57),Z2849⟩,⟨⟨(R u1 Z804 1),Z3946,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 (R u27 Z1541 27) 32),(R Z2323 u125 125),Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3974,Z866,Z866⟩,(R u32 Z1601 32),(R u43 Z2387 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3530,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z4081,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1794 u107 107),Z2545⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3721,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R u120 Z1202 120),(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,Z1457,Z2156,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3382,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3998,Z898,Z898⟩,(R u65 Z1670 65),Z2416⟩,⟨⟨(R u1 Z385 1),Z3579,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1065 6),Z4115,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1829,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2786⟩,⟨⟨(R u71 Z723 71),Z3908,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1483 32),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3084⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3434,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z949 u91 91),Z4020,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1710,Z2462⟩,⟨⟨Z431,Z3632,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4146,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,(R (R Z2641 u113 113) u116 116)⟩,⟨⟨(R Z604 u5 5),Z3818,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1317 u122 122),(R u120 Z2045 120),(R u120 Z2835 120)⟩,⟨⟨Z769,Z3930,Z769,Z769⟩,(R Z1528 u96 96),(R Z2274 u107 107),Z3231⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,Z4042,Z983,Z983⟩,Z1744,Z2482⟩,⟨⟨Z463,Z3666,Z463,Z463⟩,(R u71 Z1144 71),(R Z1902 u69 69),Z2700⟩,⟨⟨(R u6 Z638 6),Z3862,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1417,(R u121 Z2098 121),(R u120 Z2888 120)⟩,⟨⟨(R u65 Z821 65),Z3952,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1546 27),(R Z2328 u125 125),(R Z3261 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z3307 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z835 65),Z3961,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u27 Z1553 27),Z2362⟩,⟨⟨(R u71 Z301 71),Z3508,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z999 u116 116),Z4051,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u43 Z1751 43),Z2487⟩,⟨⟨Z472,Z3692,Z472,Z472⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2707⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1426 u91 91) u96 96),Z2117,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3981,Z876,Z876⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u43 Z2393 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3563,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4087,Z1039,Z1039⟩,Z1803,Z2560⟩,⟨⟨(R Z548 u28 28),Z3737,(R Z548 u28 28),(R Z548 u28 28)⟩,(R u57 Z1225 57),(R u7 Z1965 7),(R u62 Z2758 62)⟩,⟨⟨(R u7 Z697 7),Z3897,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1466,(R Z2166 u122 122),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3390,Z141,Z141⟩,⟨(R u27 Z907 27),Z4003,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1684 65),(R Z2430 u107 107)⟩,⟨⟨(R u65 Z403 65),Z3613,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1074 6),Z4122,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1838,Z2606⟩,⟨⟨Z575,Z3784,Z575,Z575⟩,Z1286,(R u71 Z2002 71),Z2817⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u62 Z1490 62),Z2263,(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4026,Z963,Z963⟩,Z1722,Z2469⟩,⟨⟨Z442,Z3645,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4153,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1880,(R Z2646 u113 113)⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,(R u27 Z1333 27),Z2064,(R u120 Z2840 120)⟩,⟨⟨(R Z790 u96 96),Z3939,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1534,(R (R Z2301 u46 46) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3965,Z849,Z849⟩,(R (R Z1582 u91 91) u96 96),(R Z2378 u126 126)⟩,⟨⟨(R u71 Z309 71),Z3514,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1003 u116 116),Z4056,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u43 Z1760 43),(R u57 Z2497 57)⟩,⟨⟨(R u27 Z480 27),Z3710,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1163,(R u70 Z1938 70),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1449,(R (R Z2141 u44 44) u58 58),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3355,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3987,Z884,Z884⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4105,Z1048,Z1048⟩,(R Z1820 u44 44),(R Z2566 u58 58)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3757,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1973 7),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z704 7),Z3901,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1476 u125 125),(R u43 Z2183 43),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨Z164,Z3410,Z164,Z164⟩,⟨Z921,Z4009,Z921,Z921⟩,Z1696,Z2435⟩,⟨⟨(R u65 Z411 65),Z3617,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1847,(R Z2615 u59 59)⟩,⟨⟨Z579,Z3791,Z579,Z579⟩,(R Z1294 u58 58),Z2011,Z2821⟩,⟨⟨Z746,Z3923,Z746,Z746⟩,(R u62 (R u32 Z1494 32) 62),Z2267,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3469,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u28 28),Z4032,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1730,Z2474⟩,⟨⟨Z450,Z3654,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4161,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1886,Z2655⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2074 57),Z2845⟩,⟨⟨(R u1 Z798 1),Z3943,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1538 32),Z2311,Z3254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3969,Z858,Z858⟩,(R u32 Z1589 32),Z2382⟩,⟨⟨(R u71 Z313 71),Z3521,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z4062,Z1019,Z1019⟩,Z1775,(R u57 Z2505 57)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3716,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R Z1186 u56 56),(R u70 Z1946 70),Z2736⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1453 u61 61),Z2147,(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3376,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3993,Z894,Z894⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4110,Z1057,Z1057⟩,(R Z1825 u44 44),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z566,Z3762,Z566,Z566⟩,(R u121 Z1251 121),(R u7 Z1978 7),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z717 71),Z3905,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),(R (R u43 Z2192 43) u44 44),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z190,Z3417,Z190,Z190⟩,⟨Z937,Z4015,Z937,Z937⟩,Z1704,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z424,Z3623,Z424,Z424⟩,⟨(R u70 Z1095 70),Z4141,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1851 u116 116),(R Z2620 u59 59)⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,Z1307,(R Z2035 u56 56),(R Z2830 u56 56)⟩,⟨⟨(R u32 Z758 32),Z3927,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u62 Z1500 62),(R Z2271 u107 107),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z4039,Z979,Z979⟩,Z1741,Z2478⟩,⟨⟨Z457,Z3661,Z457,Z457⟩,(R u7 Z1130 7),Z1895,Z2662⟩,⟨⟨(R Z628 u69 69),Z3859,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2081 57),Z2850⟩,⟨⟨(R u1 Z806 1),Z3947,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1543 32),(R Z2325 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3977,Z868,Z868⟩,(R u32 (R Z1608 u28 28) 32),(R u43 Z2388 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3545,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4082,Z1032,Z1032⟩,(R Z1797 u107 107),Z2547⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3722,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1210 u96 96),(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,Z2158,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3384,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z900 27),Z3999,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u65 Z1673 65),Z2418⟩,⟨⟨Z391,Z3589,Z391,Z391⟩,⟨(R u6 Z1067 6),Z4116,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1830,Z2594⟩,⟨⟨Z570,Z3778,Z570,Z570⟩,(R Z1263 u91 91),(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 (R u32 Z1485 32) 62),(R (R u43 Z2196 43) u59 59),Z3085⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u91 91),Z4021,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1715,Z2463⟩,⟨⟨Z433,Z3633,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4147,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R Z605 u5 5),Z3821,(R Z605 u5 5),(R Z605 u5 5)⟩,(R Z1318 u122 122),(R u120 Z2049 120),(R u120 Z2836 120)⟩,⟨⟨Z772,Z3933,Z772,Z772⟩,(R (R Z1529 u96 96) u126 126),Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3498,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z985,Z4043,Z985,Z985⟩,Z1745,Z2483⟩,⟨⟨Z466,Z3670,Z466,Z466⟩,(R u71 Z1146 71),Z1905,Z2701⟩,⟨⟨(R u6 Z641 6),Z3863,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1421,(R u121 Z2100 121),(R u120 Z2889 120)⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1547 27),Z2356,(R Z3263 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
