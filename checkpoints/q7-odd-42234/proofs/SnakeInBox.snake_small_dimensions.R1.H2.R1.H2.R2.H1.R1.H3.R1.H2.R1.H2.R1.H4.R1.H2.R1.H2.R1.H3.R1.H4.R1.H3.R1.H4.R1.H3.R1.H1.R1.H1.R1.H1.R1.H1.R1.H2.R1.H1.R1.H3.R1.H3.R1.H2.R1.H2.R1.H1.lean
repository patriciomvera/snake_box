import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 139654083887216) (lf 141841429446674) (lf 141841429446674)) (lf 8707709976289488486564) (lf 8560262142083443769480) (lf 25233924152)) (node (lf 3691192343) (lf 101716973740181) (lf 12396716465226540220488) (lf 3293455)) (node (lf 14832345243) (lf 11584825526706189451290) (lf 6241869909) (lf 3375445)) (node (lf 3691372583) (lf 17248428193) (lf 13429734148749316948012) (lf 3473791))) (node (node (lf 148439304618014) (lf 12819226791) (lf 129207314768067) (lf 210015244632126)) (node (lf 10330428896601853558792) (lf 11437260579666835947542) (lf 6107586579) (lf 3211553)) (node (lf 14966595743) (lf 33539064504349) (lf 122610177917086) (lf 3408225)) (node (lf 128104447402149) (lf 14161600707) (lf 69826438324303) (lf 128654135607336))) (node (node (lf 10403111059) (lf 132503030833321) (lf 14027432133) (lf 1153061708313116862)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 121510330671253) (lf 3391797)) (node (lf 3422871587) (lf 69823216672799) (lf 24025874502) (lf 3178861)) (node (lf 58827831861283) (lf 112163609419970) (lf 1657386792661942320) (lf 116560447045686))) (node (node (lf 99516071190675) (lf 12148170899) (lf 14966989007) (lf 3482023)) (node (lf 120409073901723) (lf 136901614297241) (lf 136354006106264) (lf 3350935)) (node (lf 3557105701) (lf 140200551833775) (lf 130307900137643) (lf 3539315)) (node (lf 1417261) (lf 1477224663142154308) (lf 679987) (lf 128656283091016)))) (node (node (node (lf 13020446866) (lf 4228259887) (lf 58829979607107) (lf 136905775456473)) (node (lf 10256632915856673923090) (lf 103915996881045) (lf 114912791199944) (lf 3195157)) (node (lf 12684861589) (lf 103916399583387) (lf 51133398294557) (lf 3490133)) (node (lf 100617059377319) (lf 1153025970829394080) (lf 131957302050988) (lf 100065759117336))) (node (node (lf 13825851550) (lf 1450033) (lf 5167996997) (lf 141304358953199)) (node (lf 101715094462613) (lf 105015642742935) (lf 14698569923) (lf 3408169)) (node (lf 12819095703) (lf 12685107357) (lf 23623073824) (lf 3375461)) (node (lf 128105521160359) (lf 1613893) (lf 132507192090831) (lf 139649252048936))) (node (node (lf 14161240211) (lf 3691421747) (lf 15906480325) (lf 17249067249)) (node (lf 50031738724379) (lf 66524279119913) (lf 990909030104334484) (lf 3522869)) (node (lf 11476983971) (lf 12819325087) (lf 136905372803241) (lf 3342701)) (node (lf 102816082665643) (lf 1630279) (lf 141303419347177) (lf 136351656640566))) (node (node (lf 117110136283283) (lf 12550824099) (lf 16040714443) (lf 3178761)) (node (lf 981886983952621714) (lf 101716973658265) (lf 1558295504352788506) (lf 3227973)) (node (lf 99517145063587) (lf 12819341473) (lf 1071986469458690250) (lf 3424633)) (node (lf 7315234853) (lf 128106595147973) (lf 2023603) (lf 128657088397396)))) (node (node (node (lf 11275534473) (lf 7449600047) (lf 120410416455883) (lf 136904835801273)) (node (lf 86871620378770) (lf 846776247694688404) (lf 696403) (lf 3277079)) (node (lf 2214846487) (lf 7010609527555859234970) (lf 121510733455565) (lf 3473751)) (node (lf 100067236438178) (lf 5033730115) (lf 7584211051) (lf 136349643374616))) (node (node (lf 1812127763) (lf 1369155862660497452) (lf 7315529805) (lf 141304358756543)) (node (lf 101715631349909) (lf 9076653869361651925142) (lf 51132995510293) (lf 3522857)) (node (lf 1318945) (lf 12685058205) (lf 15772442819) (lf 3539301)) (node (lf 6789194545579406164104) (lf 5167980613) (lf 140203773485263) (lf 119858847760436))) (node (node (lf 29139004465171) (lf 3959873587) (lf 5436465227) (lf 3187075)) (node (lf 10404368998033204142098) (lf 101717107974313) (lf 188021991850006) (lf 3473719)) (node (lf 15235113123) (lf 17114325175) (lf 136355549880488) (lf 3441009)) (node (lf 129205167038635) (lf 598087) (lf 141303419314353) (lf 116560715481146))) (node (node (lf 117110136348821) (lf 31339638579237) (lf 8781650092566125297862) (lf 3244301)) (node (lf 6241361947) (lf 16711622825) (lf 121510733373595) (lf 3457353)) (node (lf 98967322140834) (lf 12819243169) (lf 1071985919098699946) (lf 3539321)) (node (lf 12684992683) (lf 119310502109321) (lf 135255098540210) (lf 139652204838996)))) (node (node (node (lf 1417373) (lf 16040468655) (lf 129207314784459) (lf 1121531562716496056)) (node (lf 18143619768341) (lf 34638307680279) (lf 745555) (lf 3244315)) (node (lf 10551816850933027127318) (lf 846779546229620890) (lf 121510263619740) (lf 3490139)) (node (lf 10920724715757726105608) (lf 13356277955) (lf 7584210991) (lf 102265856147496))) (node (node (lf 82814444134824463330082835) (lf 11879702697) (lf 14027432139) (lf 140203773386943)) (node (lf 6789122479188201341064) (lf 1515577) (lf 1531274456545656852) (lf 3211569)) (node (lf 10805829785) (lf 34638576148511) (lf 23891640356) (lf 3457383)) (node (lf 8560118009301034107016) (lf 112713432342723) (lf 1144045712696787118) (lf 1474612))) (node (node (lf 46732801155093) (lf 3959840787) (lf 7449731147) (lf 3326211)) (node (lf 120407060603027) (lf 12416639129) (lf 136903762026649) (lf 3178813)) (node (lf 2751766563) (lf 105015911309471) (lf 1630363545496281162) (lf 3391859)) (node (lf 129205167022243) (lf 13423403202) (lf 8892402629997261095088) (lf 136351925076026))) (node (node (lf 1237015) (lf 11363464596172608782372) (lf 5436448841) (lf 3162383)) (node (lf 6241361941) (lf 1531963) (lf 999920078253801626) (lf 3293515)) (node (lf 2751782947) (lf 12685025441) (lf 7315742797) (lf 3359103)) (node (lf 15906250925) (lf 8560262142083443769540) (lf 139654621749430) (lf 131957099724906))))) (node (node (node (node (node (lf 1335443) (lf 2031736) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 8560262142083443753096) (lf 25233924152)) (node (lf 2080563219) (lf 103915996995733) (lf 114912858317001) (lf 3326223)) (node (lf 10805813397) (lf 105016045559987) (lf 6241869901) (lf 3391829)) (node (lf 10846928735012546469922) (lf 855787295642878112) (lf 132507057873101) (lf 3506559))) (node (node (lf 1433759) (lf 16040452263) (lf 1053955576194228418) (lf 25636626494)) (node (lf 10330428900450345598984) (lf 11437233557518980268054) (lf 14698586323) (lf 3277089)) (node (lf 10671579287) (lf 1423171021246398492) (lf 139652943790238) (lf 3440993)) (node (lf 101716705222823) (lf 15235342531) (lf 8523735119) (lf 131952670539816))) (node (node (lf 12013723795) (lf 16174686381) (lf 14832771277) (lf 1148553160883421374)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 990910679573217476) (lf 3424565)) (node (lf 11208532131) (lf 11732412989545260630046) (lf 24025874470) (lf 3195245)) (node (lf 10994520702001000833058) (lf 116561655931074) (lf 141303419363561) (lf 119858981978166))) (node (node (lf 117108257235091) (lf 12550856883) (lf 16040730831) (lf 3514795)) (node (lf 120409073868947) (lf 12416622761) (lf 1794139) (lf 3547567)) (node (lf 3557138469) (lf 140200551833759) (lf 131407411962059) (lf 3252619)) (node (lf 3288703019) (lf 1477220814650114056) (lf 24830951474) (lf 1638472)))) (node (node (node (lf 40134926082057) (lf 7449485359) (lf 12175256455500821782594) (lf 136905775456441)) (node (lf 87421443301523) (lf 846777897163571364) (lf 131955422773452) (lf 3277077)) (node (lf 14832345237) (lf 105015911276715) (lf 6241820749) (lf 3359063)) (node (lf 100617059360931) (lf 1153025970560958624) (lf 130307833036972) (lf 102264782405656))) (node (node (lf 1204243) (lf 62125695688745) (lf 6241755211) (lf 141304358953183)) (node (lf 101715631349911) (lf 135801968320663) (lf 14698569875) (lf 3424553)) (node (lf 14966579351) (lf 103916399665325) (lf 193520221159456) (lf 3391845)) (node (lf 128104447402121) (lf 4899512387) (lf 132507192090799) (lf 100067638165556))) (node (node (lf 7748434236364146507923) (lf 3959857203) (lf 15906611405) (lf 17249018097)) (node (lf 50031738740763) (lf 66524279119897) (lf 5570617367) (lf 3359031)) (node (lf 12013854883) (lf 17114325179) (lf 132506789159081) (lf 3285391)) (node (lf 129204361732267) (lf 4899528771) (lf 132507057856721) (lf 1490998))) (node (node (lf 99516339658901) (lf 12550824083) (lf 14966972615) (lf 3227913)) (node (lf 1286173) (lf 136901614280873) (lf 122610379350227) (lf 3293509)) (node (lf 99517413499043) (lf 17248542909) (lf 1071986469458690218) (lf 3449251)) (node (lf 7315365933) (lf 119311039013061) (lf 1859795) (lf 131955623329876)))) (node (node (node (lf 13423018121) (lf 11879702699) (lf 129206509478091) (lf 1153058410315186392)) (node (lf 100066162573463) (lf 846777897163456660) (lf 6107603027) (lf 3375385)) (node (lf 4228128799) (lf 855787295844221098) (lf 121510733455517) (lf 3490135)) (node (lf 1384489) (lf 5570601027) (lf 69826572574827) (lf 1245208))) (node (node (lf 3422740499) (lf 97318524526761) (lf 6241755205) (lf 140204310388959)) (node (lf 119307817394325) (lf 9076626847213796245654) (lf 1531274456545771588) (lf 3195179)) (node (lf 2214846489) (lf 851282596235411612) (lf 15772442787) (lf 3359079)) (node (lf 8560081976655523119240) (lf 5704851525) (lf 140203773485231) (lf 128654940913716))) (node (node (lf 46731190509587) (lf 3691405347) (lf 5436465223) (lf 3195139)) (node (lf 102815008792731) (lf 101717107974297) (lf 22951804950) (lf 3506487)) (node (lf 8338730055520019054755) (lf 17114325167) (lf 131957033337000) (lf 3457393)) (node (lf 102816082649251) (lf 581699) (lf 132506789224625) (lf 119859250413626))) (node (node (lf 810733705035423890) (lf 31339638579221) (lf 1712209) (lf 3260685)) (node (lf 2214830101) (lf 16711622809) (lf 122610245001371) (lf 3162443)) (node (lf 98967590576290) (lf 17248542881) (lf 1941613) (lf 3187075)) (node (lf 15906218155) (lf 128106595131529) (lf 17114800375) (lf 136354072559706)))) (node (node (node (lf 1679517) (lf 11745452199) (lf 120410416439491) (lf 1153058409375531192)) (node (lf 18143619768329) (lf 30239992635415) (lf 680003) (lf 3277083)) (node (lf 10805829787) (lf 855786745484361882) (lf 140202699612367) (lf 3342685)) (node (lf 10920724719606218129416) (lf 13624713411) (lf 8523735147) (lf 109962437656616))) (node (node (lf 10134659219) (lf 132503030849705) (lf 13758980293) (lf 1153061708850118878)) (node (lf 7969714099905612644488) (lf 31339772813353) (lf 121510599237829) (lf 3309873)) (node (lf 10805813401) (lf 69823216705591) (lf 23891312676) (lf 3539303)) (node (lf 1400875) (lf 117111478853827) (lf 1974385) (lf 139650057355316))) (node (node (lf 46732801187861) (lf 12282405043) (lf 7449731143) (lf 3350935)) (node (lf 120409073885339) (lf 16711622839) (lf 136903761928345) (lf 3277117)) (node (lf 3557072931) (lf 140200551866551) (lf 1630363545496281130) (lf 3424627)) (node (lf 837765199746654370) (lf 13826064583) (lf 9445818464107209818288) (lf 1523770))) (node (node (lf 1677910035) (lf 11363464596172608782356) (lf 62127843418185) (lf 3211535)) (node (lf 10805813403) (lf 34638710399003) (lf 990912328639266970) (lf 3342667)) (node (lf 3154452519) (lf 17248526513) (lf 7315742765) (lf 3383707)) (node (lf 12684992677) (lf 7969930299079227113608) (lf 2039929) (lf 1917034))))) (node (node (node (node (node (lf 1597587) (lf 139654620758136) (lf 1597587) (lf 1597587)) (lf 3288719403) (lf 1663051) (lf 25233924152)) (node (lf 3691175955) (lf 99517816152213) (lf 132505178595529) (lf 3358995)) (node (lf 12684894365) (lf 105016045559963) (lf 6241869853) (lf 3424597)) (node (lf 96218610196643) (lf 1153025970829459632) (lf 132507057873069) (lf 92369177608216))) (node (node (lf 1695903) (lf 16040583343) (lf 1679437) (lf 210015244632126)) (node (lf 10330428900450345582600) (lf 105015777091735) (lf 14295916739) (lf 3178789)) (node (lf 12819095707) (lf 12685107381) (lf 139652943691934) (lf 3490145)) (node (lf 128104984289447) (lf 15235375299) (lf 8523735087) (lf 136350717116456))) (node (node (lf 14161207443) (lf 16174686377) (lf 15906513101) (lf 141304358969585)) (node (lf 1269787) (lf 66524279136281) (lf 990910679573217428) (lf 3473717)) (node (lf 11476967587) (lf 12819325111) (lf 24025546790) (lf 3244397)) (node (lf 10994736874783114616866) (lf 116561924366530) (lf 132507192074417) (lf 128655075131446))) (node (node (lf 99516339626131) (lf 12282388643) (lf 13893198023) (lf 3547567)) (node (lf 837756402579759250) (lf 12416622745) (lf 1558296054712647754) (lf 3457347)) (node (lf 10773132750418941878306) (lf 9371806279240076607646) (lf 131407411765419) (lf 3375481)) (node (lf 3288703013) (lf 1477224663142154248) (lf 2023651) (lf 139651399532616)))) (node (node (node (lf 145138219417609) (lf 4228243495) (lf 12175328513094859710530) (lf 141303956185305)) (node (lf 100615582834835) (lf 846777897163571348) (lf 131955422757064) (lf 3162391)) (node (lf 14832607389) (lf 105015911276699) (lf 6241820701) (lf 3408215)) (node (lf 95668787273890) (lf 1153024871049330848) (lf 131957301805228) (lf 116558433779736))) (node (node (lf 1543675923) (lf 62125695672361) (lf 5436448837) (lf 141304358887647)) (node (lf 119307817394327) (lf 7010591510958326464662) (lf 1744981) (lf 3457321)) (node (lf 14966841503) (lf 103916399665309) (lf 23622975520) (lf 3424613)) (node (lf 128104984289445) (lf 46734412128323) (lf 140203907735759) (lf 102266661453876))) (node (node (lf 1220629) (lf 3557187619) (lf 8707854109071898132676) (lf 141304291852528)) (node (lf 50031738707987) (lf 66524279021593) (lf 22951903302) (lf 3408183)) (node (lf 15235080355) (lf 12819292335) (lf 136904835670185) (lf 3375473)) (node (lf 102815948431523) (lf 5302198343) (lf 132507057856689) (lf 139650191573046))) (node (node (lf 117108525703317) (lf 6863008549520194945170) (lf 16040714439) (lf 3178765)) (node (lf 2214830107) (lf 136901614280857) (lf 122610379350219) (lf 3342661)) (node (lf 99517413531813) (lf 12819308721) (lf 1071986469458493610) (lf 3473785)) (node (lf 11879686315) (lf 128107132035269) (lf 1859763) (lf 136353669906516)))) (node (node (node (lf 13423149193) (lf 11879702695) (lf 120410282221763) (lf 1153058410315186360)) (node (lf 100066162565266) (lf 1499191) (lf 5704933443) (lf 3490073)) (node (lf 2080595991) (lf 855787295844221082) (lf 121510666338508) (lf 3391835)) (node (lf 26940786663461) (lf 5033746499) (lf 8523751535) (lf 98967321215016))) (node (node (lf 5570224147) (lf 11879702701) (lf 7315497029) (lf 140204310388927)) (node (lf 119309428007061) (lf 9076653869361651826838) (lf 1531274456545771540) (lf 3244331)) (node (lf 2214830105) (lf 1564735) (lf 128658095751330) (lf 3408231)) (node (lf 8560118005452542083208) (lf 5704884293) (lf 1080995317913600174) (lf 131953475846196))) (node (node (lf 46732801122323) (lf 3691405331) (lf 7449747535) (lf 3219847)) (node (lf 120407194837147) (lf 136901614297269) (lf 136903762026697) (lf 3522871)) (node (lf 1351717) (lf 17114325151) (lf 136355079848104) (lf 3482023)) (node (lf 129204361715875) (lf 647239) (lf 9445818464107210014928) (lf 128655343566906))) (node (node (lf 954848893111279762) (lf 29140480991253) (lf 5436465225) (lf 3293453)) (node (lf 6241394717) (lf 136901614182553) (lf 999920078253867210) (lf 3195211)) (node (lf 98967590600869) (lf 12685090993) (lf 7584194667) (lf 3219847)) (node (lf 11879686309) (lf 128107668971721) (lf 16712130743) (lf 1785946)))) (node (node (node (lf 1679533) (lf 12819226795) (lf 129206509461699) (lf 2089087)) (node (lf 18143619751945) (lf 34638307581975) (lf 679955) (lf 3440927)) (node (lf 10805829783) (lf 1548349) (lf 140202699612319) (lf 3318163)) (node (lf 97318121824421) (lf 15235326147) (lf 7449960527) (lf 116559507521576))) (node (node (lf 10403094675) (lf 16174686383) (lf 14832738507) (lf 1153061708850118846)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 121510599237781) (lf 3326257)) (node (lf 88521290514584) (lf 69823216705583) (lf 195720318058532) (lf 3391851)) (node (lf 58827831877675) (lf 117111747289283) (lf 1657386792662171728) (lf 102266795671606))) (node (node (lf 10182836931263069331474) (lf 12550840499) (lf 14027448523) (lf 3416479)) (node (lf 102815008776339) (lf 101717107875993) (lf 119311240331416) (lf 3277119)) (node (lf 29140078370853) (lf 140200551866543) (lf 1630362445917274154) (lf 3473779)) (node (lf 1053937981860438178) (lf 13826056386) (lf 9445818464106941382832) (lf 139650460008506))) (node (node (lf 30238650343447) (lf 11363446580124630417428) (lf 7583965261) (lf 3244303)) (node (lf 10537361557) (lf 34638576115739) (lf 999919527894007962) (lf 3178833)) (node (lf 3691323431) (lf 17248526497) (lf 7584194637) (lf 3408255)) (node (lf 15906218149) (lf 8560226109437932765320) (lf 3080313) (lf 139653681234026))))) (node (node (node (node (node (lf 1597603) (lf 2080894) (lf 1597603) (lf 1597603)) (lf 3288719399) (lf 58829979623499) (lf 141303956300009)) (node (lf 3691241495) (lf 103916265447573) (lf 132505178579145) (lf 3522835)) (node (lf 14832378013) (lf 103916399648923) (lf 51133398294605) (lf 3473749)) (node (lf 100616656707747) (lf 1153025970829459616) (lf 131957302051020) (lf 98966247473176))) (node (node (lf 1695919) (lf 8781505959783715651750) (lf 5436448843) (lf 210015244632126)) (node (lf 88520954929301) (lf 101717107859607) (lf 14295916691) (lf 3326247)) (node (lf 14966579355) (lf 12685107373) (lf 23623073872) (lf 3514795)) (node (lf 101716168335497) (lf 8338874188302428700867) (lf 140203907735787) (lf 1376296))) (node (node (lf 12013756563) (lf 1080961229026328744) (lf 14832738501) (lf 17249067257)) (node (lf 32437539397651) (lf 31339638497305) (lf 972894631594852500) (lf 3506485)) (node (lf 15235063971) (lf 12819325103) (lf 136905372803273) (lf 3309933)) (node (lf 96218878664867) (lf 116561924391109) (lf 132507191877809) (lf 131953610063926))) (node (node (lf 117108525670547) (lf 12282388627) (lf 14966972619) (lf 3383707)) (node (lf 981871590655615122) (lf 16711622837) (lf 1558296054712647706) (lf 3178821)) (node (lf 95119098552483) (lf 12819341489) (lf 129207851638955) (lf 3408249)) (node (lf 4094042157) (lf 1477224663142137864) (lf 2023635) (lf 119860995244116)))) (node (node (node (lf 110512261243017) (lf 7449468967) (lf 12175328519692063703115) (lf 141303956185273)) (node (lf 100615985504407) (lf 828761849185206420) (lf 1728595) (lf 3227927)) (node (lf 1302559) (lf 105015911211163) (lf 12839352759550854397980) (lf 3424599)) (node (lf 100067236446375) (lf 4765294659) (lf 1957999) (lf 119856968712216))) (node (node (lf 1812111379) (lf 1369121227842879528) (lf 6241787981) (lf 141304358887615)) (node (lf 88520954912905) (lf 9076653869361651925158) (lf 46734814781461) (lf 3506473)) (node (lf 8191210140627843104918) (lf 12685058221) (lf 193520221159456) (lf 3457381)) (node (lf 128105521225897) (lf 5704818755) (lf 140203907735727) (lf 116560312827956))) (node (node (lf 29138736029715) (lf 3557187603) (lf 1695823) (lf 3162371)) (node (lf 10404224882845128286226) (lf 12416639157) (lf 22951903254) (lf 3424567)) (node (lf 12013887651) (lf 12819292319) (lf 136355549880520) (lf 3408241)) (node (lf 129204227498147) (lf 5302198343) (lf 141303419314385) (lf 109963645616186))) (node (node (lf 117110136316053) (lf 1482805) (lf 16040845519) (lf 3195149)) (node (lf 1946378261) (lf 12416524441) (lf 122610379350171) (lf 3375433)) (node (lf 94569275629730) (lf 17248542905) (lf 1062978719843958954) (lf 3506553)) (node (lf 11611234469) (lf 128107668906181) (lf 1728691) (lf 1736788)))) (node (node (node (lf 147339658756124) (lf 12819243183) (lf 129206375243971) (lf 1153058410315055288)) (node (lf 1253401) (lf 31339772698647) (lf 5704933395) (lf 3195163)) (node (lf 4228112407) (lf 855787295844155546) (lf 121510666338460) (lf 3440987)) (node (lf 10920724719606218145828) (lf 11880072519325024026691) (lf 7584211023) (lf 100066832859176))) (node (node (lf 3422773267) (lf 132503030849709) (lf 7315628109) (lf 140204310257855)) (node (lf 119309428072601) (lf 9076653868811560468630) (lf 1531270608053633044) (lf 3178801)) (node (lf 1297054836638056472) (lf 34638576148527) (lf 23891640388) (lf 3424615)) (node (lf 8560118009301034123400) (lf 11953868503918762827842) (lf 1144046262788145326) (lf 136351522422836))) (node (node (lf 29139004497941) (lf 3959840803) (lf 5302214727) (lf 3227907)) (node (lf 102814874558611) (lf 12416639145) (lf 119311307448473) (lf 3391803)) (node (lf 29139809902627) (lf 105015911309487) (lf 1925227) (lf 3359091)) (node (lf 129205167055019) (lf 113812943986883) (lf 9445818464107210014896) (lf 131953878499386))) (node (node (lf 954862087519248530) (lf 33538930286613) (lf 7583965263) (lf 3326221)) (node (lf 4093878293) (lf 9150418326558640242840) (lf 999920078253867162) (lf 3244363)) (node (lf 1368103) (lf 17248526521) (lf 62129722712141) (lf 3416479)) (node (lf 12685025453) (lf 128107668906121) (lf 17114783927) (lf 139652607492186)))) (node (node (node (lf 13691617436) (lf 16040452267) (lf 129207314800843) (lf 25636626542)) (node (lf 10330428900450345598996) (lf 11437260579666835947558) (lf 6107586627) (lf 3178785)) (node (lf 12819112095) (lf 33539064504365) (lf 139652943790286) (lf 3375457)) (node (lf 101716168335525) (lf 13624729795) (lf 7449960495) (lf 119858042454056))) (node (node (lf 12013707411) (lf 11879686313) (lf 15906480331) (lf 1153061708849987774)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 119311307415701) (lf 3375413)) (node (lf 2617548835) (lf 69823216705567) (lf 7449665575) (lf 3441003)) (node (lf 58827831894059) (lf 117111747322053) (lf 1657386792662171696) (lf 109963377180726))) (node (node (lf 10182981046451145187346) (lf 12148170915) (lf 14027448519) (lf 3449251)) (node (lf 120407194820755) (lf 136901614297257) (lf 136354006204568) (lf 3309887)) (node (lf 3020234789) (lf 140200551866527) (lf 130307900334283) (lf 3506547)) (node (lf 1053944579064430763) (lf 1646665) (lf 9445818463007429755056) (lf 116561655005256))) (node (node (lf 2080579607) (lf 11363464594523139899412) (lf 7583965257) (lf 3260687)) (node (lf 12684861595) (lf 11584834534455804051482) (lf 1810525) (lf 3342673)) (node (lf 3691307043) (lf 17248493729) (lf 7584194605) (lf 3441023)) (node (lf 15906349229) (lf 8560262138234951729288) (lf 25233924152) (lf 1966192))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26f61cd84229377178c38184cc93730d2c32148f191e21d92348c021011219fc3a58690936f092c13c470789661c1c29d49b582ee15124d9c263056d1c163b587048e5b1dac39647398e721e024d8c6470c7d26be3238616935b192c46049ab8b3625ba36ac6e30da926a643f85fc8acf159c18d49a7808e03924d2c2630be1268e177838293432134388487790ee1cca4cfc6230efe1dac39b88d0933b0ea447e47538eaa1d4a4cdc3d108fe0f8247ec5fd11fa12ca4ccc59507a223a430f49978542213c14f467d8cfa0082479c49911e6180a4cac6110715264e1e886608e731d5439c85409323008433f874b0d4604da4c7c25b0be1263619d82510c4625b415047258e4e1c924c5c5750a71262624c89608c6718cc2b4498791ca1c7a3a6c77b0e9926162ca8978930716442a047098e12256a42ec53310b92606131831292b30f244ac497d809a25f24bfc069052125f61d484c692f71da42f848ed82c214e2365c8ed0d9525e63bc861e92ef1de44a1465f8e6e197c4bac77f0c3d25ce2b985368e131c242fe497180b209f24b7c17d0a8522560be85e30a8622543ac496d8efe1b3e3b586ce92d71dfc4b4c76b0e6d1d5e15f85fe8813102430146678cce1d5c49a48c782fe150a369c7130e4e1b4a3b4c003000a14d2381c70d0eee1d6232ec65d0e051c2646387688cc709f436386630e122542473c8e712a1259e1e483fa8e171c2c333871f0a5125960b0827c92c723943b249618102133a462c4cf118a1c4a4abc95704f5257e1d984b292bb1244259495b88fe149a4acc58f0a81255e47286be8cc3150439c86610e2213324aac90b10bd254e175861492a3124425a494f921614e24a6c60510a614e24a5c491101d252629a85f0928f166c2a0494584a221024a1c5930c3d25062cd8542927f0b3c1c6493d87560f2c1f1493b82fa151249cc579076a14da49bc5f30be124d612885e2926715d429b46538eea194a33dc67b004124c612482a0925f166c30f492d80ae09ea44fc059113d24ae1a8863c925312f4148492782ee150a336c66d002d2496248892380b212d2490c3b30a6d247e48585368ca30b2c300464f8ca2193a479c8f30ec924761e884cc88131dbc44684b4880f06f40e084e709ca03240668409080e20ba48dc39b08760f12153c143054e0a3a48cc4a309ed245e16b82ae922b111c1e240a5858e002c0524913823a04a41c4491188d211742ee490f8b5a12142ee490d86a218fa485c8530bf9197632e87210a5124262478907896e2416381865d12071d9c2fe4901916e17f2378c7550de123fe19d862291fb221c3b348fb85da185a47cc4b711ef21a438048f58572185a479c3d111e3199c38584cc91df169c42c48ed8ef61ca2475c62311d321c4266470f8ed61c3a473c839099923963bd870a8dbb00841a1867f0e961b72471c3d10a811a3634687730d3d229e17188a691230b8c44848e184ba0c94145468385c609141c1465b8042196c34148df866a188a46ec7330ef61bba46dc0e309f9236616a86188d63038c18d46658cca1ac2355c76b0d55235e440872891ab168c30f472f8e5e217a455c8ab0bf9234e2fb8351112523462ca8540919f0f442a248cd8b2a150a452c345114921d6131835b0629208e2fa88748ef3208c3bc48cb91021c7a464c2210051231e32f8722918b198c3b78600918714b422ac4550c3d1b6636c832291830b9c30b46c18eee1b0245fc88f0c3d1cae3bb872a917b0bc430c46958e4e1a52437c86f0c4122ee2a3861291730efc26148b78cbe1da2442c54d110922d612e83148d2f1dd434b48b386ee0c52458c7650cce1de4457c5950c3d22b630088ab9106188a454c4cd08b6187a453c2450715229613182b091471de4333874d0b7d22863b6884d0a85227e24884b6913b17d412d82d505611ab633086ac9137107c27e489985ce185244bc34b1039225632e87349127096c16782b0912309141c646c98cca1b22447c8830c0122363318708911714ec397c4b70e0f1cbc3aa8706911309f438487270d8d221e3bb8702910b0bac30c48838eca22063bd877890ff150443ec8610ec921ee3b4876b0ea121e616d861490ef199c3b2860290eb0b6c30b48738c4e21c6387886f8ed61dfa436c2e710d7192c30a48698cce1d5c2f14867893221961ea84cc90a3180c42886c090c7096c2fa82d5056521863bd873290bf0ecc29d4205865e007a0e1c20503851bce37987730dcd21760ec857090b715d42ad48598be6191431d4857887e13ea42ac5ef060e13da429c72b10a31ddc3b3484f810e021440a46d18da221363aa873890970c5409684f69093038c27b484786920c52422c6610e5d210e04082a0908305f414f483990721c2a41fc3150bd218f241ec51d1077146c01448398cce1c02410c667104120b60008163105920de2b5857103fe10fc00f467b8cf619be00b86558caa19ba41ac5910a85193e3278000906714c4210856e906314c42998008905f0004416c0170c9e1dcc336482b8c060a7c3b288298ef61b2a413c4cd104b1c2c411c6670eca17f2410c7330a81207e20f851b09e9207612e83250629206e19d862090330f5c40bc41b074d20560bf81811027000401086530eea19ea408c67b0041203e2f185ff0eae1dec3b2480d873a0e6c2b4480b85ba0302404c06f098d) (ReplayFast.packedGroup 6 0xb1c34684e70d021c5a346c1110192033409b868d0111109e0b0849304961a0434285e30e2e223436484e709ca25444db80c9084e016418f81370cb21a8a519c49312f3092c3ac47918a160ed4259405d80ba19042c787910fda1e943f987d90f6e124c125863f0bee22543e4479180ba19042c787910f321eb416486010c7e1db42fb884d12de1ef23c8c7910f3a1f9c3d7896585921264125880e8f231e443ca85fd0c7e1d9c3b687650bee21344148a490f561f0e128874a8f23092c331478f8cae1bda391c24b0592203a331c90309221d6202eca5d00ba1fb43d287f30fb21edc249824b148e1f64125850102c228cc39182b905b21e4402c866280bb297402e87d10f5a1f4c28084930bfa25e43b387650ede221c37188e511021c944a884e709ca133c311852700b6015452c405d94ba1f0c52782b905b218043b387650ede221c37188e511021c94311861f067e0cf402e824b0f1e1e7c24c8a528f1f1b043c786890fcd1e3e3c7805912c91e3e52d878e94bb20143ee87f714ae1eea527ca4f0fda1e943f987d90f6e124c1258723148f1a043bf47238496124c28081610c460cfc19e8a47058e296c340872294b7124c28085270a52115433986a3026e03b407984e7096a1c1438b4a478c46296c39187210d861b8c52389b694b7092c2948131070e0c744db88690d7d293e52787d10fa6140424985fd12f21d9c3b2876f110e1b8c47288810e4a12d427384e5099e188c293852901e600bc52cc115019e11441088a518d2e2042527ca4f14a21e543cf8a578496126452ac5fd14a71d643b34a5185921ebc3d88501092617f44bc87670eca1dbc44386e311ca220439284e70c46032c19e805c949f18043b387650ede221c37188e511021c94311861f067e0cf402e824b149e1e7c344c4990eb101763d787b10a02124c26684b50a52139c267845b01e600bc04c88110d120172527c6010ece1b0412587651102188c19e833f0ede1c94472876d0d5a058413c831d06420c7c1c38385026208a40cb8177055a01e446189d0949b126426748c38a52230c285867a8f871f0c3bf88b7149717fc524ca4905860b243d54a498f2a0afc3cb47c391fe188c3e087970f561f0c24882c90496058428086010ece1b043718279148f0bec2734a4584a20a7a521c1cb0ad92906230846b080116260ec8588947f11f423b867a947b01c4198828c947702042694a3994721e5c166878894730b141618784946f048409e4a35843e088c0a94a338f921f6447f8804946307644fd856a945f27ec2b44a2d804e119c515c5710e26076a514c46b08ce0e9a513c12b0125289623583dc944716442ac4a21824e039250fc0230b6d287623785b71437008c29245238a66097c2f8451f8a46009428f477b8b8617242b44777894a14c42f84775825602423b5c25f0be2051c1454763851a0a4c12f816e8ec3030c1f980148ebf131c08584c28ebb098425385f08e4f1444393475b87360ef43a1471d8006098438e4755803603923a5c17d0eb21514265c4cb05451d0e2b487130b191c9e27685130e26007a38ec0690e330a3c14681fb02dd1c5621083a68e2715a40f985708dc3057c29c40178dc2005a000c6e100011af637086bc8d4f1b8435340218e3a008237cc71d0df119ce3a586728cb31d2c32c46578ec6195a347c7630d1d19ae3b1866a8deb1dd43a146e58eea1bd2359c7750d651a263ba86888d031dac34046e38eee1c5236bc7770dad19de3bd867680731b8c01c469d8e4e1c62343c7270e250e5e3aa83968bc71d842f146858ebe178a340c75b0bc519fe3ae85e2872f1b941cb41198d3a046201cc687007119de342803880431a0401046738cfe008200bc677002d19c633880168cb319cc00b40018cb2000232bc65700010ad602382b4854f09941534a198b22238a4f6c2f513d9278e17a89e293870b644e149e983de27a20f1c2e711c1070e0f181c2937b10ec4de4a1782d205b40ee4a15801e0302509c41f09e9284620f856e8eb31ddc3ac4a0f883e15a2506c46f08c21772505c5d708c6177a504c77f0c45281e20f8470940b0af44214a03801e030a500c56109f51b0e3b586c28e7b1ddc39e49ff81f60e1a4fec5f30c7927ee2c18585003d27e60e883128cf319e401049d78452275c1c549f78422083c14f49f581f209ea33ac0170e3a19d24f9c49909991cde3bf83d10ed61cda4f8c5d7088a177239bc7370a8127be090838a8dd7092404082bd05461b4c26946538ca6000235cc71d0dd5195611780170caa1ae2374c7630dd108261048207053d27b62a684db0c3527ae01e80fd00ed27a60a2817293cf003c05c49e58296052418949e3801e136c06049e189b618624efc1ef062527760ec831293b70c941c349d9823603ec09e49d7826214b24eac5490c291d363bf85950ed61cdc2a147338e9a1cca0d2c1a50715274e2a6861893a3133c4e7c4990fcd27360bb897b80f20ab22c4c31b062603fc41b45878b0e00742c442b5809225ea156c2b50bd20ab24e5c3d10bfa258c26949c98682188a437c86f0e6d271e1bb836b055d21f62ff887d0a892716147828b021201d24e1c34f011e0ac24e0c4450911254e2a489528eb31d642f149bf8b5e0d7431e495f8fa21f3c3e989358926257a3b9c24b04921ef2381c9350e06258233cc7730cf1)) (q (ReplayFast.packedGroup 6 0x10e4244419b88ea0f341f240f181e20bfa044c85104f500d626984cd006a02220aec15d04fd066620c848880ab125c02a84b4826f213433f40cd91d22352018c0310f71027e33c88110d3a029420484b3076a0ebc33680530ca500c601887a7100e04dc3c98161013d029624a84970ca5027e02c824b058e0664401809f04f61b1c34a86bf11021b143568623066a0cec3e582db058e01741d687e300160294066819a875b151c45787fe813f05841638059049609f436386950d7e220436286ad063a188c19a833b0f960b6c1c28387045204c40cb89cd013d066602c82c7049619443b387650d8222040cc850304fa055c1d642778292076a09bc7a7026e0ae415d82c9100609dc3e585f5012e092c22c861709b612443f1816104fe01543ac870d0efa133426783cd0c460cfc52742778f4e04dc164880305761f2c15c82770bea092c30b84db09221f8c1d988f8826f1e9c0b08459026e26da22cc6bf049614f209bc7a7026e200c18e849108b21244179833506760e141c387cb0452208c05682ad02ee25e43548196826f18043b386c10a06025c0cc876f0e4a1d944408136841f13fc4ce4137915a0cfc19e8697026e230a105c20b041e065a1d6c8ad067e0cf446a86010ece221c33c867d102219b434e83ad0cae1a6e24b805508110eb624a83ad09651a5e34f86a10cf21a74343c4550a4d14f62488868845716fc2de822b147d0c0629981cf0ad50bee24884ce838b045430f419984960c8402d827a806300c440380d183321e9a017c6970d660714180802f01a1066640182c90bfe1d94440861f0ece1b0434d819905f60c84343450f8afa11f42de419982c221444db40ed82c214f202bc161136d00c601884e30fde201c2518056813b16543ff40578fde1e9c02b82bb058e1f2c064879280af1e9c3f781610496027431188ff066a1f2c2fa82db00be185c3c984d50fc6002c02b827d0d8a1b1c35686950332273405040578fde23fc3e585f500be1e4c16d861709aa1f8c0058623067e0cd40b08057009e143c18e89b70d8a1b0435686f101da066449e84550a3d143e1c38385026208a40cd86a90d5e1b0439289b7063e143a04ec7a70fde0584125877f0f061aac36186cf0e4a26dc13e831d06420c7c2878131013a0cd419d8427070d027602687a7026202743c984d905e6131c3b0861a8a1f14a4296842f002f005c38d850e813b092c098809d01320a843e582db071a08a40cd46a388ce26f234ec50d0a1619ba34dc2c90a07092c28144af895e14ea34cc0591112248a346c495092e193a23cc50b08f11a2e2cd86208d0f1cac0b088ed0b2a14ec21a8581002e1d22342c5ff110623fa17dc161059217fc3b387650e561b04440853905f626da33dc1610ce71cac360853b12fa09f22d0c1370a5d147e0bd81791025141609986790dcd11e623c85268a070c7c0ae8278884f0b6c3e5439590e2187a17ec2f30c3501762fa88788063147c17c805d00610bee311861f0b4215e42bd8321067e0cf433d405d80ba1fd2064c5f509b20b8430b405d8f721e9c125849900ba1d643be8623100d017e26c869880bb05841258499095a21a4342875913761c7c35f86870d3a1df42678807022e0cf430f845b0ce619e434586a300be139c29480c900b9017e12585050a0619b418f827f136e00b4163805e81db1aa439089d70335033611481310715017617d8137058e26da018c05d066a00c43ed80cd01da1e743f387af12ca1fb2076c49105fa1edc3d885fd0ece1d943b7888711ca1c9426680ed099d0bf624882fd0f3e1c8c3f942fd8496124428084270f4a21a4342871f0eca1a1c34e85290bfe194426784e7057e1a32066c335019a1e743f387af0932092c3ac86cd06a21f0415d8840819b1fd419a87b90a0212442f9824b084e1d6434289bb0d9a1c84446852708a6124425a84b300b20ecc1d787850f36136c30b82b905c2265c3cb4031819a00c2076c6e30a0212d427284b30a5203cc01683950852294c4bc879480631f443ee87ad0fa61404311803109261dfc44386e30e1e25744a884e7075e016c02a80ec819b0bf43f887e70f5e188c24c80cc8d330bcc30b42fd89220bf43fb87b108b3033431142fd89220bf43dd87950c4614043bf877d0f061c1438786e30e4a12cc4a884cd099e139429483b5075e03cc0168a5285fb045431184270f51045624880cd92f21df202ec05d019a033e2f9863e819b03343e887dd0f5a1f4c28084930062221c37184b312a2139c27283af00b60154076868711ca1e0c38f86230c3e14a408984590422294406740ed899e04543ac80cf049a195c34c40318fa21f4c24985010e1a1c843be84cd099e149c29486230c3e114c08882110cb619cc37f869b0062139c38b870512be12cc1ef83b50b2a1202018c111006203b406740cd94921eec3d787950f6214042498a47110e1b8c25984e709ca0ed41d780c9019a294c26686870f06188c17e875894a71cac22b875904ae195c37b8671081a1b862bd86e0948f1ebc24985010e1a1c843be84cf0a5223fc03c8131148e1eaa524ca490fdd293e19e86909493092c3fa8493084e1ea43ac850109261c34390877d099e14a447f807902621e5c523c5f505b60e2c15682b1042a28ce132818c884f124c125850114661c3439084cf0a4e14a408884270576) (q (ReplayFast.packedGroup 6 0x2c1e26988710c452c16171828a9607132c4b0495f92be1cea580c5f315ff191c30942fd8c960bf257ec5f30c8e017a57dc351055d2be603c8a4c95ef05140b74af589ae0fea579c4d709892bc60c382ae95df1d9447282fa92c717f44b18a4c95db0ba426b806f14052bae33c83d514752ba62d3864915cf0d2c31e4ae5871e0eda35ec6ed0d7a08ba571c4df07f52b86001814b0286271256fc249054504fe09f8538922f0d4448b4add8aea253a56dc5a50c4208342a14ad98b1e25ba56bc155129d1ae635c86ba940b09245024ad580be23040394ad3876a23f2568c25b0e412b3e2808528959b050c0b7486f90de150a565c77f0e1e0bea564c623022e133a519c2b114660ab2563c49111f92b1625485f09153239444088a8909312ac4244ac3884213d2560c3a307b92afe15b81a905612af62b9891e90a717f4429853a95770ddc0d84ab981c60c62482c90509692ade2f685e505ae0ac255ac06309c12ace24889929563165432f88d0955f21343c088ae955b0e741e24aab81c613ea2bbc47f076616f42bb853695530e741e04aa7873a29fa09bc251026d2a9617780c08187030c060803b01292a8e03784c4954310043cb8402953f0d1454f80fd10392a7e167828c953b17d42a482df0c292a6e2ba855889971784265431f901a0c7a534ca6905652a660ec856e95270a3c145810915252a5e12e828b152b0cac196801e952707fc00f4a9184d22a3e1358008951b17a418a831b021a07c400f4a8b90c2239441084cd09a6168c24d8879893a21e2544c44b021a007a543c0fb01cd2a162ff8853126520b6251882d123101160228774950709244dd4a5b8bde179c52d4a81821201ca53fc449078129f626b807294f71d9c53cc72b0a6d29de26b80ba94eb03fc0724a7383de076a538c3b311f929be081838894db041c09e4733876a0ebc399420b82f6082c2a1482f80fe133a0afc15f02b220ba535c2d7055929a611082b094cf152430d4a6582460242531c07f05f5298630e822a94bf088c31e4a5d870e0e0c2e8864c94b70abc159834f012129661ee83fc94a70d6c31e490d8bee2432528c6470c29293e27a8a4988de15a2523c5b10a36190a515c1130c4527d632185c30c7d0886110818c9257192449549d792021d424e6c255092e1d624dbc08105f526c61ae8312933f075c18d499d83ae0d7418d498b82fa0f4437546db8c96151c30d465989461322273c62309ce0cd4062831486470c8c32c86da92fb0f4c4b2c84f05f5102e1c8840a92bf1b5415149578bce18ea4a6c3d50a81251628e84f4925b05f41618925914217fa47cc325062522562c8889491ef0864123433f867e188a104c2090b8123c62c7862491d308e411348c583120d3415648c383ae15aa456c499101d2236164888c895f09f42578758911b05844a64889892201644ab8960910723dc492487b869626c243cc54500fe147a428c3b5075e20ba41cc49112c220e44914845826214a2416c46709f520ae0b185388fef01bc14647d3803600642c547b789a226842a247b587a60f5440947b18e6a15123cfc4d10f3b1d64386479787320f723c2c31503e20c6a3a7c5bd10f617fa2bbc72b0e9d14ae29585768ec30d6c189473988520eda399c15b10591c8e12687588e430b54157471f8e6616fa38dc2e511c11c5e150820d05451bfe51e82048daf17b451546c789322472362c24307111b0e24984e68113013404446b38486176a350c49111891a5624888f08b430fa41cc83c08aef05844c5453d9266235c4a1452b908a19fa076c3b50afa03b2283c5070965140e02c84b6884f099434a422b84561ee21e7c9850f690f2e0bc854286430e6c18fc43b078109fe27b8617099108b6392852a8457005c403415d89222472018c4cd00620f820abc24b10d103461e580d0822b1aec11785c081e3168c1e7873911a9034624d84cc8063239437740178f4e034401880170fde0454362402f8922133200bc0f10efe005c125802f0fe903c606886c50061027616384590a0619ba017c4990d01005e0688031005e055c3bf877d0f021e0c39689690ea61c9432587ff0dae138c256824b013a05740b0822b0fc611fc4ad85bd002e0c84078422b895a0f7c4cf850f119a1d6429d838f02f20edc373849d0c9d055e359862080af288427d402f81a200c419f833d0d8a1dfc3c087830e5a1b0c3a98725005e192c3ff859502c20b1c3c984d90946092c02b832104fe013426383a90a75015e0ae82c70f26136402b815682bb08b42bf85be82af0b1c2d086a10a1e19ba02bc4a309c612b427f86ff098a0134125831f02b900be01880d10d8a1e0c39287810ea61df436b877f0d860cec32584270ffe0cf419f833509c612b436385950a7a00bc1908056805f140c1258a3f0b4208ac2e0852b0d4208a4098866f070615dc18e827b136e055c017453d8a0614f437fc01704551b1e281833d067e12b422c8a3f0b2a08ac00b85268d8b187c359c64b01391a5e34b84f48d5f143402d89508d5712ac13385f081eb11fc4ad80f50a59005e21b80168d53099429985f08857139c21584e88d3f166c3fd4697824e13ea2d0ca3f0b4110be296842f0a511a560c582ae8c2f03f401e80728a7b092c19089f488eb17fc3b2882912891166125832112590f3619f833d10210eb60be882a85ff) (ReplayFast.packedGroup 6 0x89401389770bb618c42924b71895212ac004475587860f1c002875492ef0fb422083c68e532fcc4bb872917ea2dc25fcc16b04012fde2a385db08820f025f9c9770e522fd45f9802896ab1f8c3fd87ff0f261f2c0408b5497eb04b4092891897e72fcc29987a497e7008c39484a3000e000c5da80e517da006c5f8cbe307812fa60e981528f770d741af80288e532fc44bb83a912361eec3944a61900e188c3bf872d17c120163fd85750ffd1eee0968b708e532a64134833509f213d4070830f0bd600a4464835d02a60554403853b0e522fa43fd47a5844a08742b543ad875a188c3bf88b714961e9453087d8875b1ea440287bb05921ea440283ad0f992fc64bb8007078a246c5e3801b0006039427c8b4b0a492f9e4298802978f04b409284f892ef2f1c4bb8be707de00942518003105a2fb42624bef84ca2f7c038816b003d2fb607e80e497d708ac3ed4be991021a2a5f3c025178e25dc00380030782006c072882c97cb233c3f24a0984561eb43ee8b3b14112f8e1f784c497c31ffc49987fa831f17c40a985f7031d2f7e1028bdb859e0a2a5e7c4910fa125de5e38025000e000c1d483c512360f0c00d801d01ca2f6c4bb854709f211bc5ac8bc492ef2f1c012891b0006001c1e2801b01ca2f6c00e8bcf09f211bc5ac897697b7146c27c4bcf92360cd45e18bd8978f2f1c003833507522f6c2a383c108762f0c5ef8155100e28265e78a0897bf152417c8bdd868a078c0f34bdb866a0d2c5ecc80717af22ac4014bd586de0db42ed4bd385ca1fda5e7c72d0a752f0e28d85ad17852f2642988048e370a4438d8074978f09a45e48bc7094620b418280db061e0d2c17c800307522f4c2338a99155e0fbc1f9854d077e13145e7801e96e70bac5b94aaf8fc62abc3ff4bd384d22f245e384a3105a0c1406d830f05f2001c00183a909ea10441e0801f07de0fcc2a684c5179f2f3c0a3816b0be217d40f3c7a70f961ee412481e697a305f44374bcf804a08041b68371068a078c0618072955f201c3fd8aaf143120064008b750ff12f360c781529797201c5ba87fa92ef1ffc403880312ee1fea5e4cbc7105a0c1406d830f0a9e0efc00f855102ce08fc1004bc786960ea448d8a99178b1ffc403853d0ff52f0e27a84a3078a0f0c22083e908e12f062258568977f007c20c8a2e96332a5458c4bbd8252048c18d4bbb8246010404a4bb9803600741994ac389522b0a19bc337067220425dbc17b0b3e150a366c70d0d9a2c0a5dac4a3105a26f427d4089811213225d9c3b907fa10e41d34b7f803e08145bf4bb1804600942da4baf8bda0a3a5d6c16d052503ce07989909757246c1fe4ba9802606c25d3c189056d2e960ad864e97470d845d0c36300511d7e263875f00e52e7e11c81b0973b0d1418a4b9b84862e6651b8388972f085c2ed4b9588de04b411280289727118c1fd4b91869e2e3e1a68028971b10845ae4b8b866204f25c4c5af0b5a00a25c3c25b05a22ca25c2c1f5048d22261ad8642864720e44b888890a1a142c0b18322970712444dd4b8185b222925bfc06b05192df62e885c90401081619882048813124c280840896f32de427b4b7b894624645bcc4f501b6106400f4b778a9a135416f861883bf07c40ef4b758b36197c4a04b7382d20a2a0eac1d500512dc61a3802896df0ca4193801e96db0d2c1894b6b868a0aba5b4c1cd06252d9e2d485ab005109f60318af284f314043f940f784f209f429d80f7086a19c20f5c1630a7207ac13c4b658a26144400f4b638bde1294253828f0e6305a4004417383f605ca36cc1fd05211b2637f87f68ccb07fc0fe829288b701ac1728762853f040459a420b86ba0c4c10f864283cf0aec0be81610a761ca439888611052199436485430a8a0a7c151820b032e09e413e845b022e079c07b86790db12d860028003078a00740b94b5f8a2213ea5aec56f0ad2087c0ed4b598ad22d642b646358bca18d42b44b5b8b4e28bc2b6863d16b314cc5abc21d03b526be2f989ae94cf0bc43258a6696ab0f4450c841d9342134a029c007083a077201cc66f0ca6014c063803896a709a40044b51800a024259ac12316692c6606d83188f1f152c58c447b858a1eaa0e0c1c10f1d0f8623d83b107c12d3e2d6863a969b0d545a5c35300512d26094804a968f0bd450142ff88ba0bfa5a2c1fb06252d0e16d82ae9683124416d82f305e21eac3c3879502fa25844d08542967f1eb412887aa967b10f42114b3b82c21e6259cc4fd09ea04040724b378032146259ac04101c92cce0e9831296632cb427e84f502022cbe2218518965b117421c848a9657246c27e84f50202111c28c4b2983120aba2f1c4911376178c1ea83d30daa265a593c36116452c962d8863a964716cc31e403189220f441d9847f00612c8611285b4963f0f7458ec3ff080211041e24b1b801e06e258cc00f036d2c5e111802894c3064c530401784de005a444c249111118762bd882a8a2f03f400f45158a2a006c28b40178c3a005a444c2bd11111d6e1ce875a945b11bc5164a998a662a62462c2d711891ce61c887388ec3098c3b04277843609da539c14514e52c561ff845f080529960208a649627018c0254b1185f61fba587c5f70be12c361e9854095f70b3c57d4a4586762912585c88712b9275e4eb85bc961317dc131835b055d)))) (q (q (ReplayFast.packedGroup 6 0x802182c4a909fa0c3c18282010ba62df23d2c39d073612a42b787a5101a0c3c27e812d186120ee1ae883a861b13f418685f0972f07442b74b7d96fa08045cb85c508e200a2606c35d06be00a428d85ad08e10c2e1858c0c9893152c1e04c09825a3022623c0e3001131161348170988317b42998c38987f1ee43e58a050f25281e28d85b1140d18c612e8630986f1e940e8856b0ade107c2db4c1f825200a2185c34b04410c0e18583030401262e11587bd0f321eb43e7898b0f15306e276856908de16da607c5f9178d2fd62f9864711812f7e4d38bd5913600a25c7c4a9171d2f1e2f88523172b0984004498f8bee263a5c7c0050842303a50cc5fd0eda21342d0495d89221fba45bc705116e2572508c10b021a0a4244ac02518350b461688c108b431fec3f18a190ffd0eb612d8bde86cb054c00440178fa21fc400b87ae85a7094444a42a585a63042110c31f172a088409684ed183e0a94618880c854b2e5418f822109da307c09683ad16ca284426084ef09d6111c1e083f30b4214941b2800908de30cc2b6804b14e607b415282a9183206c45f545a1825a20ea1d6c447122a2ab40038a2d005108865ca831f088e16841d48bc707de0fcc1f68bf50946144c2608b65077631141d68221171e15345ea8025004604a40928c2f06020024025826117d52f565b284a306ca08943d283010bca3104179805f06e6030a5c7cbd70eca22043ed87cb114323fc403422197aa22842a685f5171e08946178a11083e30cc16d822109fa2cd41594b8f940e2e3a5eac0250046311c2db8300914319345ea858f044a00a420f855109fa08fc16b8b35017e27641c681fb036205dc4508bd78bfa200a508c1cf005214cc5084bd5866a281c1808c371192085c3d28c1f001217b4278855100960a940d8815517ae2f221d6cb6509460cd42a3854b189217e45ea85ab06ca049427e8563187e0eb25eacb6506022f54004871d189b08ac3ec8b3b10a531066208364989331242d585a9069e00a2625c25b141131265038301171e311e09481250012099c0254c45863e2e545e383ed088e16841aa8353188730dc2d8802898831e9460f8009012617b4278804a987f1d7429180089873012c0044c37940e00a261ac6490d6511d63ed87cb100611d43d34bc7888e30d41e34b95863e2f1c26084bb16ca2e5461b812d18721494013846108de0d9461582db10460dac55783bb0a9a30cc1468bea987b08141464b97844a2e5a61bcb95063e2f1c5b284c1088e30e461b83bb0a9a2fac17382050e3a30ee149816b001130e65ca8c0c986f0c7c2238bc7186b128c19083c1000a303a615c64b0d65306e0138364972b2e545e384a3063e306c002839b181d306e5e384a318120c7c5b28513088e0ea41e083ed06a6306c61585f30c8e18ec23484fd056a0392619c26504ce0022615cbfd0c9216b43594c1b981200a2607c72909f930260128125137a13f24aec5fd12ba1fb25e3c31f088e0f1c48a891b066a0ea45e38c0897eb246c48a80050e5212a427e4ac78fde2b1c4014bc7800a1ca425484fd172b04b46074729820204940724631952a0a4218fcbc717ea0c7c6198c35183618c43948c2b06422e5461647378e6e189a61ac347063d30ce18f86310e5230a65618c23909200225e3c31f0c621ca448d8bc71556308c6148c2d186311bc0144c2f8a8e16da616c5690ada17ac18784fa985308944068008984713d427c85eb061e15ba509c4ab142600a2610c125001212ac27b431f98461ca43188c2117ea128c6128c29000a00a4416846f17da2f8c18f4c298e5218c46108bf5094630a4615c3bb001130a619084fb01ca006c00c8aa916b9309e40f802896b31acc00f431f863e2d641e04c25894613d427b832117da2f8a611c7290c6230845fa84a3004e089460f831f07de13145f6891906a61492610c91b178e307c0148b7109ea28b42378aad16b300745ac4c1f844a290c5ac4c1d92d61a2a3b1c8490ec613d260dc02908ce2aae2558aaa983308144bfc26112fd1bfe12d82cf0dfe0a2a60bc7fb0f9626ac3d343ad875a08ac3b987ac97b32f7c167843b18222fb427c4755840a0a42318c729066a18c42518bf50eaa2ed407180db061a1d8c27a834b17b22f76292800908de11841dd83bd073a007c60286b3155d1d8e1cd80088eab18c45ee87550ec5304e01385248ec71d8c1f78aae9823096c1474b3b96761eb2504c2cf0e311d565ee863117ea1d541b280270a4a30423b1cbf50946304a3aacbdd0c622fd419a83a90eaa305c25f852508de11845ea8bd90a92192c2ed824306ce1d8c5044c1797b230563258822982713145f68bb4982318c42518027137a13d25eec631176a04945ee8c0f8a362d2a601c2e905192fc61f6844109112f763188755976a04945f684a309ea10ec1cd8bf08c6318c439483350752300c3aa8a60934b17d44d247558e521d543188c0f05f20ea42a38549078e00740b78bdc981f300c606c33517b1300e48d8bc71805302e0be8834980f201c311877f116e17fc4014c058c0e17c23aac7290c62246c5e3833507523014603875518132f642a38bc4980f246c5b884fa980b246c601c0291803146c5b884f48c63246c3948b7109ea18c41a98bff87522f125f6c03d17d92ff64018bfb8bfa2fce3b389778e562f82318c023042e) (q (ReplayFast.packedGroup 6 0x227c5ae8a1f004a29cc25584a30bde123c2a885b71006147427c811b024602ec03b807505c6030205dc5fd0ece221c05d8b950fde1ee42818792972b0b8c1474a1f81ca075423784f8913f15a410f856e8faf0afc165878880870c340218a1e8b8716543e388ff0fad0fa60e58b9500110dfe48a83c51236006c00e84fb0d2e28840018a1d1791053e2b6802703b5010e5fc85c3061a153c1f480430a3a0fb450383f3029e200c1bf85ed113e2d9455dc12f0051227e1868bf90b86153c1f7804307d20fb450383f3029e200c1df851d098a227c55d437f861a2fe42e1854f07e6010c1f483ed140e053c28e837f16ca2f1e276802916c316cc521437f861a2fe42e1854f07de0fa41f68a07008614741f9814f077e0dfc2628abb809a2aec00f8b6112052e560c2815296c3088436080290b6608cc0e58227034206241008773063a1f2c3dc82bf04f52aee03380290b662a9662d800886ff227c260837f16c9227e262806900e2007c01485b31889053e28e83a9122a0f1448d801b003a13ec61a8a21134e00a42d9856d04ee084c40185fd0ece221c0a78b6103620bbc3f787b9113e1e4a0a7c2e3029e0a3a021c30d0086287a51dc25f1729287e40187578ffe2614403456582ce054a0d2c2ef017d052e27a841f098a309450f8c4e80870c345fc85c30a9e2cac1df83ed07d20fcc11083a9034a144c2608b651006010c2f285e90bee04bc621810f0296163c1bf87cb0f721d5c15f88530eda24940aa815b109a05dc0c085410f6a00ac00481cf02a50dfe0b687548297043c401856b0602315c0f881ef03da0644004804b052206c4015807901161dcc15c85ff10a61d9441488e50f961ee43c9871702b61ed451d412f8b66072c2b54043940e190c2d980430a66158c27e802901be0022021c63f047e190c2d988030be2052c5ef80091866010c0238191025e0dfc0d8814f82aa214a0a5c23f029e059c0a58abb040106965fc84f709ea170c186854f07de2cac1df83f3044213146128c4f0a2e00f408d85650ac600240b38aa50bd218a40a981a903492a96091811b178e2a9430b4c078c861f2427a4bf9861a235a504c16d0515244e11c838491af20141d487d9923e200a3e4c46913791ef60f882908b870c342a8439987322ed4262851d17d90c3618682210752170c2f585ef094612ac1e283c3123600742a585690ade1dec5ae85a70b8a16a40a281d5189a201c3de838b027227123dec58f05720b3c3e487d90f32314c3de47c98b1e22fc3e487ed04a2301a2e1c30d04420ea46188bf9088e24542608b651892090c62682051826235c2e1838912260e1408d8c41059e303a46bcc4d060200241308c191412055446b4c13888e081448a8b650486312418682211826170c1c4838505ca29b2609c447040a24545b284c10602304c20f84f118aa15ac2f68a0917a6024c61c4c55839600a2609ca430ada1b5c539875497f330c418683a918261a5c20c891b064231241f78c550b8a159462684c500e201a4102801f17f2002262ac30d18261a5c19083ef0832312448d8c3107521314626807100d23152609cc31061a3164624854b0036007421d87f909f628840018b671793304c2b648d79792214c3ec87c90a76235c47f4c59861a2d9c186855507de30c462c8c25098a30d420f852498b714cc0ea856a98b30f1448d801d09ea15a42b685331827304c0ed4c5781aa037c62acc45003d314e0be892498a3007c0338008986b13d45ee84fa98630c342d38c31088e24545b283c107da30d2618c30d0b4e088440f8c3107da192432085db0a3a08f40144c4f89ee145c01e8c458602002261bcbed052130c618685a706420f042b4801b003a17943248b5a967f24743f147738ee62cfa617c2af0012062c0144c0d86761f02603c33b0bc52f760938bec966b1f8c41d8736957f20ec603430d861a2986530880694ef201c4018a77147217fa53bc7651102206a530c80311b717f43b2888110b31a7c30f483b8fb60cec3e5481b8fb61fec3e5859b10351fe619083c1088e13d22e8cb35157d0c36110830d0bce27d441e85af0c9218f218fc1610f710c3618683ed063e088432485d1107a16bc3d2c23d0bb51746324854b07e62cac4fa8641077e17a42d785ad0b8a0e644de84c109fa2eec2e8802902360e2c53b82f68ba308145e989d907110e6627a8c25004a26f218fc2210bee27d428e851b063e14d40a88029029a16bc31e85d1044d0c7e2fb8c330be10c3619083c10786155400d8441088e2d7c5e1894509ea039401485af0476176c185c62b05690c0e2ca859b0ff1088611088db0f4a12a4604839d07360c2c53083bb06060c34557430384420c2c46d831f14c22d9426080070a920c9c1818c3102e20c16173828c86070c7c5308b6504420c2c46d84a90f4a30241cd83991076090c2898007000a0c0c5ee830490770d74606883b10b2118c0144a618442236c3d284a918120e741cd830b063e111c1d483c70a8e1534254830d134a201c4bb8735182d0c36254883b0be60c3246dca61063e111c1858b7d04420be41d483c50782128c5b2854d03a20d2c61b85ed0a66236c20f84f106322a540f3835986b20d5c01448db8ada0894617846f11b60022530c31f088e0c2c5be822107520d2c19a8a60986309746224b7d8a8e0f0210bc21d042e) (ReplayFast.packedGroup 6 0xc1c34b8aab042a0bb411089df02ea146c0148937028e05341ba82f9075225141e183ef0a9a191c41181e6928b17cc1d4894507de15342628a8113b702a40f349458aa62bf411c82f117510dd62f98645137d05d61b283a9178a0d94110804305da052c10a843b13be1a8c27d8309060e1a5c17c83a90a922df400e81750c961494013846f17ee0dd439885e5029a0abc0f34731934a2f3221dc365042a052c02182ed044210ec3b1894304d22da221dc6a315561a5c21d851b001209a4599802888770ea45e286a305f20ea42a4894504d20c4c0a889a503cd0d960a5804308761cc442484f509ee2de442a80e103f6107c004853306c91cc621d82211436010a21dc0430442277461182210086277451a8944842b08540a580430442276c398843b0442010c10a89db0e62251410a82210086276c3988a3494371cc40a5843a8e632a6427984be887710ec4a285678bda13cc2b3443b943610ec39849dd84d2277251ac4f3151e0c52398ca8f143613cc3984a1b89f60c242b744bf84d212fa398c31b03a21cc24edc2150296010c1108b7903a20c9c548831287db0614113421587da08544ed854b0e35276e17689da87db2ffc10aca1b0296010c1108bf901c2235c10a854b06422f0c01485af03a6061411d8226842b235c50d855507da085441e87a58b5e19243d24215808609a40a58221180e250c2f281cd168a085250dc04302961d8c4efc6a3128b2aac00442158086052c13485f1128a277c28d862b17e208524efc26909ea250c4de81cd004e063a4a1c4f509ee10ec06d801e91470c7c429487f9286164c451414b8086128c255891b0296128c43f89df0786151c5ff49df90fe128c1e1854d0a8e0f1400e82ed044205d425585ef0bce17ac004864713bd23763e688dd0b41277e31f89fd0a3628d42da41a18342089a43fc87f09460bb41e1854b13b70ea45f3831f863e1e9a43fc4a3123612ac021814b11ad1cc6194801e897f076418d42ed8086088412e82ed097e111c2608b65152a277c31844bf85da128c021825d0e6221fc1f784bf0c221824190828f0be22aac0a3800890ff0bb425184c500d20024398804305da128c5518221098a21fc3fc8071146e276c0a381e293b709742f88c050c16276a43fc06900e2097450d473180860bb443f83ef097e0c845558730972b09741928bd28e6309742aa8731172a155243fc04305da128c1108aa3098a01c4034887f08762d7c4ec83bf0aaa2f64192868290ff097443f4be5839a00225ecc25d0a9e286e1df887f80122a545b4801e85db2454176471b9006201c3fd887f0fc50bb6021822112362aac1e2801b0e360024192825d06260514176471b80860f0c110891b17b2152c55583c5003a006c50d871a842b00a447d8a35042a176a5ecc3c50036010c48d8aab0aa22f6400448e9830a23a25ecc16915561c6a50dc25d02de051447c48fb97d200a238dc25d064a1c6a2dbc5a7177d052e54c8008818315a444f85b68087010c06084a30d9a052c2a38b7d0642006c00e84470f52182427a84fb0d2e28842928003056a009c2d488fa829f009c50d414b80860304366814b06420f0400d801d088e128c3d4860909ea13ec34b8a1d14421494001814f056923ee0ed856c8f53128c61a84c482971b34021854d17d603041df80430a9a0b9c102871d0296130461d8b6486ff17a430588fb03f60a320a5c3ef0182128c26286eb01820efc1f784a3098a01c400f80690d9a052c0048a1d060103063668043078615345f58043078615342a383f307de0f1400d891b122a1b3411080c10bca17ac27a84fb06fe0ad451040c18752007400d891b17b20b9c4038be501820a2c0b781450ade2f12060c7a905ce304c44f856f0bce12ac53980c113892f6648d83a9113a17d412d872118862b345ec8a1d0ad22f1247dc5e90c160a3a460c79512de1eaa375c4a3186a2ed44de802517d9030617388fb06fa030c62180c08d9b088402188c1094631541f7854d135e2bf415c82e705b61dcc3d387b90f961e4c0b0817d0dd619cc3664c55894617cc19083c10ff2006c2238b5f0a3a146c61a8a210052131415a85b30c1a18f2629c63d189f147428d85af0051310612d82d5182217c40a38718982f16cc01448c18442010c2f983c50786006c00e83ef0a8e153432388c10c7e18f45dc851d11ee0e141c482f302790bb6148828b05da01d25f2c5ef09f61a5c4d3499b91c61f8a40dc6490d6619042308bf08f9b1ffc4cd87e28f53305c4b5881a8cff1f743d487cd188209440be8be50cfd21fe2fe83d10b3621fa054c2af01520ada27cc4f901ca12ac27a4c45840a2c12020c04100112f964268be4988704ac09184f8988312443f845c38b86187a0d7ca5d035e0e22527c41f149d30c611a820086cb07541b24a49883e29220fbc1f70665304e2b48c0f943a13d21b2c56b162e0d92156cb1705592fe627b84fb0a3626f25efc0d5003d251628e8025044227d42f3894509ee10ec4de85a718ad2f2601480d9025e007a577c5a70c8127fe07f89fe937709444dd4a6f821229ba50fcaef0bf9019603287548c67036400445038c6613d2186c38507120bbc4ec40f9937a1f2428d86408177241c07c88fc80ef00ec0044043861a0ea45fc80430bd6128c2558915078a0f0c48d801b003a0fbc1f985690ade))) (q (ReplayFast.packedGroup 6 0x23940194a77807a0a42530c9fb16b100ce0198622949f2a5412e8945862a0c4c06d8944949307842c047158a621c5251ac17b143716942a149df8fde0ed456389db886e14da4d6c20504b60d1454f8313128b074400f49378832113236fc3a912e6010a1a1c1ef15ed00ce17d894b0922045c01984cd053200843da86df04ae0d0a376c6ed076d1f562cd87d491ef01a432c480989ae202246ec08d0011202625188089003128c0388800809f013c28f480d96de230a2b0cb6f11ba15842108319101a2d4a46ecaab09f617bc254831903b200220f9c32703e60c4a461c263173922de5b28918916b16bc11e82269037146c5a7481987a21f8a406c26b157103062548421074e15a423680c090032d9426447c7895213dc27a80db082a007a3d1c7fb13061ffa3bdc0e310921e1418a84fd16ca043421e85188d9b128c5b284c914fa130a362c81900111ade2d588c28c23107c2d485688b8b130c264806f09c111863c28b64846319e435b8230878f106c01443c5803a2cda1cdc8b5063208740ee437f85ce1c620a7c4a90052038427e405782aa14ea021c04300ae111c1e284a9029e2caa176c10109f90886362801e8087053c11082ed0086191c067414b82da0a3a021c14f00ae0dfc28984a30296010c002839b073a0eec27e80e5004a0304557414b80ae0dfc11083a9178a2d940a581d110650dfe176814f00ae111c5be80050a8e0c845b285130946088427e837f078e0394012802317e216e461543c78c96090c5b78389070a0bcc4ec437f85da151c19084a3029e13f402b844715522df45b28221101a20cc44f85a90b8a07c4014811b07850bb602b844704420ea4176854f0776010c5fe8b65078e1182176c37f00ae2d9411082ed0776206c2c788030c1f17f42bbc76d09d721344cd446196ca07445cb84f103410dfe02b822107520dfc2a783bb0086052c5fe441d830a15920a5cb6502960f1e2f68533188e1e120a5cb9709e2052a1bfc05716ca128c0a7822105da0e6c1ce83bb09fa155438d824310661dec0f8830c85db015c5b2844704420ea402182ed18922dbc1bf83150626038c5f2437f85f2098c0f341758f461f1c0be880082e3238c1e8841c829f053c110817102ea015c223837f0a320064083810d0aee0f1a1bfc175029e015c5b284bb02e2147428d82210be613bc275844706fe1b340028007073a0eec2f8855308c20bac4d7446184da0b7c4d7437f873200a20a7c17500ae111c0a7837f155a306c5ff43c38712183c1c1437f80ae2d941bf83bb02ea28741e18aae86ff015c277822106fd0f0e02b84ed101a15b40e8804286ff052c021417582e208840ba864508c105d602b8171088e151c1e38b650982144c25d854909de08840ba8beb06fe26b20baca8d0c962dbc02f8b9a82e3015c0b884ff07522b1a0b8c171077605d42a74399839206865b7831682eb05d428d883d17e21e920bac17107761c6c0b8839d00ae13b41d4880d1492227c2c7802902ea147427f88070c3e22dc3bf417582e2015c276839d113e2924014851d018205c402b84ed073a227c524802910662d940f681f1024208843bd838882e3015c1108043088e0f142778b650297052c5478784829709a40e6831a80af052c254839b00ae13d207dc7db0fc61f2c3f783d104a22e0a02bc05702960e6c1ce8175034212a4002822102e20f0c5fc851d144229d400c80fb073215de2a685f30c8e0e2447b863c87332fe4510801b078e0e6430686110aed0d9640283650ffd235e2fa8ad090ab05b4622417182960e6c25484fb01b61a5c02b839d02ea068411083a90786146c32380290e6205c42a688dc82e3001c0b843c382960e6c02b839d02ea2ffa1b2c7fb0fc60d943f7417182e20f0c1dc85528e63097419282e70b270c4c109838487872dbc1e1801e88c317cc629405782960e6c23081a10952001411085470c96164c1e3801b00ad164e3d4861109f615de4ff8a2088c306842a3814b0736118425486970aee152400383c7003a05bc11083a903c60be42928027031a079c13185f5168511860a581a109520e6c34b857709f6036c1de801f08c218342928243042911860a5839b095213ec06d83bd034200141108461098915de28d83750051118600f864b16de090c56a860b070910ee5378ad48343052c1cd84a9034213d20d7ca75186d06860a5839d073605d446b81a10a362fc40a584a907361a5c3d280288343052c1cd84a909f6068434b82210876001451080fb14ea154432681ae88770ea4110814b034212a41cd8697073a05d427d800514ea288407d8a5d0876152c62682cf05ca29da21dc555048a0e0c15c82d7157e201a0d4c239070606a411343658b2615da0d0c14b07360e740ba88d7029612a41cd84fb01b60d9434b851b00522fc411081a0860f020456f41a1873a0ea40d08be702aa0c1c1dc88030fde17f4248876511ca2cfa183c5af003e072411b85db060e08020d0c5af073a0eec1de8555003e08cc2ed81a1060f18ac18385f087870724618436582960e6c1ce817514c106860e481a104010856230846f0bb505d62548697149e227c014414b842a052c02182f905da08841d48365087605d442484f509ee1d8c4a18855137a0c240fd80270ff2246c1f7854d098a1cc454085e5029a276a0bac0430876052c1b286a309f6) (q (ReplayFast.packedGroup 6 0x169c32485cf0206128c02183c105d2207c0cc802907eb1e941fa84c2833300cc32485a70aaa066412285da8863128c27b8bed09910ba601986490782169c2e7851316ca29840cc8485178e173c5a58640820700cc2d381030a960ba432482450bb60f040ccc1990a3612221e0c01b003a174a0ccc5a70c7619042f286350c220662174c1030a9600cc2d38649048a0d2c57485db0c82179428d81990ad1040e03280330aaa01c42d386490b9e040c48586490ba61d142d385cf0cd217942f385e90bee15ac5258b5703b618cc3b2823d00122394537804b00f22c42081c5a70c92173c359848502062d2c31e41038bca2aea038c0330b4e0d2c57480710bca17a42b485b708320ca44a240718066169c0e8856b0ada107c3dd85e50ace27d2032c0330b4e019425181030b9227ec2c285830a2601c423a89df086213145538321078215542b884fb000e2d5c07f863d05d21382081c03300ca169c021810308ea19242e786fd16ca24dc2e946fd85c611d40b6832f11220a4c037813c88eb006440041038086019401985a70aaa26b44048103003219242e7820504861acc09e848516960e22081c9df003d019601985a700ca17242e689fb0b0a160c2e7833108ea0b8c448838502060d4c281881b0051140e2f4828c88eb140c2d385cf08ea1bf4566816f028e2bdc2b8841f00520d4c45a46fd8b9e1bf4485c63d10362d2a37ec5e70bd21d5407e8a6f0c6e13da23ac331020e0e341c4893f057211d2281c34b149d0ba62f4806b1805019601985a7121619242e7866900ca152c12285db05d2006c2448b71103d0ba62d386490b9e140c2e9832f05d204f444845d38b6e24c400f45cf86aa147432040658066010c48585550dfa08142e989550022140c00c87450b4e05bc500856b16ae173c00485e900c928062f28a3892ab0064172806b027628422e9c0431216155437e82050066140c32485a714c2174c2428a0112aa28e238ac4a90e29255600f82050b4e17942f4856b025e07bc4aa80750ea928e6324892b0c7a28e423ac33508e92806172838d070a04e45a5450386962ba452785e50bce106428145cf806627d431e8a250b9e2b8a174c5a7060205b417486110ad615a409781f10842255400442e985d214c45d7895980c200224aac4ab14ee00a428e84f6926f010c2d385b7003e179420c8937185a173c31e490b8066169c1e2864912aa256408681071122242c2b5856909da19045008b56942319244488293070e05bc500c3550cd125661e285b7126214624aac34b0c8213bc40e49318bca10645ad490b8bda14cc0b78a108e8f01b43a34207909a1d4c2cc8543040e16fa399c4590cd91be661a86588d771be435d45398a721ccc29b48b1965a122c23185688ef3135c261474789462bca3a0c84f0de910c606d8a0108611c6e208841507b900ce0198806822b1c4c2b04021804228fc08a4033900617f401988b10ffd1896312833502ee01e414e8a6b0f9506160c28b9e8deb0afc49840338066201a33ac4d71545087610e8314895f0724189443796de0d1c1c443e78e561b0425743a785c605b40d840bb8ed209ac2f840338066152c38d80bb10050c261328af081771de405d8959006617f43b6884d0c460cd441d83d11396151403c817714d502ee3bc80bb006617f43b3876d0e56213436f83a70c3e188c2c783350b120024071826b0f0a2d9418443a7894610841d380db0a2613ea184c4a30a960914184890b09c20bbc5b7838301661962184c58308322d7c226856d0612173c18641e984c60d140b1cb6f128902ee401803303d2155c2a581930b761f8c3f786750f720ecc4aa816302b60f9c21b85810e821d1c34680ba88f309d425b41e98aae00cc2a585bb14ba1f8c3f786750fb603c44aa85fd03d21d943b788810e4a188c1e686f508f2160252ec03312b21fbc12e895502aa0c9458249598066152c3f149218b0a2972485c4a3098519d648589208cd314cc3088669005102ee05d86748e8b001c2988b8c8cd316ac62d43a78a6210841d38959145d0f9e3f187ef0f720ecc4aa85fd11fa056c3b3876d092e125432b868d110e29e437887450cd212e42c0805907cd2a6629884210e2529de1308a7692431f8c49087ee9523106454c477b84d61dec5a48028951f036c27e443184ba2c6400f43e7801a10c41f34a5d865609040e8816d040100ce0198802949300a40708785116d162629982690b112536135877a8dff168c4a6456196ca2dea019c55511b600cc4d686ff0b0a27ec2aa89df04562d942b985610f5a22343cc456181b615824efcb65094620040388be28dff16ec2aa88db006626b437f85fd0eca220430f86230b1e0cd45f589ad16de25144ee85ed04d615a421080088dff17f410285570ece1d943b7872b11021c9446a8623066a293c3ed883b079a096c16786ff0dea297451e81550262007c29c842f149126b62c18419090e0efc288844c88a7114c2a046fd8832121c22640338f4e1fbc2fe8033059a0b2416188db0eca220430f86230b1e0cd437e801b003a2efc2f285330a621f2c3dc87930012023444946fd80660b2416182b911b615542dd87651102188c19a88d50eda213451a876f0e4a1d9c39583df0f961ee44d682050fb629744ef833f026219e429684818dfa1202019c5ff117e1d942d185a51102) (ReplayFast.packedGroup 6 0xe40328551032600cc3ff80210fde17f43b3876d0eca1cac39e8753109a23940d5858f0a1e150c2a0813f037a1f2c1ea897c827f21342c785430ffe138c22785b1100a1fec5f083f3040e04fc2ac82950306155420541ab8bfa1d941fb864080431f6c03287ff007215440c9854f006606ac2c781b1037a1f2c2fe8251095a0f7c3b3876d0eca1cac3a9884d10521b7c28785430a820f541e9884f0302008419c89970dea0b143dc88090f25008601086790afe1b9c1db8536837b17dc31f8225174106c62c784a30fb61ffc2718025089e16c423488050ff613f427a810101ca17f40158bfd0ece1db439e87530ab2156c287840b072207020d5c03900ca00cc320863b0bca17f43b3876d0e561cf43a9884d0dbe0ba42888b4d0ffe059440287fb0b2215644c185bd080a0f24239847082cb107c3a1405187a6213a01cc05100ca15440c984e3007220143ff87db0ff61fbc2fe85910ece1db4395873d0ea6081c5f089390ab2156c2de85bf08a2102c0de86bb045d00e603280510362154401981650b1e16cc31786290bfa1d9c3b687710e561d4c42687ff0fb61fbc01485430a1e043c2a086df02ee0f2438a84590f960944463818109220f541e98811109e00e42bf894f03ca16fa0b2c051036200cc2fe8b4d0eca190c2fb83f282070b8c61e40c788322f02028c06500a2153c3ff87fb0b221fec3ff8805095a0f7c2718bfd0bfa1d9c3b6873d0ea615642de850f08a21ce4379840a80a3128c25681b100ca153c1ef8551032600cc3ff87db0bfa1d9c3b6872b109a1b7c5a680511586246427a8419018e163c2d986290a8600a40bb810f01aa116400f87cb03c20082063c4a309ea106448c8ac30c8617a408186590986315c28b84d703fa311430b4051969a17f43b3872b0dbe1dbc392876510521db442686c10fb61ffc25184ad07be064c5b2851103c208fc24581ab0b1e16cc3148543005205dc08780210f9615e422c81ff03e220ca010c5fd0eda21342a083d307aa1d4c28785430eca09444638181109e20540108679093a031c35286e70cee0edc028816510a5116616b8c33055d06ae5b2823f03c2144427f8b4d0fb6190c2f285e90bee1c4c3e5842107ba06ac08785d30ae607fc0fe8207188a1ee415f85d1070604c409c852f0f26116451f45d183c20bbc2e887928ba7043c0118b650e2613c421081e10a2213fc3ed84a3060215ac0048a7318321ee415f85d10f26022c58945d184a2020422c8717147e149a2e6c4d1093620520d5cb65047e2d34014812f0396089c0ff81ab0351172611f83828af30b5c1c1811d02360ac427e8421186506ae53681ab15e9155635386fa89f3003c4b341b1836201942a880330bfa1d9427c83f3004a17dc16b8643061211a45b884fd180204044d385d089f317f43b283f786a20fce3ed87ef0f96124433341bf8ffe2b743fd41b180ca06c42c380430a9e15440128431095a20141ef819316ca2ff40f089010e7e1d443ff87db0ff616442ad85bf153606fc11786b90e7106c60128065006616c420f81b107ee13e43a1858d0bd60fca27cc01b089613e21fbc0650362107c01985b1004e15a42b685eb0a66076c1f9c3c5103d06c620f80330b62009c012854f0aa2128c40f84fd0a262d944d38bed01ca1c4c001823f0bca190c1a8836f06d60644146855503fa06c41fb83f3098d155625180430ada131c4f483f7036114e60be87590f6111862d783530c810fd61af8009078312ac4a642ed823600a2174c9190cb204945f6429b864a2e545cc4297852e15120aec41f015e0bb440f4115883e0452032c065100502be4fd8610813f0494218406580660a6c1a580af0bfa1d9447288290eda21343b388870e5601943fd815d05d2146c28e87ef0f4e00a424882fb0dc22edc2d7886501d61f2c16180870e96094c04f42e98c920ba43d3415d8a961fbc0ae87e2853702bc01986490bfa1d943ed87ef092221a4128829a81ef1d94414876d109a1d9c16187c281d717dc49540af920600cc07b834b015e155432484a30e561b7c3d385fd0eda2134174851b0a3a00a44df85e901d60fd41e08573064a22343dc42e9921a190456c87ca81ef240c0198649015e15541ef82e9095a1cac36f87db0f4e1b842fe876d0eca213441480f710121e4c16687c305370a6c3e540f78f4e1b0439588a30f720c7c164888d049603dc2bc87590dd2126c1db43c1806619241a9823d0ba60e141c48a3701621962057c2e9006619242a585fd0ece1db43b2872b109a239436f80af07820d2c3f188e307a2163c2ce85450c7a17dc3e589cb01a2213a057c0af02ee233c3f143c1806619242a585fd0eda1d94414884d0ece0ba43ed87e30f72238c1e8824b0b1e16742a287590b9e126c1d3851b139600a403c884f118a1f2a1d3c90d0c821f2c19a874085d301943fd429b8bee2434627892a815f091425182e30b8a2d94197816d074e224414980af002503ae2778460810b151414d886880e317dc44440658066169c03280710b9217344fd80330b9e03ac2b982e90a360f0401483530c7a174c2fb85fd0ece1d9439588e50fde1ee43e582fb010a14e22e9c4a314de196426283ef09c2155409d85b785de0e2a1e0c107021a2d341c442e98b9e255c3208353184e04045ea419986ba16240044103984a10c2038c0710066))))) (q (q (q (ReplayFast.packedGroup 6 0x43409b85f50ee603ec26d87ef100e1ee40a5c7930f9620ec15e85e2826f0084435410d8c96008443682e70bce186c27b84f5029604341028419087e10e409b414b89ba04942818205083210fc2438137882217542ef82190b71049601e80fd00e9043628180b317da04941c3409d8c960272085c2f50c31027627f802100ba027415c82e705e20d9204ec021013a0914083c10b020e1462085c44b02950276010810b00ba13fc086809d026d043601086150bd2179c08582b50a32112c21e844309fa17542ef82190b7200945f680e500060dfa085c0210216091417883ab020f0434083838c875727ec28c814b8886177a085c02100ba052c27f810b013a0ae41b2c2f30ee6005c1158bcf0f5a2cec34c878a85d70bac403409d80ba186c26d8773002e08ac5e787990f5a2cec3c5809d0d310bae41d87730f961e9c3dc82bb0bc5042e0a5802100ba005408582f31315042e02e83c50c36185426e85e50bce042c28c80af177e10f42d584fd053e0bb44f580b8821704ec086810b070e0e3405c8895047a307a0a5c021078a21b417385e50bce186c595814b09b6004415a89fb0a3202bc3a2848714b10ad6198810b0a05052e010886d0bd2179c2f282e7078a13fc00a84dd16fe006c2c1843d018e02bc44f84fd053e163c17680b9009a1fbc4a887011102218430f814a828f0ad408fc005095608bc27e409d85760b1c3c440218042051c251811f013a0bac26a854d17d61f6c3ff87a70f720c7c12583b10f960aec2d486730ff61cd460543038ee61e543d588c10da22102175c147023e027401082eb0fb61ee412583030f961f8c2f986470b522bf4067863b100a2c842d08793066a113c15e87350e761cac36a85370756265a181c02107620bae04e82d38ffe1f8c40383d11561052e47187e4828f047c1698773028e0274010814b0a9a1ffc3f787a70f7212442d4852b0ff5052e04e814a85a7172c0a3c09d0042051c2a6814a85170d9440341f18ffe16544034175889616320a5c5d10fdd051e5f5811f85a6128c010809d023e153417581470be6052c0ba84c305d2183431f417585a6047c0a3802105d614445b2816d135e081425e82928297128c0a541478042047c2a682d3013a2abc01082eb0a9a128c04e814702970c843fc804309ea0ef42c684c10cc9051e010854d05d6128c23a81470296002412f852316e6182426185110409052e47b826100d2052c5b241478e2a06f41ed411f85a6008404e855309aa2fd41698021013a154c26a84a303e2161c02184751012130c2888b6505ce08140a385e90c0e0a2c0fa8385071a047c09e414785a60084251809d0aa613540f885870086131c03484c30a2220240088475100a051c102876b001206f424583fb07920e7c27e89d90e520f0c114817506061c7c2a04303860616443fe41f1813a154c251802103e2010c1df83bb0b1a07fc0fe897f0012097c291860b152507c604e80210aa6135425188090986131c008851116ca01a42e985e50bd2182c308828b152607c445880c10ade0fec20f83dc8c2307f40b580c10011174e25184c700d2130c5b28523001214c43bb8b8f08420304140828309fa07e41b1c9d90705051e12d802105aa17d416984a3013a174c2f886110b0e1da402184750c5e14d40a6814710c61c84608836300de0242317c25b0bea17c40de83a517460a7c44e461184b617d4251852303361ddc2a687f90c221834263862980d20022308c5f5019e18ec59385b11741174e12d82d50bea128c2e985870086184426a8b771012130c263871d0a222fbc53480910c4f096c2fa8023069e06343904611955e174e12d82d50bea128c291819b0eee15343fc800911ee01a45b2816d1821172e1d880208af3218c44e8177066a307441a42d3813a00843ed87ff0fde12442e8854d0f4e172c2bc87fb07620b4c3e545d18ffe00c43f145cb813a00843d385790b5317cc32380cf0c7616c45a645798ffe201c2ca861f0efe1c3c4b48b11119a25bc1ecc07902ee218c3e543b18c8e243204ec021013a23bc403809d004223bc2a485470fb61f8c1d884a307a21e9c115819b07b21f2a1d8c0210fb6027447785490456008404e85470c960ec407d419b8bea066a2aac3b3051a0a2c02681550e5d11c60a1800887c70f4447543d991fe25ac49d43b185ce15242a385f51046096c0cd84dd0bd612ac25489c307b20ec420f85a90c22172c23843b184b62e44617419b85aa148c12d8c410be229a42988076813b008432585790aaa00842a485470fb6201c3f187a70d3e2cd41e888e3019220840b8884d0f261afc37780790f02002c31383e303360cd41e683b1113a02743dc459b8cbe238a2bcc5550042151c40387ef0ab31f8c34f8ab2826f04dc41d867e88a330343e841378cfe114439b879b0fc21f7c3e787bf092204dc4d544518ab215e43ea859b09220f443d084510f8915e63f0859b0fc915663f4859b0fe11556010854f8c8a17cc40d8b4d019d14e62c785ad11c600a45a6884d0eda180c15c82c5071604e43c9448d9762173a228c2510a710a7e27a829f09f90fde2a0849d0f6900860108802845f11a421142258036108a0e0c5f706c2190a0dec025000a106c07284fc836310cc4ed41ab8b62283a0c9c48d07b2281a0c1c41f0e2504fe2fb83510c8500e61f987648043) (q (ReplayFast.packedGroup 6 0x7c441d8bd080b708f41a6805a86471e9c3e5817d17950b7e178864b13a90a2e0c881b6847708ec10ec189036d079e10e8318835b065432a414b88020ffc220848a826f0b7c4e9412189fa2cf427b410787fe0e7458e40ed84c60d5c59440af983a251a03ac52d119624ba02dc38b070a041409e40318bf6005c018805b04ba078c1928075069619141a1831280eb1fbc248805b05ce17ec00b825d064a0a34018864b0b72078c03a80ed0632049430480ae81db285c1a1407589220b9c12e832500ea02be2aa87e280eb0b9c12e8325051a078c3048547024a21b418c85e50bce02bc1a1405b806217ec00b80ed006217ec00b82f900b601d43f7405b80b617ec00b834505b60f2c0bb81070fd22dd43f841078bf6005c13185f5068a0b6c1588079079605dc018805b0c96017424885470f6e0f443f086610fc902be32582450a920bc43058107015e2de427b858501c21adc014405b8fde00c402d85fb002e0be403ac4910c961ee409b86090fc62cfc1d9870d03ce2acc39582450a92163c317853680b717ec00b8263068a058c2c18a910bea0b6c158864b00ba208c08685470012023426e40318bf6005c01881e3064a0b9c02d864706960d942dc8385035a2e1202dc03105ce17ec00b825d064a078c0a5832d068a016c03a8313051604841a1414b80621fbc17385fb002e0974192828d03c6201c3e581f10ba2052c09083430f4e0c4c0be82eb866a21ba0a5c491024a1e4c40e8961066a21ca02dc2e704ba0c9414685f5068a227408689dd00ed00c62fd801700b600c42f98647069618fc246863d0a362c5c2da866504321fbc32385f3069618f42c782f902960bcc2f181378f9604dc3c9414b8c8e0d2c4d7838507160ca4175813c80b717ec00b80310be6052a018c7ef0bf6005c17c87b9100e1ffc0f880310fc6199c3e581370f260bcc02d81210f4d04de124849112c21c343608322824315343f782eb024204da333c8070bea0d1416d88a5079601e40bb8b1113422332332c2db16111986565892e8c8b17cc32289528cbf2124319c7c70011185624888e68c1b0184045804a82eb16340ba885687eb14741fa439b952a007c06d839a8c0f1e140ee43cb8bea098c157437584921a02076c5f306ea191440d87bb00521474067405b92ea124433083d307aa1cb4382870f12d215fc076860700b60bec51a83cb0ce2204404186568bd71da4355414b829606642acc029087b0d7c21e4199833209ac071899c887b038425f83c58046147418783f48217136c2a6810a861f10840a741998b66075c0cc8531084215c20a5c51b148e107c2d8885d16e2300427e83c502ea0c3c2b6412d91c615042878ae4821b14c456240af883e2a3c0574017802e200a07dc64901f6206c41e8b4d0c1903ee324810d0c7d005e0a587b90c2a005c07d880703e2187c3bf870f12d22c4403c892710c503ee30a80170fde201c0f887cb0922187c066877f0e1e25a458886330999005e3ed864b0c2a005c3f7812d0a4a03ec02e8823153a151c26e843d0bd6156440340fb81f61fba096c7ef002e04b4095889d01f712443e580fb0e0618243c945eb833617ac0574615802e146c28e86150fb619945fa865f0fdd199632385f306a2235c52f80288cbf12443e582eb0c6b1c0c3c946158c2a005a319c3d3109e150a317c5730bad052e0a588028c17192c1788245141a149409689ee856b186c01441c58bba27042eb414b8c161f6c3f782b5029607c40e242b58fb6146c3f782b509220bcc32385f3169a26bc31e84db0b1e2064330461b86a62c8a15ac51d0a36092c32385f309222d343c9863d162e1d64381870d0f960bec16d897a82971f6c13782b50295182617984db0db50ad6179864b0c2a08ac1228549141a14940968608829709bc30a82b50296092c3258b8307a21f8c2a3805c8297092c0a58806856b192c15a8a9d0455185628d851d0c2300a42f983530c8a18362d7863c8243136c007854d14821494095812113c5182e00b880280b7016c28684b48c1304e41c546078f2215fc337869d0b97016c25a457f8afe20aa0d2c00f0349116e06f85ca887b0cc422d432d865a10f2191c2bd0645178e1738b408ba7038c3bd41a589ae06922e5c1ab179103361ea80cc8b270d1c2c9439b84ba0e6a22dc01908b5057628d815c88b30d3c22c45b9868e1cc22d0cb710d8915be26086ea8aa704b4610454f84d223ea295c5010a4d14662898746833316cc0cc44ab84be2dca13ec4a704f911862fb891688a3129c589444b89462d7a21ec25b153d10a62998a30881719242304053804e014a1ecc42908150f0e08d8a86877b07fc54442d585de2c6a04ec59f0302150a03ac5f505aa096c04e85f1051a1da403a43ab8bbe282c244438d837206d411c819086cb17cc528430389b62d1a15ac7f10f5e1f04228878d11fe25b450240178042005c2f982b50c8e0ec4067863b066a163c3ed87ef0f96185430982eb04a20ae417382f10f260fcc181831f0d7e25c2175c4db0ba10ad62a78016821b206c5a64017802e04343ed87ef03e21ee40e2c1c5100d04de00789e10bce2cac5988402821b005c3ed87ef100e1ffc0f884910c3e1dfc38789690d022c44466825107b1027612d84ab0952296c23889c4802f0274086813705e20b6c1758016826f0084325861b013a) (ReplayFast.packedGroup 6 0xac00280030a360f7c2518659186a00fc21184250a6a2c3c256877304ff17f45fd87670eb20e4c1db86e704db06fc5d287b883930724112c3a917f5072628d800d0392122c05d80470946130c32c84d7186a08943ba8423073e001c13d826d0be218ac31b8239056909b6462826c84f7154400883fc8393006c1df81f68177147428d80290a3a146c1ae80bb04ba09ec54a81d3062607241cd427b801a161c1ae83bf103a13cc22684730ff6064e3ff85910c2102ee1ae80bb0c5617dc0c98b6f04fe038c41f4193801a006c00e83bf0d9a1964071827d009a20fc2fe831d0ece1b0413d87b88177128c0c980bb04ff003428d851d16de074c00483bb100a0d7425181f701b617f427d81a10ece10140dd873d0aba1fea0c9c193001909ee3eb827b04d309243e54193877e007400d84a3032508d61bb837d018507de25184c314fa19620c9c0bb0d990036023800d100505760cc8101822a156204dc4dd0ac1005618084a3004e107c08080090ada1b5c0348a730f79003600a800d0b4e011c032809b0946057401281930c86179406a851316ca14444fd848906da15aa06acac309ea13dc20c80d513f6315a0c9c35502bb005400684a302ba1954006415d82ba1794324881a81eb0204162871715d501ce06f84fc801b011c04d807303ee064c07a84a300521f8c3ff810f08fe0f442fe876d0ede1bc442684eb0e4a1f341f2858f0b2e16641d4813f0cfa19e42e287cb0cd613fc5b2852f03c20f8449d866d026a00320fbc073002a026c2b0832b003a09741a58944822b16c420f885d022902d6251827e80e701cc2c7860e80e708d40c98047013603d400a813f00520d542fe80290eda1bc43b983db0f721f8c3ff87cd0f960ea415f871500e613fc3844073894613d427b80890cb2130c0fb841905da035418e851700e602d462b81f90705064e04d80150946207c20f81010a22064a11ac09b002a15841a5832713ba0ec207ac09b002a06642d983530bfa1db4378884d0fc6008c3e683d1075210c45b28235039626d4113409b808e200c023851d0a3609a428e851b0052080c2fe876f0e4a1db442686f10fc61ffc47183d1139603d423f859707ca14b4088809b13210e9e28e851b06e30664014436d83da17620fbc4a30bf6196200ac01501f7011c40140f981f617a4324840b069619042d68a48802b07dc00a8511040a03e4322802116ca128c50c840b0c92090c1d581fd18320db42c785ad00520d541c282b90aee18021b6c6490bba07142e7845d16710906120816d037107de00a80f90c8a00845b28a190c92090c48687730c92243420587e30f961ee41e882bf0c0a14e43b3876d0eca07143ac884d1052113c24d83a70a8903e60238645002a2d942888a190696019432482430c8218fc2d685e9091207cc2ef4015808e286403286610946191427b84f50cca19244868bbb03ee15bc4de80f9122213141b6824506e2138400a80b883ef128c32284f7008e171404fc09f0c92128c27b86410b5a0bb421886590986035430b80b503ed199650c84a30c8a13dc070864906962e2432046618c8a102c50c46458c8a147428d8655808e09a603280290b5e192411e81c483a709a401481d30f760c4a0fbc38703ee0e2a322c0471432200a319c7b9111a1e9a317c0df0241067e11f8383033e0802309c7ff15361fea308c57513ad10ee034843a8bf72ad4261439996ca1444277839888d304e44d1443b84ba18c419581ef0631106e25e804a87eb1e5c0a543c58946130c263872700c614c400441158946146c2d8841f022a13f42988c4687630f140cc84a3076200a4298851b0b6204521e2c02507890ec60cc83f5001200a407183b0873b072c1198226862f018c26342ad894613bc39384bd0bda14c461c42258946132461a8073074a089208fca81062d011e57e86470be6011c28d887b121a008444c83650c261dcc17884d50f4e1f8c3e586070f25011e08f80470bf6191c2f980290c361da208fc5fb0c8e17cc251811f0a3621ec20d411f823e011c30885fb15fa191c2f982ad00520d4c1ce863d002208645608b5509aa052c21d862e823f20c4023c5fb0c8e17cc25185f1008e000c134811f0052146c20dc63b08d22ce208fc5f30c8e17ec023811f094617c412f82650006184457e83530c7a086431982b594de01ca08fc61b0052146c59240478be6128c2f885fb0c8e0ad4023841b0c8a146c416863b0a22047a322c4a30be6191c2fd82b50be2011c20d803f0d56184457e802906a618f410c86338c5e184c26a8b548c5f128c3178587008518be26484c714da265220dc61b00520ec628d889a856b17ec2f984a3056a146c004841b10f62ce215ac5f30bf62bf432382ad056a18ba156c5fb0c8e17cc1d8835105b618f43ba82ac873b0bc432385f306a60e7411c863f0716041451b462f8946184457e800916aa2bf41dd84d517ea1d7a308c5fb0c8e17cc40d86108c1717cc1a882db1465181e1e8817d058202044af893a8bf7191c28e8355019d178e25484211671040627e84f5020206f22dcc44309151556303831a89bb07442c2856a897f0f4454141378bea04da135c26b0d6112362f38a8d09ed10de42481d3039218ca1e5c235086d0e761788912861f0c3c07083c1097e0022187c023004a0c3a1a6c34b0c7d0cb640387a70f96))) (q (ReplayFast.packedGroup 6 0x51c1e4871500120734105c803040317f43b3876d0eca1b043a9882911ca03d20e6c5f70d5103d63b987ff0fb61e4c3dc87cb01ea143c165873282cf011c05d803b012606a42518091034600a4288848b16ca003409f8a9907ba002413d8533039e059c0e68177100606f62fe8765105206f20e6c153039717a41aa8642837b1e4c3dc87cb05960c1a0d4c091007602ec0498100833f00ec05d8093012214445b2800d008e128c26b80e5033e068e012841f1671067e010848b07f20f241ee8ac108421c4c2c781479352200a072c1010121024e048851116ca00342518027004606642d9848b004204fc0728147000a05d42f285e90e26024c1ee84f108360fe20bac3530c85051e04880270046066407281cb0b66003402385e30012316c1ee81f904f60d4c1f640e58042003425184d7098e0fe403185e307b902ee01d809109462b0c27a84f7083202ec23a88f7003e039400481358a66097c0b581cf188a063a072c0230332039205dc03b034502261ee83f8807700ec04480470a3600ec288848b09da2d9428e8091001a29b441e85b303962d8439383bd0bda2b0413d8067144e02ec1fc8353035102ee2d982ad0a661c9a044c091001a135c41e85b30e4e14cc1e2403b8176024400684a3007619d423a88f70cb230d42108419165a0db400f851d0a360244006804704f600a400481cb0a66097c20e40678312118201fc01b00321d0c2c68421154900ee41e803b0c6e18ac2f280910b6602ec2518659186a0db459684190842003426184d70a3a146c023827b026a019c11c8a37003e0e240ff812e807702442d980bb0946196461a836d165a1064210800d0986135c023851d0a3609ec09a8067007e00ec51b801f0be2072c2af8147100617f43b68765109a20a44728088828f0d845d3408984661dcc1a9822702ee067c2a2831d01121f5c23d8786811302243c38b030f5504d625184c309ae196430b81f7001200640ba8c5a81770e9c048c047100608940e680910176128c09a85f7027e096c2f882010bd62ec42888b39074a08ba09ac091039a080428881350bd217f40df81a102aa311209ac2010a2202440e684750176128c0de858f1762051c59c8405026a240a0dec4a30c76190c1b7836b06a60d543b58029037a002429a875c8403201405d84a309ea10142fe87670e7a074e3fd8a230ffd0736023880301220a0400641ad88ca0e7c09041a3816a0032071c2ef142902d62518779016902460238803012202ec00680e3077e20140d184c115ae18c20d1c00d077e2a5412e84a30ec607344a140e38122068c5b2851103a606b4071843a83a7097419581cd839a2db20d6c09104ba068c5b2832b035a02a428880470176003440480290b4200242f283a31372118c42a827a835b0d7425741a38b0e011c05d8091001a202412e84a309ea13dc47b8b2d01c206b400e832b03a60f1c004822f084607340b589b908ca2a5c10085e504f6068c2b241d3886e26c20d6c4a309ee038427a86590a2e104432f832503a502460238091100502a61af80e10f09024611281ad0a222d9405d84a30152085c2fb813f04c60d6c2f58bb10be22dbc048820b0ec20adc55b81cd0319085e054800d07be12b440287fb0ffe1ee43c987cb0b221f5c32889250e9e2a143b68765030211dc23e884d11ca1e8c1c783b70dce09b433c849d105d02a600684a309ae131c054800d0176135c4028633001e085c09f85b508da2e4a10bc7ff0ff616443dc8805042e1f2c23982bf0e9d02a605d835d043217dc09f8263044602a210cc00d035a144426b80270916085e3dc87cb042e0afc43b4217900a18cc27c87a2835b128c05d84f701b62124006822503ed06863e580fb8f4e03dc3ed40bb81f6147428d80bb0051064e39c86f307b102ee11280ba823f2a540e940bb823e02ec101800d0b1e12b440485fd0ece1db43b78753109a1c940c984ff12ee085c3ff8793025a14a41ea85048327047c023800d017618b428e8475101204f410c86390946196414d8c35165a0db413d82e30715047e05d821f001a18e408f83df095a064c27785110341047e05d821f001a18e41ef84ad023e09ac0c9411f801a147428d83df095a047c1dd83bf0012064c5b781d2823f00341ef84ad023e064a09ac73d0c25047e05d821f001a18e425184c30cb2135c30b811e8177147428d8029050602ec2778511001a128c09a800304c201a402581c9144e202436483a9035907262fb8361170e312a09ac0bb03920a0c5b2800d026a0ea41dd856f0012097c0b5828f035b0ae45f985fe826b02ec1018283100a2d940f084ff001a20242fe87670eda1dbc3958753109a1c943fd81bf0ffe1e4c5f08591106a14a415a85bf026a06b2141c51d0a3600a405d800d03920a061ef84ad03271f6c3dc824b0325085e3b6884d0f4507261ae83988177147428d8029039202ec11288f6817702ec402800d0392147410b83bb0ade2ed40048a7504be2b5c14842178b0e011c251800d039219d405d851d0cb211d461a813d165a0d4c1b6827b05c608e410b862b0715085e1a984a3042e08e400483ed04be05442f8421789460e9420a85f1003e0a0c14282810466085c1c1436d873e289215ac433085a149a13fc7db02ae1ee20c9c5fd0ece1d643fd87ff0326127423e827e839302ec0e48225001a) (q (ReplayFast.packedGroup 6 0x17942f481df03f6063c177809e811319243e489bd090a243c2ea82430b1501a607c8014809700ac023801500ca012c0348649121a02242c785ad01222d94121802906aa043c049809f90061dcc3dc87cb0fae17f4492818102fe1d9c3b68759109a0fda049c13907160ae4177880303421802048c0150946027c27b4089802a192400685cf08622d94121890f005101ce317802880d3012c015800d002a19241a586410c7e16b42f480b516ca02a4014404b802a102c015c073002a146c28e802b005216bc0238065094601a42898b6509de130411b864906a6175c31e83bd0bd20e241c2804b015628da034c0150a3614740158029001a01cc1df8bb501b2007c11b80690d4616bc3d483eb07de0c2c2ee4073802a146c28e802b005216bc0068047094601cc2898b65046e19241a980650bae0ef41c4819f146d01ce00a851b0a3a00ac01485af000a011c25180690c9208f403289f108461be2034c005002a00345558423090e10fc3d2402b8a3a146c014800d00d20efc1dd802b0a3a146c004825f023e15bc0398b6502d61d52039c51b0a3a00341df83bb0012047c3518015176a28843d487d307d61e92034c51d0a3600a401584750a3a0034404813d002a01a45b282370c920d4c197838880d300ac23a851d001a202409e80150cb2192411e835307160a1c1c4406784360c4a015c51d0a3600a4006802b0776011c00a85af0012019c5b28237038e19241a988e900ca175c2b986331005019e00a85af00561a8c00683bf008e192411e835300ca177431e85d707d617a42c581f30f5100fe2fb83610316099415b402b907a00542d78047094600ac2898b65046e019432483530bae0ef41c28389146e02dc05884c680770b74007823a8057005400681f70cb2192411e835314dd0056048800d094600ec1df802b007e01a4130815d0042019c0398015004a037c27b860d09760fd40d38010802b00a450985b1002a2d92039c00d00760efc0158069012200fc03385b3012617940ba406780ce1632034c00d007600fc01583bf07760244251806900e6002409a81a880e700ec015803f00d20244044802880d3024400683bb077e02242518023033216cc0048c5b04be16340ff81fd035e0a4426084f6807f00ac006803b077e0244251851b0a3a02ec001826100d200a42d981c9007e09f4513804b09e6036400f8a4300cf07fc0fe897e807f2d942768101148500ae033803f0122128c07a802b027e08642d8856300e600a2015c0f5008e00ec03383a9001a024401f815d100600841df84a30056163c2d88029021e037c0d484f703c212ec1fa80e5001e0802015c0f50076019c01f8091017a00ac509821716c900ae023803b001a019c048803f02ba200c1df84a3021e037c0d484f703c2130401540bd8122057400683bf0946135c28c827d00c6007c08a85e50c8618ec1aa836f06e600a405e841f053d045600683bf0122060c3a1802909e2022c0e5845081eb011c01d83a9001a019c048803f10060efc2d981750bca2af4049c45b025e22da033c51b007e1474014803b0752011c401809304ce019c451409380760ea400680910a3600fc28e8029008e024c40185b300060d4c48f80f50ae62d942768b6081eb17f43b3872b09461b7c1d4885302aa1ee40b087a7047203d40bb81bc81eb0efc1dd839d036631440e74093808e003401d80910a3600fc28e8029077e0ea428c827d003e13b40498b60807f024405d803f0113128c08a81a2807f011c006803b01760eec04884a3007e10f400481cd100602242518091001a00ec1dd803f0012073421e80bb008e054a044c3bf0352078408783a90bfa1d9c3b687650e561b043a9882911ca02242c780f4839f0fc426241a997be22da0a9c0210752135c1fa800f1006039652587670e560c7c29d408992e60c0201fc089008e003401d80bb077e0eec04884a3001214cc01481cd03aa16cc0ba803f0ad620dc2f4801f027a07e40fe815307d2232417b83828113003401d83bf0a32007c26b804701760eec1d4809109460dc401080888177011c048803b075200341dd851d0a3620f42d9800918b6024e2b987d881130fd4004800f0a6600a40e68803025e292c2b98a7a807702440068047007602ec5b2851101122024049800504c201a40728101034e06a42d880148353122c1ee827a834f01a40b3c261020504061de86d881cb128c0cc81150ba5024e00680891012024401d80bb0a222d9402384a3012600840d1848b01ca163c0a383f9097a04020a3c3c9028d040638a83fd04f600240b6853304be073c14781a702a503965b28513153200241ee853304be05ac0e783f9106e24a2049c09103320392044c00d012200ec05d8167000a128c0cf809302020084044820b0351022625184bd0c2e13f420f8b2d0111082e0238091007602ec251800d02ce067c049810116ca07842c785b10052043c06f84fd0ac6082c10cc5f70d5506a60238091007602ec251800d02ce067c049810116ca078409f8217021e037c401802b827e00ac2fe81bd03521d9419a88e50402190c2f4804b00f214fc3ff87cb0b2e173210bc0910202011c01481830bca190c19a880303531dcc2fe876510521e4c3dc87cb0596210a0cfc4d7062d059e05d84a3012200ec0cf81a90346011c0498b6503c200a408781670b1e) (ReplayFast.packedGroup 6 0xb540a1800902da2dc41eb81071766007a053c0270042038c09c82ef001e029c2a6813713da08d41c084ab0515029e01080e30262003c17780bf00de0134048c0a7012217f2053c7ed04f21974054408d8042003c17780bf00de01340468a410a9a009404acbd701231d9c4438090811b0084071813900ed022e0b48185005101de290800d0a4901ce177806b006704ec50140218042096c01980730a9a02da019c0bb05de01bc5b184c70206111c33a402181760bbc0108aed00de2d8c09c84c70cea02542238166804301cc2a68025017601e4177800f0042030c09880330fda258c3f3403381161fcc13c870b149900960068032804301cc2a680bb05de003c0128023027204ac501806b00ee0f741cf808d0042053c28a402180421452046c0790119024605487ee80ef04a406f804d0a9a01e4048807707720fec23984430872029a048c12901be15342a5807901220fec2398b2d0886029e62180a70bfa1d9c3b2888711ca2744054c491016212d2053c7ed0fe629344c3852a8123001c03c891b122a023662180d8811703542fe40738176003c039802502722bb40458007163d022e05d82ef00e604e4501806b15da023c0078123025202b41c683ff050a0a241e483150f961fbc24889bb0fb501ce05d807905de003c0398a0300a202a409d8885012200a41eb845f0116100c001808d071a05b400f83bf0169024605d80a905de003c11c82d5036e05a40c4809080e702ec177800f00c201ac053807300ee02b41ff83d70052025411c821c815b01dc1dc8205003e08fc05640df840a172400f40d997ae03563b288e5018f29343fa40bd85de003c16a81b504720b440c8825f051d02ee26b84db016f01e405ac7ef143e200a058c5010fe902b605581b707060aa40c840ab804e008c11c81b711920e0a054c2ef001e280c20083ff0276110404fc205175a007a048c191004e008c048408b801201ce04a8169030e06d2028c2ef001e17942f385e90a060a3c081816900e606dc11c836706f60de44f680b9011600a402885f9011a00241eb8bb280a3003c177850300e606dc1bc80b90bd21794081828f02d20d9c1bd89ed0116179c4c780510129022e2f385e5011e022c09585f9001219045d9858f028d01ce03982ef0bd20a3c0ce816902aa140c198832f064a040c007813906d20df44f6809f034a02a40138189044617e400685210c8102a613b85e50052120c05483fd08da20dc4f881bf100502a61d4891b08922d742ef8bfc813f003c05682ab0322009c11189f1029602461ee8005012901ce1778503064a003c1818aed01720aac01c405185de140c192800f06f60de44f68aed0172023401cc0391005011e0898111054100ae2d981c0802f17dc1ad863e802b04e42db400d801a00c40068073002e01cc00a802b00a2011c2d88091148e0d440544091883e17942f381830ae2068c00181da808f01cc00a800d0056014405485f706a2027c321858f0fde008424885fd0eda213401485410ba2150c1e481770122116461989c3008d02a600680730071027e3248aee8127094452a40919586083c38a40738696005403985e50bce17a404885b10356207c1de80c712890246028801500560c3c014407380a20054187802b148e00a200ac80300e60034028890d0c921fbc1a8801480e701cc006803881130b54043c143032101ce00687ef069600ac02887fb00e61ffc324863f0c82179c2d6802901c21234090841509f901ce3e585fd0eda1644248876511ca21344328b0d12ca20d2034c3b3120d00e601c85fc80cb2cb45d540518a3a146c014802b805600340cc801700a2019424887db0bfa1d9c3b288e505f601e446989790f710196028802b0332003400b87db0f9609443314051801a1fba023c4df00222c72015c00d0062200c0068353040600ac2d78649047a019407589f10bae177423987ef00960ae4023860080970e141c58b6f040a07fc0828332808f1d943b788e50e4a0bec01784910f960f54293852d12c2021c2868990805700341a98203008e00563ff87fb0bfa1db43b2884d11ca0bec017801500f212441f988d304fd005603c8491106a00ac0bb8014805700ac3e54047801a1fa43f585910bfa15d456e87670eda1cac3a9884d126616fc41a812d03ca065435e402b90ca014441a40158bee26ca006c0150056169c0238065001a144c5b289fb0c92012a006c4a30056207c034800d002a169c06a802880d300342058014801b011c00a80650056003441e404b8486175a006c0150c9200344d685a7094608f41a9804b0bba144c537865907d61312025c9fb003e08dc2eb402b802a003402384a300ca00ac025840b0c9202441dd83bf00d2081404484f509fa2d94121890f00e60bb43948388812300ac00a86490816012c023800d00ca128c404809109fe2d94121832f121e00a41aa8389070a04c408d82b905c613f400881ad07fa11cc4018601045a1dba048c02b002a1924006804b101211d40238065094613d427b89d901220ba404982050441024e243843f0e36177c1fe8245002102460068809002a1924205834b064a0384341864107120f1c00885ad0b8e2962025c02b008e003400a80650946012c1dd83bf081619244868069011213d427e8b650486243c01482ed00e6043c60485cf00120e2c31f83890b1e)))) (q (q (ReplayFast.packedGroup 6 0x252c3f740dd91ca22042f086230532133a045c3250fb5018624880dc80a31f2c0d98051100e025c04580390c021d9c3b2876f0dc62204392862301620d043fa87ef0d8622a4204806101de2642028c7cb03662e544478050837b135c0d6c1ad17a506ce0d981b985861f2a0d6ca3b0bde01bc0d641b380421e9a06ec8e505f62204311829910d1034e0ec81d101ba034c20b801e832300e43f7808d03210026004801e8363098c5b541af8bee096c57d41ad8776131a02bc4c90752015a0d5c2e311c1009631e860b0b62009205ec2bd131901962a6800f00ca009c05e41a98eee18a20d3c0e1108d069623b8526818314c406041a384b62f6a0d0c69700ee13d20cfc25710d1066601880c3900e1fbc3ff80c30fe9044e0898734832b1784303419381020f440be87b680ff0d64189407b80fe01ec4094191805e2c2c386418f8c520a32086c2e706c9036606c851103d103662fa8263021a128c2fa89a50d5230a462380d909f620b401485530acd062e0c581e709ee13ec23380288317038442541858e9a22ba024c049129106061c3838b065e091a0bfc46f004905d624c882e817f17f43b288810c46045c4e5406380c602fa0b6c2530eb1059e12882c3101d0106020812300050106020812300090586291862882bb136417e41538e1e25a4266887909a5030e2808493115e1dfc38280c30965053e52680791465052e26c86188277056c09d8722828f06c4569411d848a19241a888d30282229c08e8b8a82830d4416b8384827f28ac294413b8bc20f9a09bc5910ab504d623f87fe818300340604131801a304a059c4a3016502de25180b681cf12a440b40d984c6036206bc4a501cd002606b800881bb0374004406380c60022024c0490011039e2538008807b00f40044005800a039a074c00501d1000e00180e6825f000c074402b804e008c03b802a825b003c40540918ffe201c3fa80910fc504ae24888a8825313a4215840c8243163c4fe411f80de0a9208ac3210eb629fc2b4411384920aec33d411186960e1a087c4a316ca130c2628bb5077e145a083c54905e2299c325824509aa004c01381c481eb2014018800d100e12b427187ff0d3e1fec457853d0efe1df43c089690e7a1d4c07a81d30b7a11fc0c941058f26248c3f741038b62305a050c2b1055e02843ba4101893212fa051c5f30c8e2b9a02dc02300b50286001818c809f0b1c05180a10266013a067c0cf0c7a2ec407cc46f00ed03d62cb84530b79039615d824911da1b2c42040e385ae229206fc447098d03661ab899e81ab0f740a540c3875e0ed44b48493119a165446886810c3e05043be86e30e7a1b0c272803708ae195c35a86f7081a15d443f885b080e070a05ec5b91541021e2d2833d0c4101d61718a3d040a01d2009c54909b22a740098087036d0176323805c817707b412340b98c4621c452640b796ca19d205ac653014a0e3c25b40b396ca1be2058c61f0422188a056c2b5096502ae126824f0cae147c50d867c815318043b288e51311029e1ca8a4c813f1b4c56f407389aa01ca043c087037102562368400812312644cc408d87661f8a045c491139d022640381f10c3d01d6504801e80e7192c45d40398fea14043f74025825601da010c039009a0bbc010807309b6135c4f38131004a02f40aa88030fde17f43b788530e4a12c42944025804a200c2fe876f0e4a01863f78acf0fe9014645087da8073008400782ef007204c405c806100e6135c26d80510792022403a88030bfa1db43b2884d110223943ff880703e22c4431288cc80eb024417782450a961e3c03a82d5000e11c2044c07309ae136c006809480a301cc26b84db00a100e603984d709b600e41e480518fde200c34a85fc807301cc02880b300c202440468039004e135c26d802105de003c0458089036e019416a814311a60a2403a864d127d0146048808d0072009c03984d709b60084177800f13ce022c044805100ca224c12d83690519024601082ef00d604ec4f3408d8042003c17781390172008c03984d709b6022c04482d500ca0a241a784688113022c1148245012200343f788030bfa12443b689070ea60ea41fe87ff08e607c42e0406585de003c04481b6807301cc26b84db00420bbc0078065005208e4462803901170094048403980ee06dc4648091078200e2032c07309b6019404580250052008400782ef017208e4055828905a9022e03984d709b6024203ac2ef001e090403a801e80cb003c177808b00e6135c26d80b3013e024403b84d709b6003c012807500ca00245b883b909ea110c1fe4075801e121c1fe83b9001101ce01082ef001e02fc03980e3009a01bc09880a700ea02a40188025011902a6056808d95420ffc0a584410482007a03ac021001e0bbc05f8061011a038c09c80a7011604c4037804d00e600241d0839f015201d4056c54d012101d601080e3001e0bbc05f806100e601bc04680a70272022c00483a1073e02a41e18029118a08e41e48131009a2a841c681b708e605b4144828511922c5c10d801f062211142b6809106ca1f2c3f784910ff601d44dd87dc815300c401284f5165e2a82053c08d001e0bbc01080bf00de013403980a700620094054823f003e120c20884030752111c27a880312121fba054c021001e0bbc05f806f006200940308073036e) (q (ReplayFast.packedGroup 6 0x54c3bf8623066a28cc03c84d30e2221342a28177009e235c3dc4065982a010a02fc4550cf21202021c7ff00ba1e4c012880703e2010c3fa805f0f4e22bc0c2877f02f605e44b486ff161a01ec053405f804a010c1788091000e13544e94043800e017c3f184d50086153445e4043804a017c3f184d5094607c400387a700861ee45f580650f96098c06c89a5021e0b6c0d88345064e0534033818c80cb044c4b740438f4e009440384a303e201743c980070086039429187cb058205f44b7873b0daa29143ed825d0eee18a41bf4043804a201c02f87e30ffe01743fd83230b0e1354251800711b215e402184c3098e14445f780b280bf0f7c02f405d80ba03042a480070216017e01282d280bb017426c8c15000e03241708025100e07c402f8beb04b601bc3fb8719138e0a9c045405f89b230543ff800705c2009440381b102ee061202ec7a7004a201c00387cb02fa017c32587ff119a21343c08088804b0094051800d013e1e4c05784d500721fbc032805d0f9502be0128b00813f0094051800709b62bfa032c025107204343dc4025814615343d380250f9605f400687f5000e191c03289af17ea23d417987b9013e1e4a032c00d0fea1264051854d004a1f2c2a384d509b600e43f78793107226dc3dc870d019e01943ac40258146151c2a68647015e00942d440af86a2191c05740e982860632051c6470fc600343fa88190932264c2c7812101460d443ed89bb0f95039e07f804081cb00c4251819a813b1e7c39a8296810702743da401586aa0052036c5fd0ede1c943b6891f040e0ad41db80830dcd00ce036803280030934127853b00021bb2019c2ef0065037e347867c81bb15d409b401f801e0b7403180290312037c00f83bf0806110c261408f811e04b2031c00f05ba037400f8b150776037c0c388dd00c5037e0da81f5036d03761df84830805033e06782e70c8e037401183550236060206ecbed025e03a451d837e819f191c0038897069a037405140c5800e0b7a060c00705ea052a012c0070c360d4401240bd84ba23e205cc027004601da009c5e110c2239400940b38c52189c5a840af800e033a04dc09b0819027e040809f1311026e3728810810719e4041864e812b05a40d5408b85660ac40bb82ea810b19241a8864080cb092412887b9112e1f6a009c08509a1004640c8190800f0194009826f0be6001c07c81010fc6022c3c98609011200443bf408b893203e4124879d1311004e00380130fe9019600387f4802717cc3dc801303e217cc00982e7093203e4403861f0efe1c3c48e89890fc61e4c26d8199007b17a42f38aa300de037c3644013800e004c17386db09aa00e4304849901f217cc40385f50bd21e4c040898901721c34387883b0dc61dfc19284e6803b0d0c2b54013893217cc40380130c3e1dfc3878b3e8027163c3f1864b05ce12642f980f9100e17a42f2891d07c61c3419a833b0dc61f6c40e808b11c20c9406289ff062613a40a281ef03ba101451740118fea1ee424c8374800f00c400384d5012a00442f985e90bce0074009822b0fb62dbc03284c5007a062c30b854702b901960088031000e135404a801d0be6004c11587db16de17a40d38945068e00a420f833501f217945b28b970f7215cc07287a680270074018800709aa025400880f90be6201c2fa85e90bca004c3dc809b16ca08fc0328793010202f43ed8b6f034e251419a8347140a00a436781830efe23c204dc5f3100e00c400380110026135400e854d01f217d42f384c3098a00f461a87db0b86107c19d877f07ea1b3c0078c3e803b00c400384d5012a17a403a801c812b179c28888b8803b17cc018800709aa0b9c36d80110bea0cb401884d505ce1b6c2f4832503c600f4182834316ca130418c81fd02d6030462340118062001c26a80f50136001c07a8609000e03d42a3803109aa043c00c801d0be617a4121864b14ce004411587db16de069c09e83cb0052121404a85dc81370b9c36d4007800e163c2f988070b361f8a003c0af01ce00c42f385e5013603dc5b280fb034213d42b480b3000e28b207dc5e5015e039c07b8bbf006217cc04d87db064211d4009822a81ef17a42f385e50b0a1c4c2b582ff03da176c60285d8813700c42f485e70bca026c26e8727177e036c27d818b021203da057c0f90be6201c3f1869f0ff620640b88b75053a02ba073c5f3155e17cc40387e3006203e408380fb09b21e4c040803d0fb60cec1e88b06807b00c42f985e70bca044400e841908962de409881a1143a11ac224885d0cb2039c01e41118be617a42f385e502c60d1c1a4802902ca107c60741078be6201c01880f90bd213fc288810711fe1f6c46f8162820f1e0c392895b0ffd03ee01885f30bce179426181150642303a07cc5f50f95004e325810714ce0bc412285ab09aa004a07bc5e70cb2131426a8320800f001c53f40ef8fde023429d40dd824e03e2045c3250b2501460d987cb00a2022c01082e50c02037407d80b78c920034172832504ba225c1a580b713fe04e4002800312b20a3206ec6010ede1c94006803901ba1f6c192825d06960c4c05d8845070502ee10980ba81bb03dc3d340b7864a0442045c06f09ae06b410283bf098e123c2ff87670eb20944045405180a2037426b80b7065e06b206ec7cb0366201c300876501ba) (ReplayFast.packedGroup 6 0x12c3c982450c9200e400a821500ed003e04787b90062024c165809f001601b4007879280db201c1658295004f1f8c05f8026801f152c0074005800a018a032c3451301014e3ad8a288063023c000c0530ffe17fc3b3872b0eca239401887b900c6002c2568a4d13e61b1c24c886700f20f4c3ac872300da092c124857d0fb61f2c00085f701c60c7a029c03100c61ee400480050bfd00c60188082809f01c42c1805280631ee440385ff0eda21343b2888115b6235447288290ece16ec49786230ff6019424784990936127402787db009200c43e589c9102a132c43e40318eca220414a803109fe029c406404f8bfe1db4426876511022b6c46a87670d821cac19f83cd0ca6056c4a7853b086a013a032c7590e46093c403806515921ed2002c4990009013e32d867d0e92013c0f58580805f178412c8ac90f6a196c40889f30df6194c20783968023126431a40058ece1d943ac815704920012005c08f0fde00443dc87ff007e1d9c3b7872b110e1c942bf800b12ba1abc3918759049e214404d400b8ffe002c0318082801704ec371888709261404017807d034a1a6c47e83af0cae1bdc00540838bfe1d9444080888023023c3f7801101321ee2030c061100d00463f78011013e0ae43dc80930596152c12280830c920d442fb8141061205cc16a87928107004404f87b9052a201c2fe87670eda1d944ae884d1102239409588ab12f22b6c02acac90db900463f787b90b760044031800909261fec30185010ece1cac44387230c3a02e402a84b2802318043b787250eca22043b6884d0ece1b04395880702762b6c05280830eb207ac51580110d1a10bc286866c814b18043b382490ede1c943b28807115604ac016409b8bc209c4139888a80cf251c4a0868b041a1ed2024c06713f6012204cc95d0fc602340578767007d0166128817d0a8621045db80590b3a0cdc118865302b2065a02ac05510a1011e0238528805f221c05c802e80bf140424987670eca1dbc00888870dc62204392805f0966139405888d50722026a041c6010eca22043b388d502762954052881080bf142c056402f8e56030430e888702761a343ac824f10a212dc13a885280271d9c3ac876d109a1d9400989cd02da020a016c88101622394443849115920bec01787590f22204436e825904ae00b434880b500be026429640c19272187433640b9892614242e540378f6a204401b86e5025102ce1d78812815f1cac443875908f2217a016c8e50922034417d8069033e00b203ec493076a141a027c24d009d014e022807d009301240298b6681571ddc0b08290814f011403e409d813a023a039c5ed0a6614c40c7404980ce01242148072809301242988568814717b429880730631027e04787cb057e1ee204ec4930a022412049c2c90f4d00163e580170fb5000e002800312b100ce0198bdd00f902462808a7081171a24031407f91ca2204248895111522b24058869d1021000e2718002800b138c002407d89f61fd2039cc470fe901c628887f480cf036c3fa405381c21fd2024c4210fe9011620c87f48087128c3fa400d801a023a020c4e3008500f6172803c807f17f404740398c92243201ac009002d00ce27a87f4804f17f41e8876511ca208401a85a30b4a037a012c7ff130a023a011c2af059e0b5c1154007800e193200dc0070bf1003640c882513e5002600388030036169c07580090f7200343fa849904d22952004c5a715d2179426e834b0b12225c01d800901fa27ea00dc7db001a1fd424c85a701d6024c3e54019893222b41e887590139005e1ad82630bee003400b802300320adc01f821b06260c6c02480ff0009006600b800d004e0d6c03f8024802f00cc00c806702fe005a00cc263001a0d6c019801900a62c244598263001a0d6c019801900a62c2415c85f700fa05442f880730376051409180410a9e006c07e8631007201c416c80448073163c2d68805011e17fc3b3873d0ab61e8444687b28033155400c80388067022c019408f800e200a019c0070bee098c1ad82b105720adc0bb800d031a0524019831b024e01c42c789251005022e2fb80e280ff087c05c8070803315540ee8019008101f65de803280f718043b288e500f200340634033862600cc18d407384c600341ad805305ae2c22004c56b001215a2033c5f714a5019600388271005018e00687f480bb0a140d4405984a204cc03e833901960a8c367811880a705244f2831b177a0ca4001404f849e195a01dc32504ba0a4414682e302dd00b60168652806703fc001402584c601fc073831a8013075c0e880d30052104c0298008803f09141718384801f135c019803b004a003c00f8063094a0352012c4d70a96009201dc139011d00e6073831280631dbc39280110d0e1b72012c063007600a2008c76f0e4a1d94440813e8017103427240078022013c2a38007001621b43dc400b80161fbc018802500721fd42498011009e201c137805d0f4e0c7c38383af0c121fbc3c9810500b2220c380861510c223941ea882f01550176062804f801600c400580250185010e3f780391269004600580310022002e0058043000e01ca005c7e300161f2c02e8793009e1e9c0ca8192809f0314021400b804a010c02e8793100e001c03284d50fc62064078864b05be0b6c3d3805b00162a2c34986ef127a))) (q (ReplayFast.packedGroup 5 0x24e40aa8293009a01a425c8495092e14340af402780020034192804900c2230c3e54025800200345ca87ef016e201c17c8051052a257406686a1117e22ac08b85a50db90046000800d172a1fbc00880190c021f2c0308764803300041228325112e0d2c324830c802300040068021006a009a006c00100220064031800d004a234c03c8962805b124c0484011805a00340118001005a006403180210fb61f2c00887e2805b000400c88d300f2258c031402b83e2266a00cc019002900960dc87a680471f2c1628792803b1e9c16687928033003400c8793058a201c2dd85fd0ece1d943b788810e4a235400e80230fdd0076403800d00321e4c16287cb003a17f200cc807003220ec455880680330a543ed80190049009e14a8025812e009c40340198b7600040288295100e00643f7803f0ece1d943b788810e4a2354011c02d0c450066000802100a2096c40384d7037a047c01e832f159a008c455401184a20062006c025001a1e4c302876511ca018c015800f93121f2a006c00100221ffc3ed8097004a018c00687ef007e140404e876d0eca1dbc3a9882911ca1c940d2802b0f96014412887e3008e04d4297800f01e500ae000806315f2234a006c02500c60034000806f05ca008402885f706a206bc625811f084e03a2008c0250fb600443f188f300c50046017879300121fec2dd80630c061d9c3b687650e561ab4426882900221e9c370802b0f96059c250849f00b100ae0008649059e06bc02d818d01d200ac57040118002018c08e80110f9500be000805100f6234a015c0010c92096c16785f706a206bc08f817700b6150c2c780a1010900963ed8807004a1a143e54025900e1f6c01287ef12ba180c3b3876d0eca1cac3ac888111ca067c42686ff04b22b240a3808700ce02cc0174025900e17fc00ec7670eca1cac371888111aa00043ed880711020cfc04388e504b60b3c51e8859125e009430f89fb0b1e007424c89f314aa067c1e98036803b0004167825b0056081403a83ad00e60072015c001008601c4022803300ae0a3a011c33500450006000808e80530c9c4fc400f93ee0822002c0b100a900063dc80050f260b2c000400b8bee038c5328874800b002c3dc80930bfe1d9c00287cb0492022c007400580161ee404985ff0eca239416c802900c617dc1a880050056053a014c00b001f003c403800101260f3a005c00b013e0002005c2ef001e00c403187b90bee0d441848039002e098c0768b811386237408180290c86002c29880d700a500e652b87da8063003c00ac025100d003e047800f0062027c1a886490012005c3dc82b90596024c12281411772) (q (ReplayFast.packedGroup 4 0x403188070d3e003400180050f4e0074015892502fa1f2a002c00100c6201c34f8003000a008c45f40018032003401587cb0006007400080a90f250066004800d00320014017802d0062006c0194001801200340108000805300a44ee80308003010c00880070056006c01b8001068600d2015c00700ca0d0c0154005801a0014016800700060d144618a6514d606741b1402180860034008804f004100de00880430be100d629980a2800302ac000403380ba000200fc01f000100c601d8000805f0254000402d83560002015c1a30001009644b8000804301d4000401992420002008c25d0001001e1928000800b0b8c000400380020034002801100062e543f7803f000e1d9400c80610f95000e00082e5064a018c44b834b017a0d0c05d8293070601ac09c8002803300041728325068a0e1405d8064802300040068b9500421fbc3f18011005a018a008c0050bfa1db44268001004200aa002c001001a2e5417c8011003202dc40387a70586257401f88ab0eca220447288a900090066000800d172a0b9419280210fde006440387e3011a17f43b387650e56221c02080270ff614dc077857b02aa0a4c026807e802300040068b9505ca004405b87a70fde009404686010ece1d94395888700021f8c3f7800d064a010401387fb01de) (ReplayFast.packedGroup 3 0x23c00085fd0ece00243ff80050e7a0034008800706960c4c0dd80dd0006003401281250696001c00880290ff50026001879300021fbc00680050012005c01186030eca23943e587fb00c6124c5318012800b005400c8557100e00043f7803f00be009c3b24001801a000400280030f2617f43b288e5001600ac007400b801a001c00187930016003a000c0010029001600080630ead000600280010ff6000c3c9800d000e006c00b834b0c921f2c011801f0f4e1264040817d101e24b430187b704a609542cf87650f6a23940ba401b8002006646d8806800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h47 h48 h50 h51 h52 h58 h59 h61 h62 h64 h96 h107 h112 h114 h115 h122 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4164,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1105,Z1850,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u43 Z484 43),Z1298,(R Z2034 u8 8),Z3388⟩,⟨(R u70 Z668 70),(R Z1453 u61 61),(R u48 Z2330 48),Z3707⟩,⟨(R u51 Z916 51),(R u96 Z1633 96),(R Z2777 u62 62),Z3884⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u71 Z1153 71),Z1895,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z551 u44 44),(R Z1345 u59 59),(R u57 Z2083 57),Z3470⟩,⟨(R u71 Z721 71),Z1487,(R (R Z2430 u107 107) u112 112),Z3759⟩,⟨Z981,(R u65 Z1681 65),Z2820,Z4043⟩⟩,⟨⟨(R u65 Z405 65),Z1202,(R u70 Z1944 70),(R Z3261 u125 125)⟩,⟨Z578,Z1383,Z2161,Z3564⟩,⟨(R u1 Z806 1),Z1553,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3810⟩,⟨Z1022,(R (R Z1742 u66 66) u114 114),(R (R Z2884 u52 52) u64 64),Z4066⟩⟩,⟨⟨Z450,(R u121 Z1252 121),(R u71 Z1993 71),Z3335⟩,⟨Z622,Z1411,(R (R Z2274 u107 107) u112 112),Z3613⟩,⟨(R u50 Z860 50),Z1578,Z2736,Z3841⟩,⟨Z1057,(R (R Z1820 u44 44) u52 52),(R u57 Z2928 57),Z4108⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u7 Z1118 7),Z1869,Z3086⟩,⟨(R Z495 u3 3),Z1312,(R (R Z2059 u72 72) u112 112),Z3413⟩,⟨(R u70 Z676 70),Z1462,Z2336,Z3713⟩,⟨Z929,(R u96 Z1637 96),(R (R Z2801 u114 114) u126 126),Z4017⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1163,(R u6 Z1912 6),Z3242⟩,⟨Z556,Z1365,(R u121 Z2107 121),Z3509⟩,⟨(R u71 Z729 71),(R u96 Z1510 96),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3775⟩,⟨Z986,Z1693,Z2835,Z4047⟩⟩,⟨⟨(R u65 Z412 65),(R u57 Z1220 57),(R u70 Z1950 70),(R u96 Z3299 96)⟩,⟨Z590,Z1390,(R Z2168 u122 122),Z3570⟩,⟨(R u65 Z830 65),(R u96 Z1563 96),Z2691,Z3817⟩,⟨Z1032,Z1746,Z2896,Z4074⟩⟩,⟨⟨Z457,(R u121 Z1260 121),(R u71 Z2000 71),Z3351⟩,⟨(R Z632 u69 69),Z1415,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z873,(R u96 Z1616 96),(R Z2747 u125 125),Z3860⟩,⟨(R u6 Z1076 6),Z1828,(R u121 Z2938 121),Z4118⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u7 Z1130 7),Z1880,Z3098⟩,⟨(R (R Z522 u67 67) u107 107),(R Z1320 u122 122),(R u57 (R u43 Z2067 43) 57),Z3427⟩,⟨(R u7 Z691 7),Z1475,Z2360,Z3721⟩,⟨(R (R Z950 u67 67) u115 115),(R u1 Z1647 1),(R u51 Z2807 51),Z4029⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1187 u8 8) u32 32),(R u6 Z1921 6),Z3247⟩,⟨Z565,Z1371,Z2135,Z3515⟩,⟨Z739,(R u96 Z1519 96),(R u121 Z2531 121),Z3783⟩,⟨Z998,(R u50 Z1705 50),Z2846,Z4054⟩⟩,⟨⟨Z427,(R u57 Z1229 57),(R u7 Z1962 7),Z3318⟩,⟨(R Z602 u5 5),Z1403,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3577⟩,⟨(R u65 Z837 65),(R u96 Z1567 96),(R (R Z2695 u114 114) u115 115),Z3828⟩,⟨Z1039,(R u51 (R u43 Z1754 43) 51),Z2903,Z4079⟩⟩,⟨⟨Z466,Z1271,Z2005,Z3375⟩,⟨(R u6 Z642 6),(R u96 Z1419 96),Z2311,Z3656⟩,⟨(R (R Z895 u66 66) u114 114),(R u96 Z1621 96),(R Z2752 u125 125),Z3864⟩,⟨(R u70 Z1091 70),Z1840,(R (R (R u121 Z2945 121) u122 122) u125 125),Z4122⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u71 Z1146 71),Z1886,(R Z3102 u122 122)⟩,⟨Z528,Z1334,(R u57 (R u43 Z2076 43) 57),Z3445⟩,⟨(R Z709 u47 47),(R Z1479 u125 125),(R (R Z2381 u112 112) u126 126),Z3739⟩,⟨(R Z975 u52 52),(R u65 Z1670 65),(R u51 Z2813 51),Z4034⟩⟩,⟨⟨Z391,(R u96 Z1194 96),(R u70 Z1935 70),Z3257⟩,⟨Z574,Z1375,(R (R Z2143 u44 44) u58 58),Z3546⟩,⟨(R u96 Z771 96),Z1546,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨Z1003,Z1720,(R Z2858 u115 115),(R (R Z4061 u62 62) u126 126)⟩⟩,⟨⟨Z437,(R u57 Z1235 57),(R u7 Z1974 7),Z3327⟩,⟨Z613,(R u96 Z1407 96),Z2265,Z3598⟩,⟨(R u50 Z849 50),Z1572,(R (R Z2721 u49 49) u61 61),Z3835⟩,⟨Z1048,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2908,Z4087⟩⟩,⟨⟨Z474,(R Z1291 u58 58),(R u48 Z2022 48),Z3382⟩,⟨(R u6 Z651 6),Z1428,(R Z2326 u125 125),Z3668⟩,⟨(R u51 Z902 51),(R u96 Z1627 96),(R u50 Z2759 50),Z3880⟩,⟨(R u70 Z1099 70),Z1846,(R (R Z3050 u107 107) u115 115),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4165 u62 62) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1110,Z1851,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u43 Z487 43),Z1301,Z2038,Z3390⟩,⟨(R u70 Z670 70),Z1455,(R u48 Z2331 48),Z3708⟩,⟨(R Z919 u3 3),(R u96 Z1634 96),Z2782,Z3885⟩⟩,⟨⟨(R u71 Z311 71),(R u71 Z1155 71),(R Z1901 u69 69),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z552 u44 44),(R Z1346 u59 59),(R u121 Z2096 121),Z3472⟩,⟨(R u71 Z723 71),(R (R Z1505 u32 32) u62 62),(R (R Z2431 u107 107) u112 112),Z3760⟩,⟨Z982,(R u65 Z1682 65),(R u51 Z2823 51),Z4044⟩⟩,⟨⟨(R u65 Z408 65),(R u96 Z1204 96),(R u70 Z1946 70),(R Z3263 u125 125)⟩,⟨Z579,Z1384,(R Z2164 u122 122),Z3566⟩,⟨(R u65 Z821 65),(R Z1555 u32 32),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3811⟩,⟨(R Z1025 u5 5),(R (R Z1743 u66 66) u114 114),Z2890,Z4068⟩⟩,⟨⟨Z451,(R u121 Z1255 121),(R u71 Z1994 71),Z3337⟩,⟨Z625,(R u96 Z1412 96),Z2276,Z3620⟩,⟨(R u50 Z863 50),Z1579,Z2738,Z3854⟩,⟨(R u6 Z1060 6),(R (R Z1823 u44 44) u52 52),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R (R Z4111 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z161,(R u7 Z1120 7),(R Z1874 u5 5),Z3087⟩,⟨Z501,(R Z1317 u122 122),(R (R Z2061 u72 72) u112 112),Z3417⟩,⟨(R u70 Z677 70),Z1465,(R u48 Z2340 48),Z3716⟩,⟨Z935,(R u96 Z1638 96),(R (R Z2804 u114 114) u126 126),Z4018⟩⟩,⟨⟨Z368,Z1170,(R u6 Z1914 6),Z3243⟩,⟨Z559,Z1368,(R u121 Z2109 121),Z3510⟩,⟨(R u71 Z730 71),Z1512,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3776⟩,⟨Z987,(R u50 Z1696 50),Z2836,Z4048⟩⟩,⟨⟨Z417,(R u57 Z1223 57),(R u70 Z1951 70),(R u96 Z3308 96)⟩,⟨Z596,Z1391,(R u43 Z2185 43),Z3572⟩,⟨(R u65 Z832 65),(R u96 Z1564 96),Z2692,Z3823⟩,⟨Z1034,(R u43 Z1748 43),Z2897,(R (R Z4075 u62 62) u126 126)⟩⟩,⟨⟨Z459,(R u121 Z1261 121),(R u71 Z2002 71),Z3353⟩,⟨Z633,Z1416,Z2303,Z3639⟩,⟨Z876,(R u96 Z1617 96),(R Z2748 u125 125),Z3861⟩,⟨(R u6 Z1077 6),Z1836,(R u121 Z2942 121),Z4119⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u71 Z1139 71),Z1881,(R Z3099 u122 122)⟩,⟨(R (R Z525 u67 67) u107 107),(R Z1321 u122 122),(R u57 Z2070 57),Z3432⟩,⟨(R u7 Z694 7),(R Z1476 u125 125),Z2362,Z3722⟩,⟨Z951,(R u1 Z1649 1),Z2808,(R (R Z4030 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z382 1),Z1190,(R u6 Z1923 6),Z3254⟩,⟨Z566,Z1372,(R (R Z2138 u44 44) u58 58),Z3519⟩,⟨(R u48 Z746 48),(R Z1532 u126 126),(R u121 Z2532 121),Z3784⟩,⟨Z1000,(R u50 Z1707 50),Z2847,Z4058⟩⟩,⟨⟨Z428,(R u57 Z1231 57),(R u7 Z1965 7),Z3319⟩,⟨Z609,Z1404,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3578⟩,⟨Z840,(R u96 Z1569 96),(R (R Z2696 u114 114) u115 115),Z3829⟩,⟨Z1041,(R u51 (R u43 Z1760 43) 51),Z2904,Z4081⟩⟩,⟨⟨(R Z468 u66 66),Z1272,Z2011,Z3376⟩,⟨(R u6 Z644 6),(R u96 Z1420 96),Z2317,Z3661⟩,⟨(R (R Z896 u66 66) u114 114),(R u96 Z1623 96),Z2753,Z3866⟩,⟨(R u70 Z1093 70),Z1841,(R u121 Z3026 121),Z4137⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u71 Z1148 71),Z1889,(R Z3104 u122 122)⟩,⟨Z532,Z1336,(R u57 (R u43 Z2078 43) 57),Z3446⟩,⟨(R u71 Z714 71),(R Z1480 u125 125),Z2422,Z3749⟩,⟨(R Z977 u52 52),(R u65 Z1673 65),(R u51 Z2817 51),Z4036⟩⟩,⟨⟨(R u65 Z396 65),Z1196,(R u70 Z1938 70),(R Z3258 u125 125)⟩,⟨Z575,Z1377,Z2154,Z3550⟩,⟨(R u96 Z777 96),Z1547,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3792⟩,⟨Z1004,Z1721,Z2859,Z4062⟩⟩,⟨⟨Z440,(R u121 Z1246 121),(R u7 Z1977 7),Z3328⟩,⟨Z616,(R u96 Z1408 96),Z2269,Z3602⟩,⟨(R u50 Z854 50),Z1573,(R (R Z2722 u49 49) u61 61),Z3837⟩,⟨(R Z1051 u69 69),(R (R (R Z1797 u67 67) u107 107) u115 115),Z2909,(R (R Z4088 u62 62) u126 126)⟩⟩,⟨⟨(R u43 Z478 43),(R Z1292 u58 58),Z2023,Z3384⟩,⟨(R u70 Z661 70),Z1431,(R Z2327 u125 125),Z3670⟩,⟨(R u51 Z905 51),(R u96 Z1628 96),(R u50 Z2760 50),Z3881⟩,⟨(R u70 Z1100 70),Z1847,Z3052,(R (R Z4160 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4166,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1113 7),Z1852,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u43 Z490 43),Z1303,Z2043,Z3401⟩,⟨(R u70 Z673 70),Z1457,(R u48 Z2333 48),Z3710⟩,⟨Z925,(R u96 Z1635 96),Z2783,Z4015⟩⟩,⟨⟨(R u71 Z312 71),(R u71 Z1156 71),Z1905,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R Z553 u44 44),Z1354,(R u121 Z2098 121),Z3488⟩,⟨(R u71 Z726 71),(R u96 Z1508 96),(R (R Z2433 u107 107) u112 112),Z3762⟩,⟨Z984,(R u65 Z1685 65),(R u51 Z2824 51),Z4045⟩⟩,⟨⟨(R u65 Z409 65),(R u96 Z1207 96),(R u70 Z1947 70),Z3295⟩,⟨Z580,Z1385,(R Z2166 u122 122),Z3568⟩,⟨(R u65 Z824 65),(R u96 Z1561 96),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3813⟩,⟨(R Z1027 u5 5),(R (R Z1744 u66 66) u114 114),Z2892,Z4072⟩⟩,⟨⟨Z453,(R u121 Z1257 121),(R u71 Z1997 71),Z3339⟩,⟨(R Z627 u69 69),(R u96 Z1413 96),(R (R Z2297 u47 47) u61 61),Z3627⟩,⟨(R Z866 u2 2),Z1586,Z2742,Z3858⟩,⟨(R u6 Z1069 6),(R (R Z1824 u44 44) u52 52),(R u121 Z2936 121),Z4112⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u7 Z1127 7),(R Z1875 u5 5),Z3095⟩,⟨Z503,(R Z1318 u122 122),(R (R Z2063 u72 72) u112 112),Z3422⟩,⟨(R u70 Z679 70),Z1466,(R u48 Z2342 48),Z3718⟩,⟨(R (R Z947 u67 67) u115 115),(R u96 Z1639 96),(R (R Z2805 u114 114) u126 126),Z4021⟩⟩,⟨⟨(R u1 Z370 1),Z1176,(R u6 Z1918 6),Z3245⟩,⟨Z560,Z1369,Z2117,Z3512⟩,⟨(R u71 Z732 71),Z1513,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3778⟩,⟨Z990,Z1698,Z2840,Z4049⟩⟩,⟨⟨Z421,(R u57 Z1225 57),Z1952,(R (R Z3311 u112 112) u126 126)⟩,⟨Z599,Z1395,(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3574⟩,⟨(R u65 Z834 65),(R u96 Z1565 96),Z2693,Z3826⟩,⟨Z1035,(R u43 Z1751 43),Z2898,Z4076⟩⟩,⟨⟨Z460,Z1263,(R u71 Z2003 71),Z3372⟩,⟨(R u6 Z635 6),Z1417,Z2304,Z3641⟩,⟨Z882,(R u96 Z1618 96),(R Z2750 u125 125),Z3862⟩,⟨(R u70 Z1086 70),Z1837,(R u121 Z2943 121),Z4120⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u71 Z1142 71),Z1883,(R Z3100 u122 122)⟩,⟨(R (R Z526 u67 67) u107 107),Z1322,(R u57 Z2072 57),Z3437⟩,⟨(R u7 Z697 7),(R Z1477 u125 125),(R (R Z2376 u112 112) u126 126),Z3735⟩,⟨Z952,(R u1 Z1653 1),(R u51 Z2811 51),Z4032⟩⟩,⟨⟨(R u1 Z383 1),(R u96 Z1191 96),(R u6 Z1924 6),Z3255⟩,⟨Z569,Z1373,(R (R Z2140 u44 44) u58 58),Z3521⟩,⟨(R u48 Z752 48),Z1534,(R (R Z2537 u114 114) u115 115),Z3786⟩,⟨Z1001,(R u50 Z1710 50),(R Z2855 u115 115),Z4059⟩⟩,⟨⟨Z431,(R u57 Z1232 57),(R u7 Z1968 7),Z3320⟩,⟨Z610,Z1405,Z2263,Z3579⟩,⟨Z845,(R u96 Z1570 96),(R (R Z2697 u114 114) u115 115),Z3830⟩,⟨Z1043,(R u51 (R u43 Z1763 43) 51),Z2906,Z4085⟩⟩,⟨⟨(R Z469 u66 66),Z1277,(R u48 Z2016 48),Z3378⟩,⟨(R u6 Z648 6),Z1421,(R Z2323 u125 125),Z3663⟩,⟨(R (R Z897 u66 66) u114 114),(R u96 Z1624 96),(R u50 Z2754 50),Z3868⟩,⟨(R u70 Z1095 70),Z1842,(R u121 Z3029 121),(R (R Z4138 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u71 Z1150 71),Z1890,Z3211⟩,⟨Z538,Z1339,(R u57 (R u43 Z2080 43) 57),Z3463⟩,⟨(R u71 Z717 71),Z1481,Z2424,Z3756⟩,⟨Z978,(R u65 Z1676 65),(R u51 Z2818 51),Z4037⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1198 96),(R u70 Z1940 70),(R Z3259 u125 125)⟩,⟨Z576,Z1378,Z2156,Z3551⟩,⟨(R (R Z787 u72 72) u112 112),Z1549,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3803⟩,⟨Z1013,Z1724,(R (R Z2880 u52 52) u64 64),Z4063⟩⟩,⟨⟨(R Z442 u2 2),(R u121 Z1249 121),(R u71 Z1988 71),Z3331⟩,⟨Z618,Z1409,(R (R Z2271 u107 107) u112 112),Z3610⟩,⟨Z856,Z1575,(R (R Z2725 u49 49) u61 61),Z3839⟩,⟨(R Z1053 u69 69),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2910,Z4089⟩⟩,⟨⟨Z480,(R Z1293 u58 58),(R u48 Z2025 48),Z3385⟩,⟨(R u70 Z664 70),Z1440,(R Z2328 u125 125),Z3689⟩,⟨(R u51 Z907 51),(R u96 Z1629 96),(R u50 Z2765 50),Z3882⟩,⟨(R u70 Z1102 70),Z1848,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4167 u62 62) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1116 7),Z1860,Z3083⟩,⟨(R u43 Z493 43),Z1307,Z2049,Z3410⟩,⟨(R u70 Z674 70),Z1460,Z2334,Z3712⟩,⟨Z926,(R u96 Z1636 96),(R (R Z2800 u114 114) u126 126),Z4016⟩⟩,⟨⟨(R u71 Z313 71),Z1158,(R u6 Z1909 6),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z554,Z1356,(R u121 Z2100 121),Z3506⟩,⟨(R u71 Z727 71),(R u96 Z1509 96),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3763⟩,⟨Z985,Z1687,Z2834,(R (R Z4046 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1212 u72 72),(R u70 Z1949 70),(R u96 Z3297 96)⟩,⟨Z586,Z1389,(R Z2167 u122 122),Z3569⟩,⟨(R u65 Z828 65),(R u96 Z1562 96),Z2690,Z3816⟩,⟨Z1031,(R (R Z1745 u66 66) u114 114),Z2895,Z4073⟩⟩,⟨⟨Z454,(R u121 Z1258 121),(R u71 Z1999 71),Z3341⟩,⟨(R Z628 u69 69),(R u96 Z1414 96),(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨Z872,(R u96 Z1615 96),Z2745,Z3859⟩,⟨(R u6 Z1071 6),(R (R Z1825 u44 44) u52 52),(R u121 Z2937 121),Z4114⟩⟩⟩,⟨⟨⟨Z187,(R u7 Z1129 7),(R Z1876 u5 5),Z3096⟩,⟨Z506,(R Z1319 u122 122),Z2064,Z3425⟩,⟨Z686,Z1468,(R Z2354 u62 62),Z3719⟩,⟨(R (R Z949 u67 67) u115 115),(R u1 Z1644 1),Z2806,Z4023⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1184 u8 8) u32 32),(R u6 Z1920 6),Z3246⟩,⟨Z564,Z1370,Z2126,Z3514⟩,⟨Z735,(R u96 Z1518 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3780⟩,⟨Z995,(R u50 Z1701 50),Z2841,Z4052⟩⟩,⟨⟨Z424,(R u57 Z1226 57),Z1958,Z3317⟩,⟨(R Z601 u5 5),(R u96 Z1402 96),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3575⟩,⟨(R u65 Z835 65),(R u96 Z1566 96),(R (R Z2694 u114 114) u115 115),Z3827⟩,⟨Z1037,(R u51 Z1752 51),Z2902,Z4078⟩⟩,⟨⟨Z463,Z1269,(R u71 Z2004 71),Z3373⟩,⟨(R u6 Z638 6),(R u96 Z1418 96),Z2306,Z3652⟩,⟨(R (R Z894 u66 66) u114 114),(R u96 Z1620 96),(R Z2751 u125 125),Z3863⟩,⟨(R u70 Z1089 70),Z1839,(R u121 Z2944 121),(R (R Z4121 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u71 Z1144 71),Z1884,(R Z3101 u122 122)⟩,⟨Z527,Z1330,(R u57 Z2074 57),Z3443⟩,⟨(R u7 Z703 7),(R Z1478 u125 125),(R (R Z2378 u112 112) u126 126),Z3737⟩,⟨(R Z973 u52 52),(R Z1661 u49 49),(R u51 Z2812 51),Z4033⟩⟩,⟨⟨(R u1 Z385 1),Z1193,(R u6 Z1925 6),Z3256⟩,⟨Z572,Z1374,(R (R Z2141 u44 44) u58 58),Z3545⟩,⟨(R (R Z760 u8 8) u32 32),Z1545,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3787⟩,⟨Z1002,(R Z1715 u2 2),(R Z2857 u115 115),Z4060⟩⟩,⟨⟨Z433,(R u57 Z1234 57),(R u7 Z1971 7),Z3321⟩,⟨Z612,(R u96 Z1406 96),Z2264,Z3591⟩,⟨Z847,Z1571,Z2700,Z3833⟩,⟨Z1045,Z1773,Z2907,Z4086⟩⟩,⟨⟨(R Z472 u66 66),Z1281,(R u48 Z2019 48),Z3380⟩,⟨(R u6 Z650 6),Z1425,(R Z2325 u125 125),Z3665⟩,⟨Z898,(R u96 Z1626 96),Z2756,Z3875⟩,⟨(R u70 Z1097 70),Z1845,(R u121 Z3038 121),Z4139⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u71 Z1152 71),Z1892,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R Z550 u44 44),(R Z1344 u59 59),(R u57 Z2081 57),Z3469⟩,⟨(R u71 Z720 71),Z1486,(R (R Z2429 u107 107) u112 112),Z3758⟩,⟨Z979,(R u65 Z1679 65),(R u51 Z2819 51),Z4039⟩⟩,⟨⟨(R u65 Z402 65),(R u96 Z1200 96),(R u70 Z1941 70),(R Z3260 u125 125)⟩,⟨Z577,Z1379,Z2158,Z3563⟩,⟨(R u1 Z795 1),Z1550,(R u51 Z2613 51),Z3805⟩,⟨Z1019,Z1730,(R (R Z2881 u52 52) u64 64),Z4065⟩⟩,⟨⟨(R Z443 u2 2),(R u121 Z1251 121),(R u71 Z1991 71),Z3333⟩,⟨Z619,Z1410,(R (R Z2272 u107 107) u112 112),Z3611⟩,⟨(R u50 Z858 50),Z1576,Z2732,Z3840⟩,⟨(R Z1054 u69 69),Z1799,Z2911,Z4102⟩⟩,⟨⟨(R u43 Z481 43),(R Z1294 u58 58),(R u48 Z2028 48),Z3386⟩,⟨(R u70 Z667 70),(R Z1451 u61 61),Z2329,Z3696⟩,⟨(R u51 Z913 51),(R u96 Z1632 96),(R u50 Z2766 50),Z3883⟩,⟨(R u70 Z1103 70),Z1849,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4163 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
