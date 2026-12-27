import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457315) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 14227767368) (lf 55528894341157) (lf 55528894341157)) (lf 106115557171361) (lf 69825364451407)) (node (node (lf 1433759) (lf 3440987) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 58829979639883) (lf 24025874502)) (node (node (lf 253975) (lf 1089543) (lf 253975) (lf 253975)) (lf 11363464596172608782372) (lf 15101206735) (lf 8523735119)) (node (node (lf 12684894365) (lf 12482723857) (lf 12684894365) (lf 12684894365)) (lf 855787295844221082) (lf 12765570287405265141786) (lf 139104060407996))) (node (node (node (lf 73733) (lf 3522869) (lf 73733) (lf 73733)) (node (lf 385063) (lf 125358956118106) (lf 385063) (lf 385063)) (lf 13624713411) (lf 1843297)) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 1053962173398212802) (lf 1630363545428901930)) (node (node (lf 119309428007063) (lf 14228168788) (lf 119309428007063) (lf 119309428007063)) (lf 3825623063) (lf 14698569923) (lf 16040730801)) (node (node (lf 6375858207) (lf 16643981329) (lf 6375858207) (lf 6375858207)) (lf 106115557187741) (lf 68725987057755) (lf 140204243140798))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 1044931881714614408) (lf 139653681234026) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 97926090784102505085681668) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 106114751783085) (lf 14832771277) (lf 68726792478821)) (node (node (lf 50031738740763) (lf 1105937) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 119311307415701) (lf 1859795)) (node (node (lf 123705863954589) (lf 138548666662936) (lf 123705863954589) (lf 123705863954589)) (lf 9298023808194401697948) (lf 123709890977997) (lf 3383707))) (node (node (node (lf 1679517) (lf 3178833) (lf 1679517) (lf 1679517)) (lf 129205167038635) (lf 5302198343) (lf 1603340847750348836)) (node (node (lf 99516339658901) (lf 3219847) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 14027448523) (lf 139104127639757)) (node (node (lf 1286173) (lf 15033171975) (lf 1286173) (lf 1286173)) (lf 94902964506261946789871642) (lf 1540282755110715414) (lf 136905708339416)) (node (node (lf 3422855203) (lf 119859250413626) (lf 3422855203) (lf 3422855203)) (lf 140200686117039) (lf 8265136760400524181660) (lf 3490067)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227941) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611185315) (lf 15704342600) (lf 11611185315) (lf 11611185315)) (lf 869299194305118368) (lf 123710025195727)) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 12175328519692063703115) (lf 196819963920422)) (node (node (lf 86871553228934) (lf 1187973) (lf 86871553228934) (lf 86871553228934)) (lf 11363464596172608667668) (lf 696403) (lf 16040943823)) (node (node (lf 14832607389) (lf 589841) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 1122437) (lf 3473719) (lf 1122437) (lf 1122437)) (node (lf 12416589991) (lf 139652607492186) (lf 12416589991) (lf 12416589991)) (lf 8338874188302428700867) (lf 1585320401457250336)) (node (node (lf 5570256915) (lf 3539303) (lf 5570256915) (lf 5570256915)) (lf 91277957943850287122169894) (lf 5436448837) (lf 130307900334251)) (node (node (lf 101715094446217) (lf 15033475168) (lf 101715094446217) (lf 101715094446217)) (lf 4228276263) (lf 51132995625029) (lf 15638077617)) (node (node (lf 10671579287) (lf 17046683665) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 68725718605901) (lf 3187075))) (node (node (node (lf 237585) (lf 3490115) (lf 237585) (lf 237585)) (lf 1400875) (lf 125907840311491) (lf 1013430876934635680)) (node (node (lf 46732801122323) (lf 3473779) (lf 46732801122323) (lf 46732801122323)) (lf 12953460909) (lf 15906611405) (lf 68726792478765)) (node (node (lf 102815008792731) (lf 12080021511) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 990910679573217428) (lf 17114800375)) (node (node (lf 106113677893785) (lf 12080185396) (lf 106113677893785) (lf 106113677893785)) (lf 1564735) (lf 139103053766869) (lf 3178765))) (node (node (node (lf 385041) (lf 3391829) (lf 385041) (lf 385041)) (lf 129205167022243) (lf 13356253318) (lf 128108474425509)) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12148170899) (lf 14966972619) (lf 15906676909)) (node (node (lf 6241361947) (lf 15704342535) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 136904298930329) (lf 136904768684216)) (node (node (lf 10699336765825203077155) (lf 136351925076026) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 864796144299262110) (lf 9298167940976408625308) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 119860995244116) (lf 125906229436579) (lf 125906229436579)) (lf 1597507) (lf 140202833862815)) (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 129206375243971) (lf 2040041)) (node (node (lf 18143619768329) (lf 12080685108) (lf 18143619768329) (lf 18143619768329)) (lf 103916265447573) (lf 745555) (lf 140203773485263)) (node (node (lf 2214846487) (lf 14630469649) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 999920078253867210) (lf 1720444884026638398))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 11879620745) (lf 138553498501216) (lf 11879620745) (lf 11879620745)) (lf 55530236715075) (lf 123710025179345)) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 7315497029) (lf 131407411765419)) (node (node (lf 7969714099905612644488) (lf 15704563818) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396149973103820838) (lf 1531274456545771588) (lf 130857723101360)) (node (node (lf 14966579351) (lf 12886147096) (lf 14966579351) (lf 14966579351)) (lf 106115557138589) (lf 53332555767837) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3375433) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831861283) (lf 1026932878448541828) (lf 15772442819)) (node (node (lf 46732801187861) (lf 3375481) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 6376005711) (lf 13429788191944845393964)) (node (node (lf 120409073885339) (lf 1572871) (lf 120409073885339) (lf 120409073885339)) (lf 12953526425) (lf 6376022087) (lf 25233924152)) (node (node (lf 7084274890716363292816) (lf 125356405981236) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 123709890928845) (lf 3293453))) (node (node (node (lf 647215) (lf 3359063) (lf 647215) (lf 647215)) (lf 1053944579064422562) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 7822230220957885309060) (lf 3359103) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1482805) (lf 16040845519) (lf 139104127590573)) (node (node (lf 4093878293) (lf 16912449543) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 136354476007576) (lf 208915598770236)) (node (node (lf 11476983971) (lf 14228652116) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 69825498701915) (lf 3522841)))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 136353669906516) (lf 125906229502117) (lf 125906229502117)) (lf 5033746499) (lf 1008928926708908190)) (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 10330428900450345598984) (lf 1572997) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 828761849185206420) (lf 6107586579) (lf 16040960209)) (node (node (lf 4228112411) (lf 15301640209) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 999919527894007962) (lf 140204310257855))) (node (node (node (lf 581639) (lf 3178813) (lf 581639) (lf 581639)) (node (lf 15637881009) (lf 138553766936676) (lf 15637881009) (lf 15637881009)) (lf 46734412161093) (lf 123709890961569)) (node (node (lf 14161207443) (lf 3342701) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 7969822190145161560200) (lf 16912523388) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1515577) (lf 121510599237843) (lf 24830951474)) (node (node (lf 53328528793625) (lf 123155503644696) (lf 53328528793625) (lf 53328528793625)) (lf 139100905971885) (lf 68725718556701) (lf 3449251))) (node (node (node (lf 1286277) (lf 3162443) (lf 1286277) (lf 1286277)) (lf 102816082665643) (lf 1630279) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 3473785) (lf 117108257235091) (lf 117108257235091)) (lf 3557187603) (lf 7449731147) (lf 15906726061)) (node (node (lf 120409073868947) (lf 14227767303) (lf 120409073868947) (lf 120409073868947)) (lf 1116998273120764056) (lf 188022797254726) (lf 25233924152)) (node (node (lf 8265006124671490523280) (lf 139650057355316) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 11732696719070832476190) (lf 139103322218653) (lf 3244303))) (node (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 1477224663142154248) (lf 1044961022799544484)) (node (node (lf 2080579607) (lf 3473791) (lf 2080579607) (lf 2080579607)) (lf 29140480991253) (lf 53331750395977) (lf 7449960527)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 105015911276699) (lf 50033349713947) (lf 1711436585126035516)) (node (node (lf 15235113123) (lf 15705047146) (lf 15235113123) (lf 15235113123)) (lf 106115691389105) (lf 69825498701903) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3522851) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 14630469704) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 106115557105825) (lf 69825364451359)) (node (node (lf 1695903) (lf 3490139) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 58829979607107) (lf 24025874470)) (node (node (lf 87421443301523) (lf 1106053) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608782356) (lf 15101206733) (lf 8523735087)) (node (node (lf 14832378013) (lf 12483436602) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 122610379350219) (lf 139104060407996))) (node (node (node (lf 172037) (lf 3359031) (lf 172037) (lf 172037)) (node (lf 11745419427) (lf 128657491050586) (lf 11745419427) (lf 11745419427)) (lf 15235326147) (lf 53332690051153)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 1679437) (lf 131407546245347)) (node (node (lf 88520954912905) (lf 14630469637) (lf 88520954912905) (lf 88520954912905)) (lf 4228325415) (lf 14698569875) (lf 15906709713)) (node (node (lf 10805829787) (lf 16644186232) (lf 10805829787) (lf 10805829787)) (lf 139101174472891) (lf 53332555816989) (lf 140203706269886))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1044936279761125512) (lf 138555109113976) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 97926681079912863791333380) (lf 1013431976714764448)) (node (node (lf 29138736029715) (lf 3359091) (lf 29138736029715) (lf 29138736029715)) (lf 11879702701) (lf 15906513101) (lf 59930565189709)) (node (node (lf 50031738707987) (lf 1187975) (lf 50031738707987) (lf 50031738707987)) (lf 1405189058262892568) (lf 121510330671253) (lf 1859763)) (node (node (lf 106113677910169) (lf 139648178307096) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401632412) (lf 139103322218715) (lf 3178761))) (node (node (node (lf 1679533) (lf 3211601) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 598087) (lf 1603340847750348836)) (node (node (lf 117108525703317) (lf 3375485) (lf 117108525703317) (lf 117108525703317)) (lf 3959840787) (lf 14027448519) (lf 139104127639725)) (node (node (lf 2214830107) (lf 15033491552) (lf 2214830107) (lf 2214830107)) (lf 11584834534455804051498) (lf 136904298930389) (lf 136905708339384)) (node (node (lf 2886000675) (lf 123157785346106) (lf 2886000675) (lf 2886000675)) (lf 140200686117023) (lf 9298167940976811344028) (lf 3178773)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 16643981384) (lf 12148056227) (lf 12148056227)) (lf 869299194305052832) (lf 140202833862875)) (node (node (lf 139273) (lf 3375457) (lf 139273) (lf 139273)) (lf 12685025453) (lf 120410416455883) (lf 16712016101)) (node (node (lf 1253401) (lf 10200743941) (lf 1253401) (lf 1253401)) (lf 101716973740181) (lf 6107603027) (lf 16040943791)) (node (node (lf 8117414157133615939732) (lf 1187912) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 122610245066955) (lf 210015244632158))) (node (node (node (lf 1220741) (lf 3506487) (lf 1220741) (lf 1220741)) (node (lf 15637880999) (lf 125359358771296) (lf 15637880999) (lf 15637880999)) (lf 1613893) (lf 1585320401323032608)) (node (node (lf 82814444134824463330082835) (lf 3391851) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702699) (lf 6241787981) (lf 130307900137643)) (node (node (lf 119307280490633) (lf 15301640197) (lf 119307280490633) (lf 119307280490633)) (lf 4228276247) (lf 51132995624981) (lf 130857723298000)) (node (node (lf 12819095707) (lf 17046839422) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 68725718605853) (lf 3195139))) (node (node (node (lf 368657) (lf 3178821) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 125908377182403) (lf 15772459235)) (node (node (lf 29139004497941) (lf 3506547) (lf 29139004497941) (lf 29139004497941)) (lf 1450157) (lf 8707854109071898132676) (lf 68726792429645)) (node (node (lf 120407194837147) (lf 12080701492) (lf 120407194837147) (lf 120407194837147)) (lf 12416622745) (lf 972894631594852500) (lf 17047683319)) (node (node (lf 123705863938201) (lf 116560312827956) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 121510733455517) (lf 3195149))) (node (node (node (lf 647185) (lf 3424597) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 13826056326) (lf 130307497681093)) (node (node (lf 7822122132367603810436) (lf 3473789) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824099) (lf 16040714443) (lf 16980484301)) (node (node (lf 2214830101) (lf 15704580202) (lf 2214830101) (lf 2214830101)) (lf 11584834533905444192282) (lf 136354476007636) (lf 2072701)) (node (node (lf 11208532131) (lf 138550948364346) (lf 11208532131) (lf 11208532131)) (lf 1144019871287689390) (lf 1826911) (lf 3375385)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 123159530176596) (lf 12148121765) (lf 12148121765)) (lf 4765294659) (lf 140202699612367)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 129207314784459) (lf 1925227)) (node (node (lf 18143619751945) (lf 12482723845) (lf 18143619751945) (lf 18143619751945)) (lf 103915996881045) (lf 680003) (lf 140203773485231)) (node (node (lf 4228128799) (lf 14630920282) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 999920078253867162) (lf 1720444884026638398))) (node (node (node (lf 73735) (lf 3391803) (lf 73735) (lf 73735)) (node (lf 15637815461) (lf 139653010145376) (lf 15637815461) (lf 15637815461)) (lf 46734412128323) (lf 123710025179297)) (node (node (lf 14161191059) (lf 3195245) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 7315628109) (lf 129207851638955)) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973103820822) (lf 1531274456545771540) (lf 130857454665904)) (node (node (lf 14966841503) (lf 10201137176) (lf 14966841503) (lf 14966841503)) (lf 139101174472885) (lf 68725987057741) (lf 3326211))) (node (node (node (lf 1286289) (lf 3408201) (lf 1286289) (lf 1286289)) (lf 10994520702001000833058) (lf 1026937276495052932) (lf 15772442787)) (node (node (lf 83417800140907063963435012) (lf 3408249) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 434227) (lf 7449747535) (lf 15906726117)) (node (node (lf 102815008776339) (lf 1572999) (lf 102815008776339) (lf 102815008776339)) (lf 16711688377) (lf 6376022039) (lf 25233924152)) (node (node (lf 8264866511433774596240) (lf 128654940913716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705567) (lf 139103322218709) (lf 3326221))) (node (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (lf 31339638579221) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 6241361941) (lf 16912539772) (lf 6241361941) (lf 6241361941)) (lf 103916399648923) (lf 1794139) (lf 208915598639164)) (node (node (lf 12013854883) (lf 14631305306) (lf 12013854883) (lf 12013854883)) (lf 106115691421881) (lf 6510338127) (lf 3162395)))) (node (node (node (node (lf 1597603) (lf 3424565) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 138552693194836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5570617411) (lf 1144037465621479582)) (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 129207314768067) (lf 1630363545496281162)) (node (node (lf 10330428900450345582600) (lf 589829) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 846776247694688404) (lf 14698586323) (lf 16040960177)) (node (node (lf 6375596059) (lf 15302008932) (lf 6375596059) (lf 6375596059)) (lf 11658900734477227884572) (lf 1810525) (lf 140203773386943))) (node (node (node (lf 1122439) (lf 3277117) (lf 1122439) (lf 1122439)) (node (lf 15637880969) (lf 139653278580836) (lf 15637880969) (lf 15637880969)) (lf 55530505183301) (lf 123709890896033)) (node (node (lf 12013756563) (lf 3162479) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (lf 3825639449) (lf 121510330785941) (lf 2023651)) (node (node (lf 53328528777241) (lf 125354526933016) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971869) (lf 105180088500219139439820828) (lf 3482023))) (node (node (node (lf 1417349) (lf 3195211) (lf 1417349) (lf 1417349)) (lf 129204361732267) (lf 4899528771) (lf 195720318328900)) (node (node (lf 99516339626131) (lf 3506553) (lf 99516339626131) (lf 99516339626131)) (lf 483379) (lf 6375989319) (lf 139104127639781)) (node (node (lf 837756402579759250) (lf 14228185172) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 188022797254678) (lf 136905775456473)) (node (node (lf 1335331) (lf 12886425658) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 139103053717709) (lf 3260687))) (node (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (lf 4094009381) (lf 1477224663142137864) (lf 1062975421309026468)) (node (node (lf 2080579607) (lf 3506559) (lf 2080579607) (lf 2080579607)) (lf 33538930286629) (lf 12396576851988690042896) (lf 7449960495)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 12765570287955625001034) (lf 16980476124)) (node (node (lf 8338730055520019054755) (lf 16644571256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691389089) (lf 69825498701855) (lf 3277089))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 286727) (lf 286727)) (node (lf 10773348923200854310916) (lf 15033172040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 7121298999747529801888) (lf 8523604047)) (node (node (lf 1695919) (lf 3277149) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 12175256455500821782594) (lf 196819963920422)) (node (node (lf 83573018345606) (lf 1187845) (lf 83573018345606) (lf 83573018345606)) (lf 11363446580124630417428) (lf 1008921229322190992) (lf 13503584176538449985582)) (node (node (lf 12684861589) (lf 1572881) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 122610379350171) (lf 139104060407996))) (node (node (node (lf 303109) (lf 3408183) (lf 303109) (lf 303109)) (node (lf 95668720124038) (lf 136354072559706) (lf 95668720124038) (lf 95668720124038)) (lf 14161633475) (lf 1585320401457348688)) (node (node (lf 3422740499) (lf 3457383) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 5167996997) (lf 131407546245323)) (node (node (lf 101715631349909) (lf 14630821978) (lf 101715631349909) (lf 101715631349909)) (lf 4228325399) (lf 981901281160872082) (lf 15906709681)) (node (node (lf 12819112095) (lf 16912449553) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 68725718605909) (lf 1148553160883421374))) (node (node (node (lf 9740205138888510980100) (lf 3359043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044936280432230536) (lf 139654620758136) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 97926681115943859833552900) (lf 1013431976714698912)) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (lf 1450159) (lf 14832738501) (lf 59930565189677)) (node (node (lf 10404224882845128286226) (lf 10200743943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953526453) (lf 990910679573217476) (lf 1728691)) (node (node (lf 123705863954585) (lf 102266661453876) (lf 123705863954585) (lf 123705863954585)) (lf 9298010295745849426076) (lf 123709890977949) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3342673) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204361715875) (lf 581699) (lf 130307766132963)) (node (node (lf 117110136316053) (lf 3391869) (lf 117110136316053) (lf 117110136316053)) (lf 12550840499) (lf 14966989007) (lf 16980484325)) (node (node (lf 1946378261) (lf 15301640199) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051482) (lf 123709622493337) (lf 136905708208312)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 9298167940976811278492) (lf 3195157)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 16912449608) (lf 15369281699) (lf 15369281699)) (lf 869299194036617376) (lf 123710025195679)) (node (node (lf 270353) (lf 3408225) (lf 270353) (lf 270353)) (lf 15906250925) (lf 129206509478091) (lf 1908965)) (node (node (lf 18143619768341) (lf 10201636888) (lf 18143619768341) (lf 18143619768341)) (lf 103915996995733) (lf 5704933443) (lf 17114718415)) (node (node (lf 1302559) (lf 14227767313) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 122610245001371) (lf 210015244632126))) (node (node (node (lf 1351813) (lf 3522871) (lf 1351813) (lf 1351813)) (node (lf 15637733513) (lf 128657893703776) (lf 15637733513) (lf 15637733513)) (lf 42336097181763) (lf 123710025212121)) (node (node (lf 10134659219) (lf 3441003) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 7315529805) (lf 131407411962059)) (node (node (lf 119309428007061) (lf 15301910628) (lf 119309428007061) (lf 119309428007061)) (lf 3422871575) (lf 46734814781461) (lf 130857723297968)) (node (node (lf 14966579355) (lf 98966247473176) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 53332555767885) (lf 3219847))) (node (node (node (lf 630801) (lf 3195205) (lf 630801) (lf 630801)) (lf 58827026554915) (lf 125908377247941) (lf 15369789635)) (node (node (lf 46731190542357) (lf 3539315) (lf 46731190542357) (lf 46731190542357)) (lf 12953460909) (lf 1695823) (lf 68726792429613)) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (lf 16711622837) (lf 990909030104334484) (lf 2039929)) (node (node (lf 123708011454621) (lf 119858847760436) (lf 123708011454621) (lf 123708011454621)) (lf 4228341791) (lf 139103053766861) (lf 3244301))) (node (node (node (lf 253959) (lf 3473749) (lf 253959) (lf 253959)) (lf 1053937981860438178) (lf 44535120453701) (lf 125909316706469)) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12550824083) (lf 14966972615) (lf 16980484269)) (node (node (lf 4093911069) (lf 16643981319) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 123159866671256) (lf 68726792364093)) (node (node (lf 11476967587) (lf 139650460008506) (lf 11476967587) (lf 11476967587)) (lf 1144019871287689374) (lf 6510338139) (lf 3408153)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 15369347237) (lf 125358553464916) (lf 15369347237) (lf 15369347237)) (lf 5033730115) (lf 140202699612319)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 120410416439491) (lf 61030211084363)) (node (node (lf 10330428900450345598996) (lf 12483338298) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846777897163571364) (lf 679955) (lf 1144045712696787118)) (node (node (lf 6375612447) (lf 15033171985) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 999920078253801626) (lf 140204310388959))) (node (node (node (lf 188423) (lf 3440955) (lf 188423) (lf 188423)) (node (lf 15637880997) (lf 128658162139236) (lf 15637880997) (lf 15637880997)) (lf 55530505150531) (lf 123710025113761)) (node (node (lf 10403111059) (lf 3244397) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 100344827939109294114947140) (lf 1071986469458690250)) (node (node (lf 7969822186296669536392) (lf 16644087928) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1396146674166186006) (lf 1531270608053633044) (lf 129757943038128)) (node (node (lf 8191210140627843104918) (lf 116558433779736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472877) (lf 68725987057693) (lf 3350935))) (node (node (node (lf 1417361) (lf 3457353) (lf 1417361) (lf 1417361)) (lf 10994736874783114616866) (lf 8412670172895966150788) (lf 1053967672365564066)) (node (node (lf 83418980732527781374738436) (lf 3424633) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 5302214727) (lf 16980484331)) (node (node (lf 120407194820755) (lf 589831) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 5570617367) (lf 25233924152)) (node (node (lf 8265006124671624773776) (lf 136351522422836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8523341871) (lf 123709890928797) (lf 3162383))) (node (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 1477224663142154308) (lf 1062977070778040516)) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (lf 33538661834789) (lf 1712209) (lf 1957999)) (node (node (lf 6241624093) (lf 17046683655) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 15235080355) (lf 15033958496) (lf 15235080355) (lf 15235080355)) (lf 106115691421873) (lf 8523620447) (lf 3195163)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 139652204838996) (lf 1368103) (lf 1368103)) (lf 11880072519325024026691) (lf 1144037465621381278)) (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 981897982156300482) (lf 1630363545496281130)) (node (node (lf 101715094462613) (lf 1089608) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 14295916739) (lf 16040927441)) (node (node (lf 4228112407) (lf 15704342545) (lf 4228112407) (lf 4228112407)) (lf 106115557187765) (lf 53332555817045) (lf 140204243271902))) (node (node (node (lf 1237127) (lf 3309885) (lf 1237127) (lf 1237127)) (node (lf 828759099600830600) (lf 136355146301546) (lf 828759099600830600) (lf 828759099600830600)) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 14161240211) (lf 3285391) (lf 14161240211) (lf 14161240211)) (lf 16040583343) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 32437673631771) (lf 17046741118) (lf 32437673631771) (lf 32437673631771)) (lf 8120639541) (lf 121510599237829) (lf 2023635)) (node (node (lf 10625473221738958618640) (lf 128653061865496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 7084401006900703232156) (lf 105181121531399715726917660) (lf 3514795))) (node (node (node (lf 1679493) (lf 3342667) (lf 1679493) (lf 1679493)) (lf 102815948431523) (lf 4899528771) (lf 195720318328868)) (node (node (lf 117108525670547) (lf 3539321) (lf 117108525670547) (lf 117108525670547)) (lf 417827) (lf 7449731143) (lf 130307900350669)) (node (node (lf 981871590655615122) (lf 14630469639) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399019) (lf 188021991850006) (lf 136905775325369)) (node (node (lf 2617548835) (lf 12482838586) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 139103053717661) (lf 3293455))) (node (node (node (lf 1433735) (lf 3359067) (lf 1433735) (lf 1433735)) (lf 7315234853) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 204823) (lf 3539327) (lf 204823) (lf 204823)) (lf 33538930286613) (lf 12396644407632502292496) (lf 69826438324303)) (node (node (lf 14832345243) (lf 12080021521) (lf 14832345243) (lf 14832345243)) (lf 102816351084699) (lf 12765570287955625000986) (lf 16980476092)) (node (node (lf 1351717) (lf 16913006716) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 8523604059) (lf 3359011))))) (node (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 10773348927599370608644) (lf 15301640264) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 869299194305118384) (lf 8523603999)) (node (node (lf 927837191354318982) (lf 3342685) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218155) (lf 12175328513094859710530) (lf 24025546790)) (node (node (lf 86871620378758) (lf 1089553) (lf 86871620378758) (lf 86871620378758)) (lf 11363464594523139899412) (lf 1728595) (lf 17114718443)) (node (node (lf 14832345237) (lf 1573009) (lf 14832345237) (lf 14832345237)) (lf 855786745484361882) (lf 121510733439179) (lf 2089087))) (node (node (node (lf 565253) (lf 3424567) (lf 565253) (lf 565253)) (node (lf 15637733541) (lf 138553095848026) (lf 15637733541) (lf 15637733541)) (lf 15235375299) (lf 1585320401457348640)) (node (node (lf 5570224147) (lf 3506535) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 7315497035) (lf 131407546245291)) (node (node (lf 119307817394325) (lf 15033171973) (lf 119307817394325) (lf 119307817394325)) (lf 3825524759) (lf 1744981) (lf 15906513073)) (node (node (lf 14966595743) (lf 16912621692) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 51133398294557) (lf 3162371))) (node (node (node (lf 684626317392527492) (lf 3391811) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1044936280432214152) (lf 139654889193596) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 117111747289283) (lf 1013431976446263456)) (node (node (lf 46731190509587) (lf 3424627) (lf 46731190509587) (lf 46731190509587)) (lf 12953460911) (lf 15906480325) (lf 68726792478797)) (node (node (lf 10404368998033204142098) (lf 10201653272) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288703129) (lf 8117540287063797563540) (lf 135255098540210)) (node (node (lf 123708011454623) (lf 12886376500) (lf 123708011454623) (lf 123708011454623)) (lf 9298023808193998979228) (lf 121510733455565) (lf 3227913))) (node (node (node (lf 253969) (lf 3375445) (lf 253969) (lf 253969)) (lf 129205167055019) (lf 647239) (lf 128108474425541)) (node (node (lf 117110136348821) (lf 3416479) (lf 117110136348821) (lf 117110136348821)) (lf 12148170915) (lf 16040730831) (lf 15906676941)) (node (node (lf 4093878299) (lf 15301927012) (lf 4093878299) (lf 4093878299)) (lf 11584834534455803985946) (lf 136903762026649) (lf 1121531562716496056)) (node (node (lf 3422904355) (lf 128655343566906) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 9298154428528259072156) (lf 3227925)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 17046683720) (lf 125905692565667) (lf 125905692565667)) (lf 869298094524989600) (lf 140202833862863)) (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (lf 12684992677) (lf 120410282221763) (lf 16712016101)) (node (node (lf 13745439023113) (lf 12080021509) (lf 13745439023113) (lf 13745439023113)) (lf 99517816152213) (lf 5704933395) (lf 17114718383)) (node (node (lf 2214846491) (lf 14228267092) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 120410684874907) (lf 210015244501054))) (node (node (node (lf 1613957) (lf 3309881) (lf 1613957) (lf 1613957)) (node (lf 12416589989) (lf 136354475212896) (lf 12416589989) (lf 12416589989)) (lf 46734143692867) (lf 123710025212113)) (node (node (lf 10403094675) (lf 3457387) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 6241755205) (lf 131407411962027)) (node (node (lf 6789122479188201341064) (lf 15704342533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228177943) (lf 51132995510293) (lf 1071986469257216176)) (node (node (lf 12819095703) (lf 102264782405656) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 68725987057749) (lf 3227907))) (node (node (node (lf 630813) (lf 3342661) (lf 630813) (lf 630813)) (lf 58827831894059) (lf 954875284410613892) (lf 15369789603)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (lf 1581233) (lf 5436465223) (lf 13429720636300764741676)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 990910679573102740) (lf 3080313)) (node (node (lf 123708011454617) (lf 123157382692916) (lf 123708011454617) (lf 123708011454617)) (lf 8523341883) (lf 139103053766813) (lf 3260685))) (node (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (lf 1053944579064430763) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 837768498751226002) (lf 16040714439) (lf 139104127590605)) (node (node (lf 6241394717) (lf 16644104312) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 136354006204568) (lf 208915598770268)) (node (node (lf 15235063971) (lf 1572936) (lf 15235063971) (lf 15235063971)) (lf 1144019871287591070) (lf 53332690034767) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 128657088397396) (lf 15369412773) (lf 15369412773)) (lf 5570601027) (lf 1144037465621479630)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 129206509461699) (lf 61030211084331)) (node (node (lf 10330428896601853558792) (lf 1572869) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163571348) (lf 6107586627) (lf 16040960233)) (node (node (lf 2080595991) (lf 15033573472) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 990912328639266970) (lf 140204310388927))) (node (node (node (lf 319495) (lf 3522875) (lf 319495) (lf 319495)) (node (lf 15637717129) (lf 136354743648356) (lf 15637717129) (lf 15637717129)) (lf 55531042021443) (lf 123709890961617)) (node (node (lf 12013723795) (lf 3309933) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 7969822190145161576584) (lf 16912449541) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1396149972701069334) (lf 1531274456545656852) (lf 679987)) (node (node (lf 1318945) (lf 119856968712216) (lf 1318945) (lf 1318945)) (lf 139101174472861) (lf 68725718556749) (lf 3416479))) (node (node (node (lf 1679505) (lf 3490121) (lf 1679505) (lf 1679505)) (lf 10994736881380318609451) (lf 1026937276964839556) (lf 1876069)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 6375989323) (lf 15906726093)) (node (node (lf 120409073901723) (lf 1105992) (lf 120409073901723) (lf 120409073901723)) (lf 16711622809) (lf 6375923735) (lf 25233924152)) (node (node (lf 8265006124671624741008) (lf 138550545711156) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 8523341855) (lf 139103322218701) (lf 3211535))) (node (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (lf 4094009387) (lf 1477220814650114056) (lf 1062977070778040484)) (node (node (lf 1677910035) (lf 3441023) (lf 1677910035) (lf 1677910035)) (lf 33538661834773) (lf 53331750412361) (lf 8523735147)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 105015911276715) (lf 51133398278171) (lf 1711436585126035516)) (node (node (lf 12013887651) (lf 15302393956) (lf 12013887651) (lf 12013887651)) (lf 106115691421857) (lf 6510338079) (lf 3244315)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 123159932829786) (lf 319523) (lf 319523)) (lf 13356277955) (lf 1144036915530023070)) (node (node (lf 3422724115) (lf 3359079) (lf 3422724115) (lf 3422724115)) (lf 4228243499) (lf 1053955576194228418) (lf 1630362445917274154)) (node (node (lf 119307817394327) (lf 14227767301) (lf 119307817394327) (lf 119307817394327)) (lf 4228325427) (lf 14295916691) (lf 16040927409)) (node (node (lf 6375596055) (lf 15704662122) (lf 6375596055) (lf 6375596055)) (lf 106115557187757) (lf 53332555817037) (lf 140204243271870))) (node (node (node (lf 1368199) (lf 3162431) (lf 1368199) (lf 1368199)) (node (lf 1044936280432230564) (lf 138554169589866) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 55531042086981) (lf 1013431976714764496)) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715651750) (lf 14027432133) (lf 1941613)) (node (node (lf 50031738724379) (lf 1187847) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 121510599237781) (lf 2023603)) (node (node (lf 106113677910173) (lf 136349643374616) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697964) (lf 123709890978005) (lf 3547567))) (node (node (node (lf 1417373) (lf 3457357) (lf 1417373) (lf 1417373)) (lf 129204227498147) (lf 5302198343) (lf 195719848296484)) (node (node (lf 117110136283283) (lf 3187075) (lf 117110136283283) (lf 117110136283283)) (lf 417811) (lf 7449862223) (lf 130307900350637)) (node (node (lf 981886983952629915) (lf 14630838362) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064487963) (lf 188022797156374) (lf 136904835801273)) (node (node (lf 2885984291) (lf 116560715481146) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 9298167940976811344076) (lf 3326223))) (node (node (node (lf 1695879) (lf 3391835) (lf 1695879) (lf 1695879)) (lf 7315365933) (lf 58829979623499) (lf 7449665575)) (node (node (lf 188435) (lf 1105925) (lf 188435) (lf 188435)) (lf 33538661720085) (lf 14027448525) (lf 69826438324271)) (node (node (lf 10805813397) (lf 12080783412) (lf 10805813397) (lf 10805813397)) (lf 855787295844221098) (lf 12765570287955624935450) (lf 16980345020)) (node (node (lf 55528894275619) (lf 17047224446) (lf 55528894275619) (lf 55528894275619)) (lf 106115557171377) (lf 6376087583) (lf 3391779))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227c5c64b2981960c0a527c0cf16511a1644b81fd012a024432d898b087a263c34289a3181a0ce411e833900ee250c112833d067e07cc4bf8a4f12f530360fe898b087a263c34289a3012a02443aa88d10f82227c606823d043a2d7a606c99f03fa262c21e898f0d0a268c3aa88d10f82227c43888230862195c04b809500ae01545c686f50e621bcc5af86f903fa303c1e48c0d068a0d444bf897b05a620a41994c0f8cfe1bdc4d586f90dea24fc48280890f4617ac54f855e981b01dc03a83c907d230344bf83a905ca1dfc29f831a981b24fc482808905a62a7c1994c0b868a261a414c93f120a022407a80f915311a1604b80950122159c348897b0e66090412384630dea087419c834d0d0a25fc45282d301fa1eec414833498130b544c147c98f920142603c33d0ea530161a087529807296446a4c0187be102a5ffc509019e14ca5fec43d0cb52fee21e87a9979e196a3d3c7a90f4d2fe6231855897ef0cfc3aa4bf58712103c4c34bf391b62bf42994bf191d21ee446a875295f310f432d8af90a612fbe12582510afa15ec09f8143090611fc535485991be21621e0c421097211521dfc3c100be0efa5f6c51b0b252c6e5f58aff0dd62c6a5f5c77f0efa17745b148f18ee6238c3e088f114bd2d962818b6495ff0edc57f4be9898612fc33a4be597ca2f9e2eb86ef0ef52f96591877b0efa176457f4be3955612725f0c4c900ca17643794bdf898a113a5eec4c508a92f6602a8057012e1bcc39a4bd597aa1bbc3788bd897b72f5437686eb17b329dc0328bd7876e1dfa5eac77b0efa0ed453bc5cf14ed2f4e27584e10e652b36566891e9693060c2648b4897a30b3c2034bcf95461d3a5e6c2bb04892f2e469874e979323dc5e3cb430e9d2f16460885497871afc33a4bc1879e2d725dfc92f0d8224aa5decaf311a52eee43787bd8ea21ef446d4bb9851e01925dbc34f0ec52ed6579853697671f044788792976314d45d7c867175b1f04461873897571dbc5d4cae911c52e9e3838aac974b23a43b74ba38f8223c45ae4ba18bea2d745cfcad50ab12e7646b887497372a1c2ac4b9991e621c25cbcabb11292e565b3892a97271cec5c8c2170d1a19da5c7c6ed07721df25c6c4630d012e2e32587469713009401182d316052e1e10b868d170b192c369867696a313445a84b83868a2cda5c0c34516152c86013802316412dfe172839d06291f7e1a282cf08091ed603987b50fbd2df61c7836496f71d0c35b4b7982b216625bbc7370a692dd6380878a96e70b4c1824b7187521e0a5b7c6e700c92db6574889496d72d843b94b6995f62ae25b3c027004a197a5b2c6e70e692d8e3758b4896c3295c40d4b5f88c61a1a5aec5f50f1d2d6e574888a96b30ae40434b578f72223a53cca7911e12d562d0862696a717e43148b5189a61e2a5a7c3490ec92d3647388189697239c44b4b498dda01925a3c8930fdd2b4e569878c968b1bdc3444b438f7223523f9c8df0fe52d060d983ee967f1e3c26f878c967b0b941c04b3b80e6051c3eb87f591c21fd259cc55909ba1e2a59bc2cf08192cd61d4838096670c4c33d4b31804e008c5944b2f8e1a2cb62808730965711340324b298a1214d2593c739102e23cc4614b25888e1512591c6f100c92c862d78536963f0d4c3b14b1d859e102a58dc5db0ef52c663b98b1791a62c5647388e4959b009c0118acc96270f7c5304b118be21e3a587c3a90ef92c36563882296170b3c20748218a3616fc2c947bf8f7e2082584c353059e0912583c7c111e21e32582c6e50e692c0e56183049603234c3a94aff876a019257ec7bd10dd2bee29a8af9913623044364af790de2bd6449881e95e7239c4344af18dca1df2577c345042e08fa576c78d15d72344574c8f311e12b9e3408ae595762342571c027004a197c551875495c316843b94adf88c21a0256ec78d15b72b1c47848318f8220c256cc02500460c1242bc7bd10ad2b5e233855909be1a0256ac87515a7235c47b4ad186921d8a567c46308ed2b362858534959721543dd8ac991b21d52563c7c1158b23443aa4ac38eaa2a86550881895830ecc2074abf87661df255ec2d5071e0c0255dc8f3113d2ae621e865e956f142c39c4aab89762aaa425c85911be212a55ac6790cee131c3748064956719e433b84c7089d2ac613486bc955f1b0434d4aad8e921e72555c4bd0ef52aa63a283730b252a9e12c8382954b1c343ce4aa3912e2a8647388d2953f040407f8a98953b0cc43418829153723044524a99843e088452eca5d00112a5e0608532952b07f433d40b7816e1d1a549c3810366164a548c1590b252a3e3dd889a951b03f41994a8b887a14c2544c55b0a662a1e53c8870950b132435a4a8388c62812540c3810e7e1e7a53fc7b710320c0a53ec73b0d6929ee2988a798f82219a534c009040229a253bc5cd00c929d61d686e094e71adc35e8293097a0192538c7d70f5b01443d687ca8f4f1e9c0044a6f8ca2126c35d4a6d81a229ae0048a6980a21e9c46f87c894cf0cc44688a6591e6208a370c6e30dc20192531c4990c261642530c2e5073a0e0252fc3cf0f19297603987ab11c21f5a52dc7d700e529663b78a578f7223a252ac8c311e62342529c42308421ad2528c0e50a95293e0728318949b085c33c4a4b867a271a524c02b015e05e40ad807500c9) (q (ReplayFast.packedGroup 6 0x254049840d08160e243b98cd799a60d4c4d14cd5933e1c1c3984cd386722fc2668c87d118615f439c813b05a60b6c4bf8b13130518b6316807900ea17242e986188c3f18b403c80750c3a16fc30f4cc9812e02546644ccf9576238a666c0950126103420783c907121e3c665cba90ee5332639a87330d7e1bd4663c76f198b2ea43c54cc38b0a0e02660cb15111932fe09d857c997b0f243cf4c7788b231da65dc0df0635326e64d874699731abc1c34cb791a21d3a65ac097012a1cca659c6bf0cb532c60678304995f23dc413c8d7104d32b647b8cab91ae228a654c6d50e29328e0678bf397e61d52544c09501260ce456089868c5b01e403a8a890c5a1872544c62d1512328c3a4856a994718b454485eb0ad6263c65487630b361a2c6514ca986ae15b2653c879112620aa652c68f0ec5328e4cd8ca1992e262a64fc8d1193b0b4c5d64c9b802e006432a4c9990e6239c4624c978a12118c21e8559150e14c2316c62d151130863dc897a9513263c61089a3151214242f5859b192e25ec633c33f0eaa319c4684c978126024409b8131192b0ce40608753177a0c32649c7530c4e2d5e5ab88d49843263c0488a890126308409b897b0eca14242f5859b00f201d439f87490c3a187c3dc85c310e2269c3e0886711c60c346438c9187121dca647c39d07e130864c785eb0b363084649897a97372e6c1864c21984225fc644c509187b033c6444a8981e6263c28485eb0b36024c0488c9112fe2a244d1855b191e21c406080cf0f8225ec4688c3c9513263c2cd85eb192225fc0798509192a25ec0678a88992b024c048807512860424056813919270d544c34c918126024403a89431922324c4d18107069e04e2649c0f30a12024c04880751286156c43887c111a2041c61ecc3d0271324607980c1191f14245444c8d97322342645c7c110e2320a644cc7f0619321e06080cf062e25fa642c40d130d320e28487b899030b4c18147bd8f7a21e263fcc6710cd31f63e088710ab531d663a830298f7025c04a87070daa1cc2635c4631315317e37a872e8f77310c4cf87bb135631ac4c5865d172e31523ddcc43133e1eec4d386c118bd31c630586448f77310c63d865d0d7e1dec4c58ab9131e1eec29c8c710a22264a63dc8950f82262c63485070a1214444c78c71132531e6284853098ef1bd43404c759732205a639c6f50f1531c63a480f10cae01d402b805500a6242463786f30b9215343bf84510842108c00c85970e8e0dcc0ad4c6f812e0254636c6910e691eee2b189970ace25ec62187bb135617d4635865d112a319e3e08c6698d7025c04a807900ee1afc38a87308f77158c4cb8c43133e025c04a846318d21f0444a865d0d7e1b0439889a70dea1dec34085c9114a264c3dd85ed10ee1562634c4630e9221c444f85590d0217ac37a879c98cf21c43dcc0fd0ab503c6621899f018203c44bd87b9131e262c284843d16d131965e78ab88f7303043dc89a70ace039429f89a312fe301c46987b7112e1974630c6bf0ef52bee37a87308f731b043dc898f0ace0c244d147b99316142457d40f18f7203c46304c63869a1d8a630cc4318bf197444a87c1113e262c02b80550cae1bcc62ec097012a31663988c4f8dea2e32184cbcf0cb903c632b810b0612313c62c89a300ee015402989090efe14fc4c780f101d6005c17480af04da0e144c182db067e316e2848a558e7229543aa4c5980a624243a4877f0a7e03c40758017003202cc1748c56989f1ee41848c4f18b21dfc617c05700a630ba62cc10b06121ee4627807900ea015c02989090efe14fc0758019016602bc24f861d0b31313e627899318a3170c3bf4c4f812e024c03c80750ae6313c29f861f0c89313e060898f0a162bec4c54c2f8a7e1782608c49f0b311ee618486bf133e1b043be89a68613267c3dc86c1134e3044184430d8a1214ca184c30d13460e240608c4306111ee618689a30712030462187b9061325fc1a08ac306111ee61c4865d11321ee44748c2e95f72ff421e8afa861b0e240858657012e02540298909189e314435f87350ef61d6c29f80f101d60c3400b80190166315e32a874698a31a444c58c43133e197444a889b0f821eec44f881d18a21d8c3a489ab18ab118c629c6f70d0131461c480c106720c44184897e989f310c4cf89a70d8230b44748c4d8f72226432e4c4b8bea1e2a621cc43130d31263e088c31839310e34289a306a6310a623c095012601dc03a8763081a1d241f84c4383fa1a1462189a2988b0b6c1994c43812a0244348824694af295c44c46858d0a1edc5e54c4187920f3c20583a3130530fe37b8682987b0ce43a94c3b8876196a61cc5130f4d30de3608776986b03f408b4c2f982230bc4cf4c3397fa262a618c5af0edd30be4d38c2d8d821dc2615c50d0a1e29aa614c2e705d20072613c6c3087e196a612c82311e61faa611c93f120a022406280cd14d530861a48986983f17243bd4c1d85b61ce260dc353130d2b4e1988ad3104d306607e897a88df157423781168f5723843d54a7194e201ca60bc0fd0ab9305607e833498270b4c1994c0f8d421a7425384848d0b07f44cf8097012a024434286bf0d821cc439a89a70dea1a444d1877d181e08f410e8683113e1f044688755067a25fc608c3b3130d303e4d1898b06721d54606c8d10f82) (ReplayFast.packedGroup 6 0x1921f6c5ed13990fae1f6808107d53546231874f191a157a690c8e9111e16d469087729a9f0f5c303878e9a9b17742ed80649a97175c2ec80649a93018403183bc9a8f1d44572cae50d0d351618c8315030a03aa559cab3005e19e26a1c4c30a0935063488c629a7f231439c4d3d887a280a69dc20d0ced2d6601f8b589a731c3c1f2879e9a6f0b1438787329517142c5454d358d1619f255bc43d156e196c54788c89a6725bc0434d318032006c68b44258b261654212849e993305ec2cb4c1d983a32643dc4d2f91be1f52696c421093d2e5e3408b970cb534ae015818516c5349e39c8c990ab133e6015802f0a9922ee46f88ba9993266c43489a3031e17244c785090b36328657a8c69887a262a53dc87111e632da52cc2d5060121a652c818f10d217244c78ac11336170c4cb859b135617d46504a59831e21a42e4898f1582266c284859b131610f453d8c68913f23a43bb4869831e21a42df8997134e187c2cd889f131629643af868b13361eec5d389ab0bea33e252cc9a714b233244d54a59934e025c04a8aad0e6a1afc52c88a3189d227e0c788690b7e265c30f859b113e1a2c69389ab1a531d243b04d278b36187c0c788690b7e265c44f868b134e025c04a87350d7e1b4c4cf86f7199b2eac625489f934e266c4c58463113e1a0445088a311ce235c47288f7189626ac5568707133e308e360876e913f1bd45568987135617d460d8ccc90d3269c30f80970126014c02b859b131e17a4323856912f6262c2848463113e266c04b80950d161cd439986bf0da61bd44cf886911ce21cc60b486990d2239445588c50a6214cc3bb869d0e7210e421781e704ee308a44fc097012a10f4298886711e6227c34086f50d221cca692c8f310e21572614c909128630a2435c8d710d5226646b8898999317d46644d2390f2224c47d878a99d733ac47c4cdf8792337a690c16d0c4d20b6421882c9a3f109c24f4d1d8d660e1a68ac2170479334605d815a987b1bd435b418f8c3e025c049805300ae063c61e86470bc132a654d8876958f2b1c44f4c3d9952268c61e85d3132e264c2cd8d15135633dc66889869a2b17b468a4d1b95d61e2a68ccadb0f1d345e177874699a314442f68ac719a1345668788c29953063c65489ab1a271d24688c6910ec132a661e87870d22025c04a807700f232d465487349a1f025c04a86f50e621b54686c6f7133d310604a80931881342e656878a987b063c30f80970126014c02b8c3c9a0f0e2458c4cf58dea1e3266bc2e5171530f632385e4985f14445fc4af58e9e2ef42984ac18dca025c04a868b0e692a262f888c397921e2a437c68d0e6921b64378af506050bce6538332831f0bcc4d1805700a6063c2b185e70ad225ec4c789930a22166c43689ab0bfa30f44bf889b130d21b60c782f3134615a44bd805700a6158c2f3898f0c3e166c3a487a10792261c44d897f067621b244dc09501260d24560486d81fa033c169830d0666299443342f39326014c02b859b185e17f44d58cd70bce263c67a82f28d0b0ccc54f833085e7025c04a8c7b0e621afc372899b0d0a197444a8897113623cc47388c11186234c4368ab70eaa0c341798a8899eb263c28880930122341c4c58d0b0672313c45088a508c6239c460886910ee0c3467a855c9a17262c3aa8d0991b223044528c4e8fb31f640394d078e9a15ba66bc18f0b36174c4d3898b012e025467f8cd69a0b300c3a74d0381fa3406231855c99ff1bd4573c46315ce1d3a67ecb170e9d33ee47b88d710ea1ee267ccccd130d33de19e8a89951225fa67ac0c101e604ba617cc2f067a25fc544818f00a6015c2f38565067e25ea617c9930a221d5446888f310e22cd66358558831f264c049809100a6015c4cb85e10bca30bc0c78b35025e159c19c898b13461d5e28885ed0eae33ce46888f310e22fe259ac9970c3e2cd44d1898b0a2217b467989ab012e0254231855910ee21e44608893114a23ec67a87310daa31544cf4cf598e626aa679c98b0e921e74678c6f519df118c676c55910ee33ae46088a50d0133a646888f310e2338e28885ed0f712cd63a68570831f03cc59a89ab19c617c449f80890b36042c288855b10e621c443c88e711e6224c43f888b11f615f4313862516ba1e2c0b1818f16a20a9c673c0730fb622f43fd81bc99c701d44a1810696b72d6c3134bf5879e0b6c3c78caf06652cd62cd8b3517ea260a642c6910ec52fd62f6851101e624fc04a8093011201d44a18905020e0b6c090855b10e6239c419887f18f6267c5f78c8517ea0d8a642c09501260f246424b3581e6187c04a809300ea250c67187a10e7e1d244d18107021214442f68121016a156c2068b3510e2292c5634ce5961a0cca448c8931121338e1ef898699c300640ac8c1099bf03cc1994cdd8f6e189a60cc33906aa30641994cdb8d7e19da66cc38f0ee51dd63ca86b48c5b1ad43a183808c3f166c30f862d0eea261a66bc73119a71d3c35f8c028f832fc43b747b79732222a3bac9a7012e02540498cd70f821034207879b07121ccc39886bf0eea23943db88d30e9e1a444d147c1812a024c19c8349068e268c4bd8cd301fa1dcc3a9838911a2102c3e083c907be208c622898299af269c04b809501260154029897f19b21e6c1ef873113060f1435f838f081e335c3bb4cd9934e))) (q (ReplayFast.packedGroup 6 0x363c509850101e9363e56d8dae9a7f043c1ef8a1d104628646df8a131b6636ba472c4990b21208e411873d021e0f7c50e895b131e0f6c1ee8087079224841a982cf0d222f4c6d587690d7e36b46dd8a1b11ca284c2b48047048a091c0f5822491cb2d7447a88e711ca1dbc2cd85a11b1d2356322863f039e15ba44bc8e71a7d208e08783df143a256c4c783db07ba021c26683c91b62284c2808db7143237146df8351068a26d44e580f595ba0b4c167898d123e256437a87330e621d44500868d0d7e234c46a88d1142a239c46b88f3112e23dc411865b0f1e0cc41998431033e03d454c4dbf9b8a256c4c7810f07b60f740438501059e0f7c50e83c91b7e370456e4dc5867a0cfc4e589b51b870e740e78b809b83263c49086f50dee1cc46978a169b7f0e840e6840e9b6f0d4c6424db19b6e0d4c6d84dbd8daa1df26ddc3a30222103a6dcc4990d6936de6428db09b6723dc46b88d51b6536d60e4840e9b671d3c50c4db19432043c1ef8a1d179236be1e48b5c9b5b13c427287329b571cb427387349b532b6c5ae4da7893213ca6d2c33b151922be46088ae9b3f201c3a94d9587aa1e326c2c6ab0b2d35a66b487529037235c40d4d6d8a222e7a5a4c5fd142122ae47388aa918b05dc20448a58bea35e23ebc7490f3d1f2e6d186fd00e61f5c47087cb1b3e1b24363805090331b7435a84b90ce9201e6b688d2883706b41c0410f931e24841678b49021e361450c881906a226d41a289cb180a235446b88f711a6239c4728807131e24843c585eb1b2a284c20d8389074210041cf877300ca166c3f7c5030c89106e5008d851432201c40c833906a226d41a289cb059e043c60288d511ae23dc3c683d711b6224c3f788d91182229446988e7118a102c0db82d3131a247c4ac87390d061a0420d832f08c22a6406181149b2b30146b4c8d511ae23dc625410f859e263c490810f1693286c1d1840b02231df45a4877e821f1bd41678d851432280440c8351136a0d144e58c0511a6239c4728339100e263c490810f07120e841cf877100ca1afc08887310a06284a087c6f5059e20641a289cb100e361450c8a01131e248420581b7021e284c0e686f7142e34bc398829b0a0609840324d2f8dae1b64032487184c20dfa40ccd851432256c4c7892110e2284c1678407081a0e241ce83a307420e7c0e789cb1436019402382d3067a1d4428188d311b2239c46088e5103222943b883010d7e07f4398823d16a71bd410e868290e3361450c88071402263448f8959131e24843a788d311aa239c46b88e51032223c47b82cf080e10341c4839d07460e841cf81b71396286c03282d3067a043c1808771094609f46cd8da30f1a2d4c6ca48559a5e01ca426c28704d9201e6c28a19140228744038351136a0d144e58c0511b22304452833905a621c45c648079b0a286440389cb067a1d4446988d111ce23cc40c8823109a284c16782d312b6263c4908407081a0e240e78301136a011c0fe80fd1ad208f2426cd851432201c4e5833d0ea2235446b888f11b223044528a0117a20e8c50d884d0d7e0b3c20681b7189e1e8c39885eb09ea18a2426cd851432201c4e5833d0ea2234c47388e5059e35742034807873a2f423eac6f50bd61e8a088c74f11a6239c4728da305a6235446b88f71b3623444798823111e236446088551032263448f8959109a1e343c583d50bf201cc3eb88e10f96201c6d287d50ee60e5402884ad096218ac23d811102260cd418281dd04092136169874f11aa235c47b8d9b11a223cc411888f11b2230442a88d311ce2064472810f109a17e426984dd0c4a11e43b68113060521361698d9d0dea1afc6d1898d123e256403987d711c21f2c6d287d5142a1dcc34683950e5e014427a84b10c4a11d43c4867f06611f562d9876d00a2111613e8300821f1d3c46988e711ca368c46888f310460b4c19e8d9d0dea235446b88f71b36223c46c88c110aa20644c6891f12b22d4c03987d70faa238446f87cb109a1f0c6cf86bf1b4a2854346872f09ea18a431587890b661db422283330606043c021444588f211ec20984449b4b1b2c36680509b4716d46d0c3970ee5367e3b8876f072e0e542d980509b3b0a9c15283309b370f5c6ccc5fb0f1d365e0658397060536561ea8a709b2705cc1814d918e6e0cd26c7c59114211f4602888890fa136362fe85110ab1362e3a283809b1316845084d85931e24841a986911afe28741678407081a0e841cf8065059e360437a835314022c7c39e87691b0a361e47b88a388c6235c4514d859b021bd43c58c4b0bd617f45098a110c7218f42c884bd0e69360e31e87349b031cb426187329147228c3404d7f8d220d4c6bec7490ec535ee0d3840c9af30b4c07e833b066a329c2af4d77962a21ca5bdc1cd08151eae3d5800890e31bd43d185eb01fa1d5446888f3104621c419a867f0abd0a6e5bd837e85330a6c14c83309aeb03041814d7390c623844264d7187461df243ac8d710ea156a077c0af02f203ba6b7c5a10edd35b647388e50ee135ae141837e9ad3087419a4d67843e1a0a6b2c6f70f15358e134837e9ac3085c5bf4d5f834605dc0e94d5d87121dc26adc5111421356647b878a99370e1c1bf817b14e52dbe3748b6e817b02f464d4d5785b60f3c1b24d558a3617243bf8bed1aa71644149817b1556) (q (ReplayFast.packedGroup 6 0x10ce28684330a6139ae5a188349cd32d443124e67819214d2236c46d0c51399621e86629cc71a2c4fb4e61887a14da72fc6e51259397628688009cb7194c12f86b69cb314242ad4e578a12200272ac2d5071a03441814e53834e102a728c015002200fa59dc2a11675354e3bf877b1aa6164a6aac6e10ef932662e4877f0ef60a4c28d8cf91aaa326436d86ef00ca05ec0c285970a9a393e2748d2c993317243bf877b0526146c67c8d55193206140328aab0b2e02bc5584c998526146c2e48cf90a9a131c228806508423262726c5b10b5a1eb2296c52d0cbd392e286850f0f4d39262d68e389c8f14643d74e458da2014445c4e438dee297a720c517112d38fe37b8d1b9a361d4271ec6f10ef938ee2cf8e3989f2189271bc1b7081538d65f485049bf737ec3a74e338a32145c0a08a5c9c6321643e44e2f8a12379a5f7c83511022fbc1b14e2d879e377a715c5091c3d38a6067859d0a65389e2b38e229c4b1a2c33b4e2386aa1da2710c3cf0665387e37b8e1d912e23d43c54e1b81c6153a70cc7531bf737ec4684e1787a60f445384e1591ee0b6c4004e13828629aa700c5671c0138463f387cc9c1f12cc3e44e0d811e02343144e0b8daa1dea704cdfd0bba176c3708aff0ef9381e16988969c0b28ac2f68a209327264c00a8011002621f2603c8d1180d00262218009109d380e16d88969c030d543b24dff8e921e826f1cde3028937f63bd877f076e1b826fdcae912d537e66f3896a8ff72aac21484c7098a1dea0dec1bd0f661fea6fbc8f512d537d616a88969be716b46f8c43f0a6137be16a8a549bdb0b546f48bca9bd7142c44b4de98a12225a6f3c80111ed379644b88d29bc71fd452d4de19bc217d42fe8a1e9bc328cc2f68a289bbf0b6c1984ddd84b61ae26edca2f0b4228926ecc2691935375e07383b1062d375607e855e9ba728cc2d08a289ba3069c0e94dcf96de01946e6c44d0cf5372e1348d2f0d6d372669786b49b8f02142748dc58d7a233c1354dc189da13a42144dbf8362041a6d9ca2d0b42288a6d8c96b13b525de4bb8d8f94821b0451d4ab1835a056a4bbc65b147525ce078899a92df1b0432d496b879e1e3a4b3c0810c39258e016802b0631186e32982e70e8d185e30d80830c2d257e03f807b0c39256e28e86510e8d255e0d8810892a70b9c3a381ef0629253e005800d05dd252e51585a11441251e07e89b69287152c0c3854492830ba428f874691cf187c2e388e692730a0435b492590fa1684464490380c2056a47fc02d00560c72479c5550669239e2c185cb119e0192470c51b0936124c2c188df88a2151246bc49b0851233e35a82870d790076490801c919b246446648cb9272232a464c9291191231e49a88c6918324f446048bd926222f2459c91d1165224e4888892911324344444883925a220a43fc91510fd21f6492887c810f24240434879921221e242fc90710bd00ee014803a806324040184841803e2102023c029008d010e0458042808b022c02240438066010a022c0330089021e4818086802b005404340138026021a008c011010d00764ad801c919b254c00e48cb92e60072464c9630039231e4b7801c918325dc00e48bd92d60072459c9570039224e4a5801c9113251c00e488392ce007243fc94f003921f64af801c90f3250c00e485f9282007203ec07d003901ee03d801c807f00fc00e403b80760072018c0310039210647f801c80ff01fc00e403d807a0072028c84100a10026420800880e7222403947cf917a1f3a3d9c8bd0f651ec645e87b08f5f233c3d74809919e20223f3c8cf0fcd1f1e46787c690b72384459484991c2216a407c8e1101d1f9647087e4907f237c41f480d91be2032400c8d710011076473841c8fbb239c3ee484791ce21fa419c8e710651f8647987e0855323cc15447d391e61f4a421c8f310f91f6e42187da906f210c41b47f190861fc23fec8930ff902ae44980aa908b224c4414815912621e225ac8c1096907a646081e88e73233439c480391961ce2400c8c70e711ffe4648738896b217c25a441d908e10723fec84908391f86422841c8553205415441e9900207a23eec7ff03d11f6e40181e88fa71ff40f440ab8fc202aa039c7dd00e51f3e3ed807280a31f4c02847cd8f9a01423d9c7cf00a100263d980088f631ec400447af8f5e002254fc65315612a6601a8a9e822300dc54c40bd8126044205dc0bb0179328e1a08ca299c3148c67048198c9620625ecc09517b12c7e3478b1e97130cf45c441bd811a06f206ac02301a9080e0128202840f00941034205804a0812221c0270885110601384408087008402144fd811e13f227dc08f09f50116010804481a7008c0694d6186922dfa6a1c3451ac12f7e04b8d4297bb00bc5ef4469805e2f72020c04108d111ae020846a88a700bc2294505812e1412074c02b01d103b601580ec81d700ac07541d1812607420ebc09303ad076604981d8808f00ec02341d38126074a083c03d020d041601e8104821300f4084444f805e113a0eac09303a9089601f822488ab00bc22a4451805e114222bc02f08ad086e016821a9abf024c6af40ef805603ba696c4b91a590f0601783c09a7f082c109826c904706242f4810f80c60f1a07ac10f07be28744118a191a7e0d144e58351136a0ce44ad898f07b60f7404384cd0792) (ReplayFast.packedGroup 6 0x3d5c7c18743005e00b433d892d12320034005800f11fe224c7b888c711960cf4007800d00163dc446382d1120e2404014801f005a1d5446988d916962d3454d8301060607fc10080c901a20b3c11e891d043a10f4343865b08ba39fa7c1cf7b127a2464006800b001e23fc449873f07121df4465838f10fe0f7c69c879f0f42102438681a7010d2b0e56183009eff073c2064f7b801a002c00789191ef6236454d88d316961d0c014802d1efe1a34167892d047a247410e843d187e1a0c32d88bd0dea1afc35b82b304493e06182852d112d3dfe48c8f7d805200b47be4f7b801e00340058f710e9e231a7bcc1b3035a0e0a7bbc60f154923fe47f89189eeb1d14017802b001e0034005854d0b92174c43e85f1125123fe7ba8f77127a3de4007800d00163dc446388ff07120b9448a83b311963dec5e54f7d859e091a7bdc00f001a002c3a28b1510661dcc6ab859b027633e42c989210b4a21f27bcc2e5122a003c006800b11fe0e241688745120e007c2f589190766232c4b588f711ea2e7458a88331d4a1dcc3b88d570b3605a42598cf90f9224843f985a5014639627bbc73f1eee1e843ce870f0e1a021c1f189189eef3dd447f873f00b200ac014800b12ae3ddc672890d026a04bc3198f5307ee1e7c7b3c70f1ecd3396007800d00163dc446382d101fa0cfc6724f778bd6003c006800b1ee2231c168802b005218540d3887d025e144444487b901fa0cfc1794f7585ca2454007800d00161cfc015802907920f3c49e879f0f421c3c38685eb010e18540d381b110fa04bc2888c1d11113dce725880504053d5e7ab877c9ee31cfc007800d00161a443b1835311993dbe4018f6d902a305a63ac509019e31d43dc4f6b923a3da62318d269ecf1c340434f6587be1e827b1c43f1ec310dc5354f5f975a238a7aecf570efd3d6e0db86269eb313a42cb4f57801a002c1d983a305dd3d56484800f001a002c07e8333105620543dc8e590a22007464c887c9ea7069c0ea46df8402197236ec6df0dba01927a8c0e5062d3d3e030805f0de53d360fe838906353d2e2ae8f4999521a1a7a3c46508ce29727a2c3b9077601925dcc77d0ef619dc0c48bb89e8715747a0c89710e538a62858e289e7f05442cb4f3d91d21dc279dc509019e21b429a4f3994523cde28888009e6b17cc6ea4f3381fa270a798c17d07093cbe1998a7f94fe2092796c73f07020e1c14283c69e570d4c4ff4f2987020a141c34f27853a078c129484d967a0e1415a884c91c3146c77685bf1d52164c47085969e4b069c0e84f23894a1102773cee70cb53c864cb801300222322534c1ff14d13c7e1ca86cd0ee13c7616b88969e3700e43d68f129e3303e40884f17871e169457bc30315ee14ca78ac34716fd3c4e26d81a114b53c4619982a30669116e289845b0ab93c3e06182d906052cae2a4854b03122caa6e2c7431b893c36009801500793c2e0e781388c0318045ba4f09805600bc2a74f0788561512782c08f011611ec4c44f038a061922780c6e50ef53bfe285857c9dfb02b40744efb859a1cc2550c0cf180a2a841814ef983be09d412a4ef78f7a156a77acb0711c5336e0fe8cda9de720d447b83630d2e1e32778c8e3108615ea477c83711dd3bbe0e786429ddb146c2df85489dd7379c3c64ee98bb21dfa770c463140137f66fe85d91dc13b9e54787fe96471bbc5914ee3887211d276fcee31dbd3b96015802f1242174c2a74ee38126025c30f86489dc337f46aa83b51a953b7e04980970c8d3b7601c80350ab93b6e02888649db316d476bc3930ee53b564478d211c721f22660ccc10edd3b4e1c887709da31b243b84ecf88423b3625c84509d970e246ab4ec99d521532747ce8f19b13aee75d84749d8f142c2984ec582760da2761c45b1d792d865b08cd89d832d841814ebf8a363782675c70108c233ac5ba4ebd8a26156275dcb9910a13ae628888969d6f14242ac4eab9d56164275ac6d30ce93a662d78e989d672c5c66c4ead8b463ab2758c6530e8d3abe12483629d5b04fc2be4eab835a165a754c179015e03a2753c1790a99364e16a8d9296770b54181836506c603240cd8b3a9b270e346c94b2985aa0e345944ea587221dc413c83629d470f4c1e88a5a9c430b6c7104ea18f1e0f441e987730ede18947348391095a29c2533ca670ea13a7e25b85049d3b25fc00880150026224a6c4c5af1b1115d646988d110662ba41b285750f1d3a6e2d085f119b22ea43c740a3832e028c0a34e9997e2336274bc46308f104660ce8193023122160d085f314b516ee2dd87b311093a5656183029d27004c4634e919c220352747c8ed1122189a71cc5b31c71026e04d85150ab52d463d68a5b0bf239a45a885b3037a18a261ac023004230d2746c4930a093a2e22585449d131fe40a34e878326189a742c5af19b223a416a8e56974733645d188e29d07143c06485329d032a6c3ff4b398c0a2ce25cfc605173e2dd273fc6cb14d539a62fc8e689c9b1dfc3be86f114ed031e42a8a5b1c9a39dc5f98531087e10dc3e480c70f5510ce42a8a5b1c9a10cc73b8bf28867033406287c908661eaa73ec5f51cb139ee3258e798dee28b273bc50d0a1e1eaa73ac64b0ced39ce5748bc09ce327ec737c9a3126a2f6a736c75311a62bcc5f985371c9610fc3e447818f02164c1c4813b06c9)))) (q (q (ReplayFast.packedGroup 6 0xb6c007800d001615a444485fd1ea93ae61aa8ba29cdb142459dc00f001a002c00e85631dc90bce48a82f3010e3eac310893d001e0034005889f1cda2cec4634e9b9e12007259dc38f079e0b6c4838901003e367c3a988d311a22c545a6883315d23364752878d12d62cfc2ba8d9309662cec2dd4e6d913e0e3c49e83cf05b6003c006800b1986158c2b48921111203f40678f2e99870d4c3488768974700ac0148f0a913f00ac014833906760cf448689350ad23c2a179c087127a24541e7800f001a002c49482f311263a6c43e8ba30a73003c006800b0b5e3d7428d801c85e7021c49e8915079e0b6c47f8907120200ac007800d003e002c0168f9906320c6c463833907121d4c46988d1162a20cc5748a650ee63b6475283631b362cfc19885b30f920a7442a408791fe016c015800f001a002c0168f671f5a0bcc465853907920f7c1f083e304d6021c44f891117df0c641f9831a913f002c007800d0c2621f4288860f124a13a448a82db0bd60e3c5f788bd0d721afc400889e97df0b6c4838901003e20045f74963867a3a624abc4d9090b105424245398016003400782f311963d9c7d687d7118e258c47f802f00561e7c39e875511a6234458a8b990a7224a47ae8fa311260b4c7d7887f12ae39b42848773003a0e24661854c9cdb0034005800f12c61d547d18c9f1125255e005800d001e3ae443e45398bd6003c006800b0c163ee2292c82d06690bce7b382f312c624d43eb8fad0016255c1798963126a00340078f9b11260cec4868fa1067200a401683e1044a0ff411e42f39ece3eb400589570bd6003c0068f9b11260b4c7dd88c71cda141c39e879f07920f841f180870c26149429c888901fa0bcc3dc4539805600a47de877f0a7204d41fd81309f7b00ac01483f707e604ba7ddc00d0016003c7cd889305a617ac02c805d0e921e7c1e483df07c20f8c04386130c1e3d544868e011f4217841fb877e9cdb0034005800f1f36224c017802b0eaa234c7368e06958b2b1443e4fb990fa14447dbcbf911653eb67b3802b0052003c006800b005a3eb444982d30f460f241f083e3155a231c0848963044a1d544688a65066603f44868351047a0ff40974f6d9eda20aa7cec50b1f393ed639e879c9f671d246424e878bee3a1a7d8c1010ab53ebe494800f001a002c74c8cd9003a166c492851b19f13eb647f802b005a0c6418d83f30f453d9e7b38fab92223e8e47f802b005a3e5e1a2831890771ecc41d83989ecf3d9c7cb8fa29f4b18542c84fa39f4a1bd4007800d0016231c19e875511b22a6c7d14fa9821615c27d3c6110f413e961f1800f001a002c3a487a10bd606c40d38fa111121ee443b8a9b0dea3e8e340846312393e86015802906aa04ba7cec0cf1e2d3e6647f802b005a3e627cbc6f51ece06347ce8f971f3f0f8c3d04f9d920e003c006801f00161d2446389630a2a144c3a988d915361a04341846702213e5e007800d001618547cb4f9b91fe00ac01683b30635258e47f8339067a258c4884f9986920c627cbc51110f93e561ce837e9b330f4c6cc4f93801e0034005859b0b8621f42858532895712a42558c789f2305d40b8830c9f1f07fc73b4f8d86a237427c5c3d714b53e2639f83df1f0f182c3d04f85871e367a7c1ca5b07aa36743c64f75920e007c37a878d0f160f5478d86809ee3099c35b4f5d801e0034005859b0b5e33e400e4e6d8a22142443e801d158b17242a6494f8bd636c247fc91911fe0ce4007800d00163dc4463873f05a22b1449e894f0e1e1c3404383e30f42185443e8ce58a2229524a7c73f001e0034005879f0792253c1a38ce511112b1647f8339001e00340058f71118e0b443a28743120e2404017801f005a2b1467c89211eba232c3a988d311a22c545a68f830cf624b41a283511126222478f80cf1b2e0c147ba81ff0b6e39b27c1c743005e00b47c1892d0d1a19e27c1c00f001a002c7b888c711960ce435f8d9f0ea6234c58a876f02ea16dc4688b4d05a23dd619c89071202003c006801f00160d141a8889311123c7c06787c9060a07fc7258bac9ebb2b147ae4de99bd22482562c8ff06723dd44688ac512420ce47ba88d105a23dee2848bac9eeb003c006800b1ee21d4c4634ac5801e003400582d1158a232c2e4887d1eaf14445d64ac595d2166c007800d00163dc446388ff06721d0c017802d0ea6234c46d8b43162a22443b787730d7e09fc33d892d0d821b2c45e8f571eea2b143c54f7590862ba42cd8743120e240400f86f50f120a9c35a847d1eea24a43138e691a42064c5384f758b36003c006800b0b7e21f4288857a9eaf003c006800b0f1e2b1656285bf1cff17f443e4ac58bea24a247fc00f001a002c7b888c70e8a1d0c017802b005a23fc4498e7f003a15342cd8ac5127a23347ab88cb0e9e234c4688b1515d21dbc3b98cd90d7e0e2443f867b125a1b0445e8bd107920ddc61e878c9eaf0034007800b1cfe0074562893d119a3dc4463802f00561d142a6859b1eea174c494874f11a2236c57488910f1e189c1e481b7166d2b1647f8ac5129e2462562c02b0016003c0068f71118e23fc449873f05a200a43cf87a10e1e1c3404381a70c2a06c443e812f0a2222245d68341158939fe47f873f12323dec49e8e7f129e1e7c3d0870f0e1a1c6c6bd8086929f0f7c4a74e7f9232) (q (ReplayFast.packedGroup 6 0x3e6602888b90d9d3d6628d8f5917d93e4e4bd8013002a00444444f7d85a6349a7bac5b10c4d3dae05980ec9ecf06140744f5d863202cc6a24f55812a0244120875f04793af610e823c8827104c75e4f4580ee01d403c85070a3615642f689928017002c7a24f0d80163c32591c00b16451b7600586dc9aab002c6aa4e09801638225dcc00b17712cae0058b2a9aa7002c6a94e4d80163932728c00b1ca1373e0058dce9b97002c6e54dd98016376203ec00b00f9257e005895e9b93002c6e448e78016239a03dc00b00f500f6005803c80ff002c03f403f801600fa05ec00b017936ee0058dba9a9b002c6a64b6f80162dba6a5c00b1a95326e0058c9a9a5f002c6974d45801635125f5c00b17d52f860058be096c7002c5b14b1b80162c6a5eac00b17a92f960058be495ff002c57f4bdb80162f6a53bc00b14ed2ad60058ab480cb002c0324a73801629ca370c00b0dc129d60058a7498e3025c0498c709e7706240be83829e5f131c2284f0b8bfa1e2a784c4b909393b960bd815a9d73174c3bd4e9b850609aa73fc3b303061dfa736c17f081539561a28e549cbf05f40ae4e55859e002c1d980bd081d2b0e19e82d3158534561a28d149c6f10f44594e11869a0c5a6fec00b1bf9383e2fa862494d310fc21b8a689bdb074432247fd95ae119424487fc9bd3157426d855a9b5307fc16b830499f303f408a4bbd977a14d25b0cb611579333e38c864498ff118c28885ed0ab1309607d85ff1cb12e8e2d58772958b180c3c7493d8c0a2dd249ac1c7081924b6288892c92631bdc3c6492d8bfa156a494c7c3008524962fe878e924314442f6855a923b14242ae49198b22245627886b492231c4430987a4832b064c0ca878e921b166c3b7490785be143c44b4901899e13f2268c62b09a213ea47fc42f14d5227e1d4831a90db16943b947d39c22034a29cc50b0b4a14ca005c00b123111ce26d868088df0af41f7445f84ce0f941c3439b8c0a117c2ac42f391a22e6446c8bc508c62fe423a85eb09ea18fa043c4370f5d017606785091e760c0c40b881f17322d1c237405b819e21b45ff40598a162ffc2fe8c7e805f045c6128334805716bc63c400b801600ac49a402d9d821dc2015c3530d223df2005c2f311fe00ac016800b12220e7418d40298b361dca00fc6fd10a9003e1eb8333033e1e3a006c4af0edd002e007800d0016016402e801f125214e4492401f80ba166c043893d00b20cf4179800f001a002c00f875311a22e640148565111233e4283851b1cfe1ee2014c33d0ea6234c1698de8803f24742cd833d05a6003c006800b073622243a988d316962bcc58a8b4d1b2e0b3c014892d1e3e3a6c4838901003e16dc0678ab9087a1f240ff8e4b0a6900a619e875311a2299416988ff00b600a4006802d0d1a00bc36982410d7e08746cf833107120f241bf82b304d903e61eb80f906650e6e1a88ba2853332342ae405d80b20bcc1ad8087127a003c006800b059e22cc014802d00ba24b4346802f04821afc369821d0ede24c46678c3e80bb0cf41698907003e1d4446988d911a22d2c58a8b4d178a2a6c5748a650ee61dbc78f83970d7e1b2c36087c90f5a3dd439884f5112e017418281ff0cb211d44838901003e118422e87a7014e0ccc7888f8a80bb203453282d31202007c05082ff0cbe10c43d3821f0fa60cc414f8256805f00bc0168b0280b30cf416982f306b6021c49e800f001a002c46583a3113e2224167890d1242033c02c877f0b36170c4948c0515422fcc46988d111b62bcc5a68ae9168e224429b83051b3639a413d8299107221841cd804f02da18ac08d847309f5016649080cf1242002c007800d10fa142c02c805d0efe17845d78f92921b003c006800b121a1dfc43e859b0ba624a460285f111a2236c57488910f1e189c1e48e36921b00bc01585c91213146c2a642a98be21e3c2be83c902760e0214cca65120e240400f8e4b10aa07740ef83d505323674154489f86a20bcc1d18029001a00b41678bd1047a0f6c11242f3810e2454179889f12122434007800d0016231c4658ac5001a002c0078f9b1bda224a64cc2db18b52b16006800b001e3e6c449833d127a0f3c5628da912512b16005800f001a00742b28ee49213003c006800b118e232c49e83cf05b60cfc562801d121224a42e98cf90a0e146c07e887d066617f441588150f712b1649e800b001a003c46588c7067e3e6c44983cf05b600bc01680cf161a0cc4562892d0dca2c0e346867c958b2c0c4838901003e07741008755123a234c21e8b4b15e62d3429a85370cb639547258e0e921324f4310802f0056003c006800b1f36224c60288d115d225ac2f88ebf1589227e005800d001e0bcc4658087127a3e6c449889f1252242419d8eb89213021c49e800b001a003c17988cb113e24a4484857300b201744868e6d0ace247449085e10b3a397c3bd49098016003400782f31196021c49e889f1252242443e8c991242245416d85f50a123daa72fc5f5192e397a75cc915079e0b6c2fa8f549cdb00ac014800b06aa04e409a81c302112cee5328a8c913f0034005800f1f36224c48a83cf05b6227c59d8e6d1d7215a4784888910fa03f40678c5106660e2453f4eb9801a002c0078f9b11262cec44f8eb91112033c4018bad15fa205c18183891f261dfa784c915079e) (ReplayFast.packedGroup 6 0x234c57985311a1a31a43258ff7093e3f92634cc69131d34363268c6998d2266a09bc0930fa61d042a4898f012204e419c8c5d0126025c3e98641132e1a8c4d187bd026d1f4e62e86a313461d0403b807500f2015c686864b0c9a193c24f88790b22264c7ff897b0fa6263c06c854d1a2a2b1c67947d38a22193432788790132192c4cf86a31346022448285a51a2a1d4c5f988d315e62c5444b8c7910da1dbc2588f9105ee1b243e94d15812a024403b8225067a261c68a897e9fff3434326864f10f21a8c4d1874302163ffc19c834112fe085c18c80df0add3ffe03a807700f21d0462e80571a1a192c326849f0b22264c28886a31346193c43c87531fee234c46c898f112e2a6c679854d01be0b4c74e4cf39316118c34086f519e53fde28585a50d46268c3a1875317e6234c06080cf162a25fc43683891ec3085c18d4d0d80ee01d403c899b1a1a194c328887901323ffc19c8ff71d3a40047b0898e9f871b2c3b74f618d46268c3a788d315e62d3458a8f1f1ec20344284893f011224147e18a6920053f0e5a58fc30cbd3d86284893f011224146d4830d0a6a16e42db8f60a00301e403b80751fee3a74686865320021a8c4d1874f11a6194443c8c5d0e8215340578bed13261444703500180ae3faa7fbc6a3134634343a788d315e6194432988790e82015c8008ff7200b1944329887913363ffc4c786a313461d3c4698af320022c5462e876b0e8601dc03a805500a601e41a2900303fa0c6c1c483c3200a21b44c950058e822a42801c6a313461d3c4698b4b20053ffe4cd86a313461d3c4698af31696194432988790e861d047ff9001063207f432f842b0a9a263c801cab91315400662e874100ee01d403c80c1015e037c2c9898f0a72264a7ffc65300aa086c04a809100ee089411e4ffd8a9a02bc2c94d0d93361a8c4d1899f18861b041844c5d8d46268c62e89ab1a1a266c2f58097012a1d3c46988d116962c54574878b0f1e2dd437a86f7133e1cc41e48743127e022448286bf0d521dbc3b8865b0cba0e240ba827b095e0dfc70b89829a1b1a8c4d189ab0bd6230c3258d0c99e7025c04a80571fd6199c335872e980716bc6014a499492268a62ec98b18ba17ac35189a300ee01d403c8fff1ffa182c4c9851119e61d3a7ffc097012a199439986f50d462b9c4d14ffd8d46265c62e86bf0ed61d0402a805713361bcc7f58fed0ca619444c788790a8a15347fdc0d90ae131764c586a313461d3c46c8a9b18b93b6e76d84fa9ff3218c27d4ff180ee01d403c85af0b4a265c3058992983316943b746a38d46266c3458097012a1ccc351899b0c962b044d3807700f21c5460c89868d471a443514cb58a1233ba351cff1012e02543dd8cb50d461cd27aac077044a3d527fbcfeb0a993fd62118454999b16bc6664ff382b2165a7f8c73b1a213fbe2318b969fdb16bc7f64cd5812e025435f86c119a93fb621e865b151e23ac3b74feb88461142600c095012630027f3c4231e5d3f8e5518bfc9fc3225c4128a8c98331cec60c8d4112fd347e20683df078930667ee88690e821cec03b807500f2015c60c85090a22263c4c98e01131625ec2318d790bd62e9c68f85909fbb0254048821d06a61a441224c1985a61cec04a8093183210343d0835512f6225c2f58f0790e61ee260cc2d305e21dac04a809300aa014c1e483df078a103c44b8825183102e62888de7124902de05c80b6826f04dc19c8093012201dc03a80790a1216bc5f980c1026203cc084855b124202e405a85eb0b26264a09bc093012201d409b4c6b8a3a3a2a5e1c42b17861dba59ac351130d04de09b8139015a0422524c74f11a229244c58097012a118c7e286f50dee267c369868d0e5d29264cd8a491dbe166c66489971fbe269a524cedf132e17d44cd8edf132e1d3c4688b9911b22a6c4698b4b149225ec59a8f0718d63d12783cf070cbe3f744cb81ff18d62e64574893f011224142ac855f0d0e3f1428a8513054a1c045ae87af033a1f62524c99b0e9e23445cc878700ea01e44cb861d166a3f847f18f0702161d3c46d889111a22ba44698b4b168624fc044807700ea241403c865b0cbe1afc13e8fe7132629244d38c4b1a421b2c49e8b5d0e0601443d6886514b606740ca8d511fd313ec3144a4980aa015c3c18bed14920ea47544fe78e9e23445cc8ae911a624fc04489050a2224944968a89112e156415380fb01ee07847a34b35931e142459a4fe58b22264a7f1c5491fc31d3c4688b9915d224fc044807700ea241403c85070a3e146c28e8f450ab621e44c980fb01ee076c4928a89054e3d1a7efc5f5127e0224482874f11a6234446d8b43162a2ba44488d210ede312c49e8b5d0d9a1b2c3818e8714e13f764bf8fdb81ca15227ecc2cf0e5923ce39b88f29d9b294c7664fd784d21aea7e6c319062a06147e64fd585ca0c547e9c3a5074e01927e8c2e70c9e3f3e18c83150cee19e40c284c71f9b0a4c0324fcb8f4a3f2639d86b69f8f1cfc1c0838703120a140324fc595761a027e1c2f9112d3f06327867a9f7f13240c480649c8f145c7234fbd85ca3d427ddcfaf0bb2352c5b18fb987561df26f1c5810af606640b48de29f5f1dfc3bd83ad16c53eb62858a549f571b841dd877e98771b2c61d4fa39c72189431384f702da29c27d0c2cf0e693e6e01380250cc5))) (q (q (ReplayFast.packedGroup 6 0x37946044c4780f201dc03a889b1d3a015c4d1833d166a30244688a6511a62d3403c807700ea226c74e80571346261c04a809301220b4c62081fd047a08741988335079203cc202812f0712319a620c2d3012a024c0488ac3060a0e24060840519be04ba604c0570e9e268a44dc05713462f244c3809311360e743ef80f11b5e265a46fcd070e9d226e07889971782260a43cc1fd061121a65a5865a8f770254049807700ea323a02bc98b1136263c43489870cae03c44cb80ef00ae17d423188df0ace1eec4bd8c4110f2006428f84510a9a02c43a3487981e2265c2fa898b08c601dc03a807900ae33ec74e8c470a0e146c28e8f4519da21e424e88150dea200c54f8c0899f71e1c04a809300ee01d41a48c8f881a323c2074c478ace21a402a805300ae03a42a684510036086c7aa4c41812a024c03b807500f21d6c3ae840d081e311c6ea83c9073a21ec74e882d12ff0b4c6d248df9316195c4c3889b131e118c07889970bea1e1c03c80750c3a21a404a809300ee014c02b88df1882114428e84210b22264c2888f7d1a4e25fc16d834913060e742074c418a9e151439e8e01169e03a246fc0190a3e237a54ec01901d1226e03c807700ea261c68789a711363a746208cfb0f0e02540498a9d081a103c1d183f0953b0ce47ee82d31539343e67d898701e2265c2d78353012a024c206840f07920e24665cccb0f1933ee0788997012e025437a8d0f134e1cc435f8fed131533ce25984ad0c55329e3608c2d0cba32861c481fd0629322e3ad8544990f0254048824703d6091263ec5f5151a329c6ea4c6781820c0c072897e949314442fe8bf8864305645f6418f802e056a078c18f0642263c07889a7012e02540498edf0c8a158c2f589a31492182c4d589870e9e234c4688b1515d21e2c3c786f507921cc420586bf1ab92926190898f1dbe01d403b80791326144404b8093031e19142b189a30aca25ec2f58c66831f0c844c785bf031d0c8628483210b362922610c78f16ef06742ad4a49930e308452485691346262c3a788d11732149c04b88d50bd62fe2190c3211356308452485691346261c07889a70e9e025c04a809311a6234458a8ae90ede1dcc35f83890e622ddc2054c718a122bd2634c5b90ee510e62db84390a61292619089ab149230842b48ede988715ec3b7847d0d7e1ad2190c32118e2262c6218c6898e303c44d380970126166c7f8864498d3025404b87310d7e142457c8c5d8d1a266a621cc211dbe262c23185691346142404b809301221bd467686810bd622844538a9b0c8a2bcc40a88d90b3615743aa853301e60ce4060812e8643308476f85691346262c2848097012a1ccc37a84630d0222844538a9b112e205446c855d06421d52610c97b1842310c5fbcbf71345310e62189ab1dbe14244bd80f1134e025c049807700ea01e4434864518e2262c2f58ff113263c1c28480ef15e62c54299853110da1dbc215843d07121afc4cd86750ebe321c23182d11a4d308604b8093184217ac62e8644984323445cc85091841310e04b80950126317432285eb18d21e2c37a87330d22310a634c0970126317432285eb0a1233ec4bd4c5d8a4e3b7c434856e9887149c2b78ede96ef0f2467a4b398a421d1a560cb9915d22ce2548c5231521267e47b88f510d62c545e185308d4703ac18d461f89361642078c0f1012e024c0488edf0c8a17ac30f86bf0d46268c4cf8339067e25ec2b2898b131e142437286d51336310c4b9843d025e198c0798c7d1129267e4cf86a31346266c30f86bf1dbe1d544698b4b0cba1b54621499f8dca187a351cedf0ac6263c2b4897b1316187c04b809301e219142f58ac10daa266c21e86bf1886198464588948c3f1dec078c5c3031d03be078898f0c3e266c4c5843d0d46268c07789a71992267c3ac88d31696318432d4b0586822a840678b76837306e4313499f8d46268c0778cf7134d03c602b861f1fd603c23e9c74f1546197a334c4630a22305a078c61f133603bc4d38cc90e8215342a28e0b01e119962e4818e8c3f03bc4d3861f012e0254582461f8d46268c04b80950cca1d3c46c8a9b18b2262a077c6a3134633f43e9864f0c9a21e4077861f031e1d0402b80790c96127c2cc80af19c2260c2cd8743012e02543b9876f19b20e2435f897f063619a439a47d38d46268c07787d3131e166c2848ca113351f4e077818f0b7e265c35189a30c3e166c3a1874100f2015c3e9899b0c961934327849f10f2166467080af13061d3c46988d9162a2a6c3b98cd919e60e244bf89870a960c5c1a385708fa71a8c4d180ef0b363f7c3a789ab11a62c5466a876e826f05641c240ef8fa603bc4c787410a8a1a8c4d1874f11b22a6c67940ef826e030462e86a313461d0403b807500f2015c077864b0c9a127c2c88993133e14e2077cc5d0126025c3e98641132e16bc09b80c10d46268c0778533133f2bcc5e540ef8d46268c09b8c5d0126025c3e98641132e16bc293899b178e23a43a0807700ea01e4285876f13261b042c9899f200a03ba09bcc5d0126025c3e98641132e1a8c4d187430e8215244c785af026e25ec6348339068225fc18b8319071207f410b899b0ee64014474899f11323436360865c98d304dc4bd8c5d0126025c3e98641132e1d042a4898f0b5e1a8c4d1807700ea01e402b85090ea6) (ReplayFast.packedGroup 6 0x1e5c35a500d80a61c1c6e486b90f3e402e3299009856a09aa803c0530b9a173c0058d549f57014c7d5877aa00b061c18b500391ee223c2fa8c4b0b5e366c49e87030c4a34843b9876f14b612ac13f87ac995332a42af50018036125c1364fff80a6124c03285c50296164a7fbc2ed05d6224a7f8c17f03a13fbe21e84749fcf05441c24fe58dee274a7efc21f04053f760e786469faf0b0c3984f9d87c60f8474e4f838a120b6c6f24f5580a61cb439582cd0a06352c57f87849e8f06bc05f4edb8d7e13d43954e0f8b5e17d464b850911ee23d447d886b173a2c544488c79061a15643b787731c1e10fc0b884670d9a3b6a660c7330e5a13d435f8cc10c493d162708e9e9e6b23d452f4f23879e0b6c19b4f17820601ea789c1c71d393c360298635039a34bc3984f07879e3b7e44b88f50f2533166628c2283cf079c12a4ebd8f9220341294e9b8c0e1e3c0ce8560972f118c37b8b969cfb10f47f74e5185b627126efc4bb093d371e2f686249b4b14246aecf5f0edd347e0d783e89a2b16642c8817d02b5343e02f85e899ef014c0088f0c99e3362450985a5143d29b628681ff14d9339e26285e899bf06141e346858a12349c39c846708ca20b43424a7f94fe2a3266ac0530026005400888ca99930aec4c7c053131d321e2858c8695430d045504c7585a631d236fc6c50dbd178e029817900c9177e2ef80610bc529a60128a68991f00e47a34c8785aa3c5a642c2d51f3931d619d8c7498df02346734c5d86b636c260dc4f11b8d2ede01c8f12974b194c7eb4b59882a3c8a59ac7491e5526ae3358fe6934f07b474d49a380a6004c00880151199266e06c80be932f014c5ac498f802639424c5c5af130f2c643ac490d943639f4523486f87461dfa332c2db0669025e060853680ef0bac3a3405380ee31bc02940958dee312a03cc5f10b421892029c9a300a6269c03c842b19ee025403b877a812b166c3328755131e234c02acaf318f1014e02a899b012e025402986bf10dd1eee0fe8ac281e334b42c840ef976e15b203cc07900aa266c07780770ce901e602a8c5c80ef01544cd86bf0dca269c029c90d130e014c02a899b069201d43a487ba80eb1a2c568405380a6263c07889970b5e2e9403c807700ea3a74029898f0a12260e169880092f716bc3e0490d9346014c4c780f1132e16bc6824321871e00b2058c0cf06760c0a048c33b1961014e02a899b00a6268c03b868f012a024460d8245190e0892029c0f1132e01dc03a805300f2262c74e8b3512f6301448688d311a22c545748d6f132632140748ea901621dc460483891306261c19083810bd60f241ef878f135532160788b3500f201dc03a898b1d3a25ec4868997180a234c58a8d6f1326146c3a685710a9131062fc8b74966b2cd402a899b190a083468a81fd00f201dc03a898b1d3a1d4c46988d1169a29946208986990b2cd402a899b012a0244346824698530394605c34b0631262e02a899b042e262c614874f11a62c543b8838918160c524c5c51d00aa266c225874d01e232142a2854d131631ee0728570931701544cd844b0a3a32142a685450032014c074812d1316118c3a788d915361a3404a8091048a0874343490d921a31ec4744c858b36341263dcb43180930261c7877097b30d1418a452585a6149445449738a122be202bc3571909015602b89ab00aa25cc4bd898706aa3eca0f9c1f30449226e21e81fd0a6e024e060831c80ab268c4b9897b012a024c44d89a717b201544c38347081e30061c4880680ab01544c34807900e1d3a02ac057135625cc4bd8351012a024c02a80531a3e103a44dc89b13452fde28f8108920b2d2c32e489b9316015c4d58c7b0e9e23445cc88d31696195c664877b0d7e196c5fe842b131e2414231889a97b3015c66a89aa92e725cc54788d917ee261c02b8d7f135525ce6048973134e015c4d58cd50cb925ce60489a700ae26ac03b807500f233545ec89731d3a1a444d18341180125ce60489a700ae26ac4c38cd5012625cc4d1874f11a62c543b883891701319e2338f3498c31c1c623c3df0f3d30067c28d9f13060e2460089869813302402b89ab0cae03c44cb807700ea01e46648c7b0ef61afc4c5865b08562414283851b132618642f68cf11f69302632b8c091992262c4c78c09186731845fe4c09931e015c4d589a719aa30ca5ecc0571356195c04b80950e661c1c5ec497383fa0254049809106923584206840f13060f2416d83890ee203f447488271d7a0cda49fc2d3066924162a289730a99226e0788f45132d20a60ee865c882f15c42a7408987461e1202bc0571346241460488d300f201dc03a889b1d3a0b5444b80f1132e23445748c67188e25ec5a68341165236645328833127e02241e7896b14be0ccc6ef85f11b3a1bdc4148a5b082e1fd440787d301463be41b54c6781e2265c2fc896a920b311c4bd80f1132e30244688b9915d2260c48285f90f1613746ea490580ae268c03c807700ea226c74e80f1132e311c4bd8c0911a62c5463389a71e3e368c4688a6515d202244828cdf0d961eb46474d078e0633ee3c682a30d05323e1a0893f0112323a66fc0f1132e368c1a0893f011224143b785b30f5a323e16980f91f05319e4c383a30cae33243bf4c47988e263c60488d117322ba407889970bea39645ae832b0a12)) (q (ReplayFast.packedGroup 6 0x194c87f51078102433400d8017212243de0ad806108a14336867801b21ee43343278671220a004c0ab81b30b2a34b4249844ea20b0bac15c826303f5440e1f283e7002544068288750a1ef433c87b50ff857a0ad435b50fd90662df286ed0dd148943ee44a8a8f15d223643c78751148943de00d8453089e193c3388061097243dc87cc1b30356165287bc0170026265c0ad82b50b2e1d140fd50e982f2056a867c083219e021487483f0a1e72d7c50750e9a1d2146c3098591091643ca87ac2d516f943ce00d90f18d1a1142874c01b21d2122c22750ef977a1d3a874d0cf010a020c87483f0a1db14244ef50eb8e9e28f2874d0cf0106006c00b90e902b6018422750b9a1722852874c6130b29433e3468691219d439e87388991956197c86950e791ee1e3a86ac08501060fba869ca3518aa281a867d0cf1eb20dbc3c183c90856435486985eb09d22e94872d0db217e4372871ca3d146e25bc52150e187f21cc286fc3471ea1434e867851b0036434c2c850dd947a28dc521893116da25ba86dca45148e1d3c5518976a1b31bdc51e50d78dee28d286ac01b215e434e2458450a1a329145238a1d218628ca867c68d219b006c22950af8c2642ba865c7d3147543261a68314a18f291c2fa8a30a18b28cc0158a1ca18716bc57a50c18bea28ba85fcbc90f1d42f62fa8a2aa1771d2c3a350b98b5e28aa85bc31506360d2c07550b5808213ca859c82511a61d3c4bf89bea16316bc4fa50af8b2242b628d8452a15712fc22750a582a206141c250a3830e06242cd8011002a1cfc85190a510fe1d4c4698b1519b2233444990a9868a0c5a851c0150022061c0c490a50ea605f40308fc7214641bc1ef89a2a147017c39f818902fa0e1413680611f8e0f244688ae911a62c542cd8011002a1cec3b7878d0f1e1afc37a85eb0d6a127485185c51191428e02f816100c20054008885f10821cf41ad81510b2629dc2e58fc719aa00741e485f52145429e0888330a14b1cfc19c833d062e224a851c78f11ee23d447d8b43162a22442d7875318621dcc312833d095a40da850d06f002233547908e931106210442f80310e9e234c46c88d1162a2a6c574876f0ee62cfc6cd8d07213f1b2c13f8a70a13b01942498dc8a1370b9435b86d71a5e3f9e7e98fe683530ae41f740b5835202d4084485788c6142423a885710054266030806307892b1e56386828c3f148430f5097842e3ba61a2831c97cb3ba45f2506f802641ba84ac4bf098a1922849c43d16962bcc6138a6d95723a0c29b8a6d0a61227e172889ea123146c7ac8d2d0b2d423e2a680c11d294236346872aa1171a347e7508985c62eb2843c74306312ace1068ab2a10b084c18e4e13827e384a841c38f181223bc1b250818fe6051283fc77b0efe0edc591507d8e1e1e7a83dc54b128603a283cc49b0d69321e06789db190e27f2838d06d20e141de6e8840aa0eb2bfc3c25073855e1cc2838c1b309e20af4837c011002a2302836c4f103660af4009506b90121f32834c49b202501163e18044920311dc480847aa0cf01942268544a0cb2c546b750638aca40642a44fff8c1a3ffa830c351039e04ca82fc2e905ce230282ec5091a4d3b8e35c86b503f209aa00fc6ff003d12ae2558ee299df1bdc67742998a120a643a7505b87620ebc0325057a0ae164a82cc51b17da415e2c8815120ab124c0324871875621c2829c5d30efd414619f89b09e4b1924792863ea0932fac824877d0ef6176c005436786d60d9c17082e307260e44535504f8dee342c61f504d84160c52825c77f0ef64126375800aa08f234c58a838f05aa15d466c50458b5629c27d3c3e31f4d410e13280129b9b1cf43cf453b8a760ee41dd8dcc8a771d1418d90430a762c8c3c150438e8a039c18d504187420e7c032503f875a0eac0324dcd8e8201945918dcca07b3ebc5f583ab1a9940ee2fe8ceea0731c2438580109f7f28bc2ce8a2480a7014c7df4fc780a63f1a7e6c0531f993f560298fd49f77014c7dd4faf80a63eba7e8c0531fa137f60298dfc8017014c0054b2380a62c8a36ec0530db935560298d549c13014c7044bb980a62ee2595c0531655354e0298d529c9b014c7264dcf80a6373a6e5c0531b9537660298dd89b93014c6e4401380a6004a008c0530021005602980149b77014c6dd4d4d80a635325b7c05316dd352e0298d4a9937014c64d4d2f80a634ba695c0531a552fae0298bea97c3014c5f04b6380a62d8a58dc05316352f560298bd497cb014c5f24aff80a62bfa5edc05317b529de0298a76956b014c55a404780a6011a032c05300c929ce0298a728dc3014c3704a7580a629d281bc27f1075397e1c2837f0356397a81ac50d0a1e0442819c2010cba09fc18050318daa1ae2817c0530b96171c032502d8f9a04f43ec502b851e086a814c05300161df4813c29106353a4e02980151d2534ce02986130c2a34ca812c741098e13242a64fcf80a6085c7e74fd380a63f4a811c29305220c72651c74f11b622444688ae911a62c542fa85090b5e312c6d18627194639a43c78195054e31ba810c5af1845407e02986e10d6d40762478590883706cc20d4ebb9d76157280dc4510a99406602985d10baa019280bccad0d0540562e38596a0271aec35a82b704d5404602980130022005443f500b8d6a402c35c500f8e76) (ReplayFast.packedGroup 6 0x40bc8c691890b160f0481785c90a7a150c2e585bf0846107c21085211bba0f2421591510262432c85d436f867a2742098c52100320f241f283df231600540ea81090e5213942cc837b06de0a540fe8237042604c47fa918f8fa627da8c6c2610d7542ee2cc83792175462e1f283e7002a184c38684f2a3130f048c3c4c521e145460d99150a30b220c3e988c6a307275c4bf89c09b4f184c3888da6a0e30b94838518186f616628bfd0a319a945f60d983f0a2f714f45ee517993d233644ea50b396321d3a68fc3c907d2347c85981a5026208ec09951778b8a01928bac509143545ce50b8931143945c650d8c711485240e4358b43120545be7f28a5ea2cb23a44718b4315d21d3c3c68a44a2c7061c0c4831aa19b020c866510981fa26ba6eec68d1bb92eee5dd8c789bbb0f0488491650366160c6ee916314a645b62788014a16727f44ed916b0ee6457458a90b313a945ae1c789c696772cec4684455898a115422b51098782162c2df916b22da06cc8845073857a41ca8b6c58b22d6146c8b6915107e1115628d8ecf08aa11428b6c3c10b16146c0428d2d22c6115600c8454a2d70f042c585bf098a45940d9879b0c264494839801508a145a666a8d33002a004c00888bd1106459e36087a8a2cb162c28d83c122c600642108454a2c70f048b0c4c508a1457e8ae912b946e28f4521912b151e25ba8aec74f11a6456e58a91538ee627f222ac4550b31454604181ab1a5a1662884c61d219b02141f8495f8016345a481c74f18f228622c5c3c1098a115a22ac17d0356056a1e0c3c9219a257c22a83c10cce19c487f858b089644244819153229201fc8a85153a0b22fb4130836f0d6e1c7c14a49038a36240c3cd87990d6e0ddc3a349038a3641645f6826106f21adc3cb8b8a8b17240c0d9845512be0f0433390ff0b1643341e4914122b213c400a91518d164542481c95f08aa4504481458b8782199c22a895f22a61e6c3cc91590d6e162c1bb8b8aa0e33f4c18d43c1a2ba0f0422a915b22be257c8669109229217ac1e48ecf22b21bd42789071002a22cc6c38792a2bb11548ad895f0f3645728afc45512be0af48aececf22b1456e89083c0a2a743344af84551522187c1ef88cca23f1c1c35b43c188aa257c86683c121f23fcc481915322b213c488f51598d6a1ae43a0837b0b2d454e15e8a5300f9240e2c885950e820dec35d445588aa240c884895f0cce43fc8a983f0a2a300448a85153920644244af84550cce43fc866915318361e6c30586b7224a09ac8abc2810e61454e87f8bed11ca056c02f90090d6e1c1c1f8490392be115433390ff219a454c0d98c1b002a240a8a9c95f08aa199c866861f1205239629188e500213b360d5807b0a46164a481d14122a6113a22ad157219a257c22a910907e243344af84552212455c28d8a63002a44843cd8ecd120611428abc95f057a3b346ee5155867e26ea7faca3713aa197c5a590b288ab0f0487c8ddd08aa446c2c88c1b09e23fd4481c063201511561e08903002a165c22a874122a7018c8094ddd857a37748055151918217ac85f88c6a29f32b4498514d918e42fc460514b952244b42c85149802213a47f9c5231fe5451e52291330ea1451682d8cbb85d232ea8a1c2d52105257e346895e99df1424677514189721084227513fa0b60c6a89ec509175f2ebc63c513b93d2275416a8364a27332b46294c35986a242a89bd0ed0f7226ba861c5070a42148c465801d1192430c463510591a22ba462b50f79bce24c262bc93113f1257e86683c90856441428d910921ee42440ac836f02a21e0c89685910bd6315c1ed83df12be1824837801519aa22f4441896f112a2ece37b8bb292bf18744af84f109ca111c897cefb00c9432e2f5912e98af441428d90f7219a42440ac912d0b220dbc3c1837902a20dec88483c90856315c1f782af00fa111c03282950d22432a898c6f70f25432e0fe85eb2196437262bc51b0b220f9488e8799002a315a897c42b21c944b6696842100fd43de882910921ee0fc415e912d22620abc8975135946e28f45218a0b172f1b045cb5133867a27625bec2d510622df2898d0f7220a44241f880850c3a44b2897d10f21224444776512da20a146c04280f0a25723643a789faa2531bdc51f5123a24a1cc287bd105212206ac89186130f36182c8929073002a004487b512786960c5a892c4bf0a09448e88291218a36445e7678590a20b1dec86691050d2244841e090f9079210ac8919117223d448e1e085910a42114a551caa312dd44861e090f9223a447e00a8452a1f7292c4fd50e3a1f6441c3c788f716861d44871511d8c26164488dc5210a4601fa481c0150022240c22a511988c6417288bc5eb0c12436c3c788f711ea2d0c58a874f143228dc51e8a43204228ba88acee50f05444e0fe823ca22302bc8745105855e0af48828730a21b1484291807c87f71d941fd8648a20f25dc5235105897e115a873c4bf0e61433e03080630785433686790cd2212004c87391070c9e19c48825107a19e43348848013055e0af400d8731097e1142873d0cf219a442400982b5057a146c883864f089a1adc8738d2d0b22004c15e82af221a1874887c6310e61443615782bd0c16442e2828730a21306cc0d58beca1cf146c00b9108a197439c86551098a9243a48485107a20e))))) (q (q (q (ReplayFast.packedGroup 6 0x38fc346925108d204c490381571d9e42bc009870f04c6088c16282bea3371c3c8cd5267947a290c9228a369c7f494423481f5229617ac7278ff3118e224c45e833d1c7e11a4928868d2296393c7f9807d08561dec8b4522f8bd6182491790d0a4cb16442c984b902a20192931c3ab0f05494628d9250a4c3089c15f525f867a327e64f8754a4bb0ca444b5185971a27ba6b5c8ab0d390976134838683eb11a409882e524a207d42628543205e3f4c6b5907083eb1a442349251085609742a0925d1d9e3fcc0fa9184a4ab0b941ce90dea30b0b9492a81fd0416461292acc0b0ae1484e68d88c09113496c4fb41f58262494428d846904ba150492e82e524623b3c7f9919f0c1217ac7558b71085649543a587471112082c5d2801303ea07e418c8f9721b60b1419c89fb24260afa444c5eb111149763389257889a41c212ed2510a36152406f80e71fb611a45b8813108561a3412e84b90b2217ac92b8888a4b34964459525788d2494428d842b02622dc47ed854901ce037c346825d097216442f580471d5612fc172820b24ae2e9485784f121b6497418a82390e6149769198389073a27ec8288d1b1b3e435c92dc6c113f109761728fd300ca0dfc12e8261118e220c46591671179222646388b31112496607e8d50a4af0b94105801304c6088c162837f062208f271fce3f118148ce5218a47147e2834919874ea4ab182c3d0873d0b2149463468452a48f16bc50b524592de295c6165195a32a28e2921cd0714e13c560ab860d0b291a8e172839d1e2a1a8a8cbc60b0c7d42ee383909c88d3465c23492450a36490c92390bb1d9e018403184c5249e1d6c2c885971d562ac430e801701760214384925092cf02144b351d7a1ae475a929d0dd2381494613586b8a49f146c8de8548a32f11a492285631dda490c8cb851b1d9e46f2926c51b237a4244696924b81064442923c13108d249149219246a493295c32d52478a361d2485d87a11d9e018480a879f0c2a184c3879198a48b114c921c68b08d13e1e3a48f86a27f451489f82e7118d3a1e7438fa2a48331c44f8523f971a283291ecefb0f461394892523b8ee648e68b589daa46f03f471052358dee230a919c6f7181948c62b28fdaa4571654915815aa45f48bc3a78a3d141633bc50c522f91a623445798ae90f161bdc916ca3f145a00ac50b522b8a461642914ca5f13b5489e82d8bd8a41b30d490652258e7a3aaa911c9eb13c616bc4ef50d1a43e4342910d0c11489487e2848a1ca43b18d4205521b971a282a90cc60d17da46ec0d192178e3a191290ac60d0b2a068c322491989322462909c6f51a350b0612d82c10529484682181fa922b126448a520f8bea278a906cd930b75482e24c86090b2148264f889fd005627d2903c5930b2e184c696520586d20d8c901c199028d48065c68a04a3ff011c1ac823c86c30b6c1b051fd86d20d9414f8254a3f7052c03251f98022053c8e68064a3ef182c8f291f58e0e1e8a8f9cad9121d47c6383908c918b05ec46244698d1a11a21e5c36506d20f2c1e68251122e254452e51ef88c60b6c69351ed97f22802736c1851cd947ae02f814f00fa09aa8f4ce0d13291dd63ba8590a3cf101c20583511abd479669691c50c261e8a8f1c31b13f64786728874f11a6225c8efc50913e141ae8358202a3bb43bc0b98af4a3b737943a740ad943a320c4e1403d815a00f28ecc6b5056e1aea8ebca5f13c947564e891d3867a0c0a8e8ca1b13ae293c4e051cf841207ea8e6c71304b61ada8e5c7a5238a16428e4c2130629471e18b8235063547162758d2ca15b0a1418d4469a15a11a28e1c38f06d1458632990430d6d11a68b08468a247194c12f86ba88d311a4878806100c612e4229919f0b2e46f47558ab1002e40e435c826b0a920214162910f224546ee0a58155237601928e0c9ff237f312c4fa51bd8b22390c2cb51bb9cb601ea8dcc0df119946de5fc8a0ca22f0da48b589fc9f4b087c3d38ed49ca30b4c7284469a15a11a2721c1ad222111a67218469222e3e9476784510b2e0184558874b017546865748d6496db27a451b8a3d14861b044b58b6d0cb5438e87187512352234c5a591a0a36b2ba46394e43a33e3e942f5842b1c86436a8d9c9fb23631d3c46891af95d246b63c590dd8dee27e2721d0dd0e9e234c4688b4b15d2390c8d0878ea35744d43a788d311b223445a18b4b178a2ba4782878f0f16435c3e9865b004a09f4894896f12d2279c516893d1a42385a8d4c3cf13d546861e791a0a34f28ec5208a47220e295c61151a5948a441c4e18ac9951e0cfc5644e4393d6390c51f51a1a34227928d1c2db079e355c52f8e21001e3a9459f83931b3a00d453851a192de279a8cfcecf08a213142c8519d96ba24c451650dd93d20f3c86e4fa5a15a3e92234c5c908d1466e1638730a2d3184c30a9168a33300440ad51978b7e11a2875c899168625bc8754e6b9cd61d3a8caca37142a42e46384fa59d9e11442298061097e131480a90af1f4a056c008870f23270b14398518ba31627e28c8ca0d1486118c8288d46a31745ac61689f6a31327dc61189f882631a44098516d86920c5a85dc68b08a13fd67dc8a769bbb0ad4157829482631a34098458b8846108429086bb21fe294c1bd8599036645b21e0c3e50c260052098d189084610846ee83c10b16) (q (ReplayFast.packedGroup 6 0x172c28d89030b3604c421587a10e7e461c00c801b0842166405a815b0102068c116827108d2084c7cb831b0712457a234c2cb085611a41df8f53052a07f48c74469859610ac91e840b0dea0e247a9874f11a6236458a8a9b0ee648fa116c70714a502d60988903084607d4262868d230e1084639902f059614f43d0851b0b3202d42df873b0b92150c2cd842b231a055c48a80150e1e096423482bf07120874115822d24ce04d48654c738e1a1e8a5afcb5f14192456165904123cd108e0fa85c90d1a16fc81785430b3610ac48a91870846469c91991350e9e234c58a91888847108c2108a5314de463437a8285050649ac18e8339069631cc91091c1220149ae93592210e9e47064688ae9238124560fa85c90d1a16fc817851b1206166c098842b230e10842cc9275234e48cc89a874f11a623644688b1515362ba43b790d30d8228b42fa891516b949d61668a6f050a479a939c2cd20820a52892c2850d753e36820838299532e342318ca892071a444814ee588163e34203490383ea13144818e878d1a115a481c90303ea17247439187089616fc2cd842b1dca184c8b49125233627ec938c74f23c7234c58a90d1a31227f27a9c9d5148627a41c792669dcb112c7724e87826207d42c2902f0b92461c22585bf0a86172c29e89030b3610ac743861322d24494387919b058609647a982bf070608741c4822b045a499c09c90cb8e9e2c648c84e87a30e07d42df85c90896240c2f5859b0856432c48ad0db246644d474390b29207461c211801b03ea160c262842b14a629bc48a91d90dea478c00a92711206404c02f82850efa17a2481c6150bd6166c1308a7721a21e2c48188f6a4e3461c0fa85830846476448a80150c2a1724537902f05060a0414282610a86069c52986f50bd6166c098840b24d60c7419c8c7393fe36c468d8c72a4d727f491d88e911c62d0c574874f0f1629128c3d18703e941764f58a0d1462286c23185f505b64172930c5671fb5491e2b18642a3c718243068014a3670b943a351aba48e28b28cac2e5073a0d2488a512b913232ac32d90d2a22b0dfc1558406a1e326742dd50e3940e446450a41f58d2207d21b9cae917322eb43c7832b1cb107d60fa84210a420dcc2c84ab1852a1ca4322437383ea1084290801906e62ac42cb8eab22293f5e2848a189dcb10ac86d85eb219644d48d592330e9e3a1c4698b150ee612cc3b84c158dee230a5b6cc1513692ac6558860b0c2644940fa852108423aac00a84230cce0dcc00c85971dca46f4098919b16da10ac895842b0e9e234c5a589fd13ee496c32d4b6d8e1e19c4225879f0e7e478a558c42b026207d41b9852108423aac21186670b2e00647728ab102ee1a345b685eb23652db62f584090672436c8718b6c95470b1c20543739f5e0dca461d0f114110dce0fa85210842165c0a884230cce0dcc3058eab0c26005489292610bd610ac7eb88c31486286c3a7850911a22e648db48c3a32a2a8c51e8a0b1432230c5174aa38e9e2a8c9094fd78e1e111c7eb8064a4c31124032870f1fad48be7e9837e990727c464189b0a427282453d90f1942e439e2848bf891871b047f6446984b2498414a437383ea108429085971d56108c333846902a20dcc17285eb026210ac9098015058a439c1bf83891fa6499c93584bf11850dce1b981f5084214842cb8eab0846199c23481510bd610ac86d90f10712499c9098015224a0b144615213885648bc928844705960192878c42b08d2436c0a885eb0262484c03284bf088e48bc00a82c50e621bd48f390f0a42717ac1659251002a09649098294a4a31394278873086e707d421085210b2e3aac211866708d217ac304801503ea108421186670a42165c0a8813108560b141b990e706fe0e24933926b24a2230c25f9040a4a349ac9338a4b21ba346a873c259056e439c0324373858a10ac1b9837d21b6484c14a8065097e230c89a5213844e08d415f84070dea43c64fd8fcb9496346a234c1510a4210ac338844b08920194917801504b20b0c14a83730e9611a2639cd871415199e2908eab1232476400a44698cce1d1a229c7491a7107d6348813108d2114c7e592710bd649440fa8c7321e212e47f98597118e224c1ba833d0d721bd43839212a4e32e942c6825c9a3b1d0c2c68d1c98e73f2c2f5845324a211a40fa81311ac643c40308063097212fc7f98eab118e224c03e807f067a1d444688ae918e61d0c1bf86af119a49be167873098e742ec84e8c7320dd358e1758d62a4db061405f52698b2e0dd435d425d85d60972857c61505da056422f91489f9749442c884b921e12e5e3838fca88a742bc34692690bd62e5c2298b1b236746cc4ff50e584460afa71fcd511d862a625cbd25108d249a47278eab0bd642bc71f82eb03b61a34098842b24de0dfc13180130c12436c8729233172e1d3c743926c972f28f45058b97146d3a1e3a788d311b2234446d8b4b178a2a6c57488911e0a434c3c5865b0fa625bc15386cd0eda00944b48a091d0e28b2937d0f1097e018c34690af03ea11a492892691c9e165c0a885eb08560e241e382cf24ce230c935526d91a623644688b43162a2f1454d8b990ee23c1486986c10d9a25a44978a09145a35447618bf91daa029c3d348c38e621bd4461526b947629049228a46a4d31a34928919ea15f) (ReplayFast.packedGroup 6 0x31e34685eb11be1d3c46c8a9b262a23445748cf525b208e406390570b1e09a465150a1803a16bc464458f8e8a1d0435b86bb0dea163c3c68e3787920e1a063c74f11b22a6c96c88d316962d9c4688ae9162a2bcc2f58cf51c6e09a41338ca3214217a4249859902b2224c00e88c91166217c465833d0bf217ec6328d071e3e07fc0634ca38a46431c449801d19462322850c18702a2166424c90a11e8f0bb493f8f47002138de3a788d915364b642f58cf51c6e17a42498ba50d761d042cc81592143224c00e88c91946232a71bc59b02c205440c48f3b070a04dc1e4874305d649e47b8807b214108e62f588df0e9e236454d931519ea08e454890570e8238dc134918e9c6f3f9c24986ba99eb194424d92791ee231ca11cc2e511be1d3c46c8a9b0bd64c5467a871f04660b3c11c931b1c6e0184249909d0e820c541ba85989c6f01947e98187063933d62f588df0e9e236454d931511a22ba471b834501ea0e7467a82692632124c889852316f1444e459803b007e444c6325319873a0b94802d00500c933d61728fe706fe124c1e48cf50d7138de46f874f11b22a6c2f59315263609a498c85231c6e007298cc26911be1d3c46c8a9b0bd64c5498e84932632166298ec065263a430e0a885989c6f148c71b90c2a63b1264358910aa63717ac7f38493174a1aec98c87410b314c660ac88cc9fcf0b947f38064a62b343c165861f152209840319315119a194c1758b539cb62d4c8e74aed8e822bb246fc0b525b617ac98588df22ee019430f8a9120ae05443a085070e9e234c46c88d116962bcc58a8a9b15d22d9c96c8aed1126217c465801d1e3e00346838ac125912bb6134825d15da1ada46fd2db0bd609841658a6f262a237c54888cd0ca608241758e5b03f62b1e37a821d14962b1a98bc6531ee2004a46fc26114de166c46f5315a0824c3c07a48df91be27f2989c7410b0e4632988c043095a11ea46fc9f111be4c3e14a813703fa082463288b2a61702d496d914d1fa60194985930d839a2e0296dc50325b54c2e985823304723f528a6c3a505964532985c2e525d23f4c8a6806522ee054430f838504d20ad476683eea29b098410982949d0f0b947e9914c995b28f437b89a1126613543c58cad1d0d4c2674981571e524a6a83ccdd9118e194483c4dd98ca60bac6ec530785da49fa982c70108ce1a02981c6cb1c62295c6185059a05e4162980d28900c94bfe4b589e2a5fb368c53850e997da187c95c8909237643a297dcfd305ca0f2497352f997b627da21fc6270c4a065442a886109f610fc256865aa5ef002c3c152f596ea385c3c752f39db2385a978c0af06354bbe4f192ed9c2e3b5e2dc8ed69f171eb47c5512f9a5e44ba972d05b05ca4b9453052eb8e160b1c1ed8f0d08154ba67e982e525cf0e04972c37f02a24b72971c6d7016a4b6a46bc65111ad4b8650d843f22e24b7e259865aa5bb098403252db8dae124c2e084ca801b2c545a586cb001a196a96cc039006e1a1a96bc8d3169638c44688ae911b22a6c6838b67162a2bcc3c486830d0200dc26d92c8a5ab4b4485e52d394ee415a968c5c31c154b3e3818d94a59b12c43b74c69872e31a27e1c5b31f854b2e02887ad10ca296c27d81950c5132ce2158cb3016949d661885af1a423a8493a52c98c0e296c3d692c78b723e443b94e31887e1b2c32d4cc58b86412a26ac78b11ea22ac58a88f711323314686896f185a2abc257827b02ea13547188484a58b234c46c88d116962c5454d8ae91a1a25bc6118c2d18a6341c498827b095e05d478d52c396962c5465352c183464afe0bb81d09fd321947f452bd91562c546119281155d4aee37b89e6a573037c48452b78106183421252b5915e23e2959c0e10639294628d8a50a56305f42cc4a95969a2c546048abd0d7e2a5261ec8d3162a2d0c1c78c090d7e30f2957d29b205e3b22956c33d13914aae19e89caa513146c0739288a553053c2c944778f6a219423b4c3d906a23dc1b1878d049230f2953c38f05aa0d8a23bc47708f212a427e52a58c0e1e4a951c51b0b7e48c2337c66f016945361c286ab1fe6165c3a28521070a0e0413483c922994a8682b85950e8a4a7e3558384a53b0e7c143837ea53740bc5f65299941a4a5e50085af14094a5619e82d318b545268a48a90a527184c552529188c62832947c70d0e614a3653b877aa33b2ba48ce413785da04da945c46b08512eae5d5878ca51340bc2a6518785ca05648c38a90a50f4a0434d52858a424a0e2c9859102a2123c03252818b3611f42c8527f82b22a4479483810b3240bc8bb8189097617a2749c0111d2549f62848d0095db0f2437a8aeca4f71d141c34f718e163dc28bbc5c122ed49e624c87090d692a8e1ed8aa2a4ef342c5c64c15982a2342768c3951da130565748b99182a1e2a93ad0370ee531ee2a28c7b0a9949ae6c38c4aa47b1c0c42a522f9e5240ba8e0c28f205d33b637b8ceca34f125400a4d0f80c6343a8c7c5f51191461e2cc84bb1fa6457e59e8385056a09b289ac64d2197193c4664f97851e0f1a7a9c15914c13a1e6298a3c98e7148400a81570b3107d638787a2816b07d426280b51d0d2456142877c92070f3c4ff4469971a2802211c63b081509c651e8c71142d02d634880b4826341c41728283245d02d621181f50d1a17242df902f0a86))) (q (q (ReplayFast.packedGroup 6 0x3b642d785b312b2263448f89cb1a0e215478f87c88407234c58a8a13132a080c16a8f1f25ae30f246fc7730ede09fc46f520ba0d202d42f592db22ee0194954816111a22ba446c8a9b11a64c5c906865324160b541e78c3ca4172c545798b4b1392272c4be890f1292482a98bc8d115d2236454d88d3162a277c4e28913129a260443f8f1f001a341c7b387c925ae063459f8854a16f089c06385eb262e42dc99390558a46164c2c8814f20a94c9e17888d320d217d41014f678ca649e47b3801284072d2c5028927142626544b088c9001a10f40ed8bfd15721b341018f7310164c968ee87d0a63b234c58a89dd13be278c9118fed263a1dca85bc0c7044e234c58a90690bd6166c85b877305d20e24992849300ca08d60c3823522c54c9617485230b3202bc8e34235846a0c5a049c1fd012541a600d865120d142de06388d3162a166c3b982f1044e4c5c3b7931d07261b2c13f8389264a17e42fd932704160b9c8b182e7041642da993c8d115d2236454d803110be21049215325940a249c509899512c2232421e87c903b6392c57a531d8d96234c57989dd13be244c4c0843d0a6e05c481b5317816a17ac96d917700ca4c5c954c52325514c5e2f591770c3e02d496d8065241a4906920871d262318fc32292c9839615ba920c65324f20b9c10591610382190c2b780e11815486692089ef087a27c2906c8d115d2236454d88d3162a2bcc5a5801d006222cc42f8841241710f40068d070c0a1f4c32d827d259147fe46689a31ecf1c2c8b04227818e17ac3468227147242f44f28999125609cc3499039142a1d3c4698b151ece274466c8c0918d216dc7cc4f67a0720b2c02f82131ece23944fb4f678b3632444fb8ecb868a2e0498d831d263a03aa113c0c70bd61a3411390391d96431a63bc651093610a463b8dc89d971a342f580c7044e40e405a8ecb17da47fc3a788d1112602bc484489397da187c165805f016a056c44981ab03464c841df840d06a23d9c48451ff8a3631ea765c68d0bd6031c113903904e6166c765874f11a623644688b1515362ba446fc7730ede1b2c8d185f90bf6237c66c839312fa243c4a4924291bf244c46f51a393c633644e748df938a25344c088de9d97166c109874f11a62c546488cbb0b36146c16580b51d96194424d842924f211aa81cc51b00c616fc410861f2432444480d4227818e17ac11390c70e9e23445328ae911a620cc58a8d0f0c3e017c81c91ff1126148c2c9813b1ca22eb48768509131a247c955800d234547fe1658e5b26421bd41c4877314be488a81ccd0f0c3e0b2c03191ff0a46164c2c88155093240e488551ff9d96488c8508e5b0dea297a765c21319224c84160c07d007d089e06385eb23fe0b0467e8226858309cc349893712e2283450d89eb18ca1d3c46988d116962bb416088b513ae12cc16a81ff0da22eb45a9ce4b11610b0647289fc844f47fc063874f16a60b2c02f85eb0ae6234c46888db16962d344198b47262e4c942918593241604ec0aa91992072096c1138e51175a43b4765862104e60b0498d81fd0cbe19742588529131a272c955920c844f0efc14a822726214c962f5861f0596017c99288930ca6396c93c871d0e1619140e380129127224c03d887f05aa056c5d685070b254c961df932111994c5e30f82cb24761dcc1c49321262e148c2c9920b02aa00441608e5103fa2eb48768cd9139231944e553218412097c14a4b538bd623945a9874e91cb084c165805f00c60d1482d927f26360b0418e88e501d52d4e46c8a9b0bd6187c99088cd0ca6097c1738b52a643084c16585230b26482c0578155002240e412d86b7210e08ac988c3eb057d47fe13980c70d26166c8ff88b519fa4c8245ac93712e2283450d89d7087a31943a78af503fe234c46c850f0a1a1ebc7258af310d22f1445a87c30a6e1b440679310a647010c23d53218e9e234c2cd8e51112e43b466c931f8a12272a98ec1c70c7640e4398531b86a24c660e7840ea62f21fc66c8892a3ff33f48ff52a18ca2126c46751ff84e64c5410982cb19224a8414a865104b649e48ff8014a62b283450d92f1887a31c2950c213059609cc2f58c91052a097c12d803f0a46463c2cc8499002247fe93f91ff0e9d49fe0e38b80a3ff27c44f788d915364b644688ae91a0e234c5a58b67178a2bcc3b786cb087a3c148e7d2c925ae2cfa8c7c2e925e100fe03d807f007600fc11e8ca3868a268a063c5eb0d1a031c35f86d91a5e41640a8874f11a62d2c58a8ca322272bb451c4ca38d7e1dbc3b8859b07124a82576ca0d17fa286a563c15122ee4a8411cc1810c89031e34680c70bd602d43a782392179163e2498ba48473234457488d3162a28e467a92db047245dc0328a9120ae05445768882847333d4130858f0472166c54885932416220c0ab931684731dcc4fb838924e604dc1048882818f1a3406382390bd641648a6826100c6328c329820905d6396c8e79273158d328e2f59059229a0b2c130806304e6146c67a8ca302b20bb493f81370b320e7c14784990a0a41cc7a380d9044a47fa651c8c9112600c4420885f119617e42fd874f11a623644688b15001a2a6c57488df9b46490a11cc51b0bd633d42df882124162a4482b815102ae4c5c46685bf0a3645341658261016a4b6c1cf9273046a103c0e780e92035) (ReplayFast.packedGroup 6 0xd9c474889910d6200461d8ab90a1e14340ff87af0f9a16e40688e6086cf27a416a838f087a1dcc2db83670cbe225444e8bad0f7e14ac1834367934231a449987c9101a1fcc16a838f087a1a4c4b6857309ae07fc4338e4b100220d48fe819b1cce051a1aec0c709b627a450c8a4314161a3451b89a112da24cc2f5857305e20d9c5178227018e15cc346893312da268451b8a0b1486286426d89e905e20d9c51785eb06ba41a43f04367887a4c0c2d78fed0d9a29b480e88e911c622644358cab10620d9a536c43d11ee23d444c886b195620cc1b3cab906ce14c23f0c0b522ee1f821aec0c709b6290c910827305e227a4505868d146e286421e89a112da24cc2f5857306ba23a4471889910d632ac4188c3b15720d9c29888010b720b8483543679ee614340ee81df0d061e2426f836703363a221aec2130596017c1ae88e513f5136e0638a191486282c3468a37134225b449985eb09b627545368a2f19f6089e39186d9044e34ba67dd14d239d29b621e85f90bf64c0c2d78fed19f61b34474889910d629b267dcf1f18d21f2442a8703241a228447a8cfaa41b10f45a58af314d9473e67a80b525b645dc0329057152205443a088c704ba09a47b381a5242e1ada8a6ccf505963b2c1cf89fa985714dc29880d11855136e0638a191486282c3468a370bd6415426d86bf0e4634bc7f68ac7145d136e06384daa0ab1b648a6501d8bf217ec76c92f30f9248f43c64ecb84c204dc99088c68fc34b6c03292412552231a26bc43d18d207fc3e48e4b10b22eb416c87a708ba1f8426b848889b717ac985922086bb166c6488ecb13f5031e3468573018e0d744cc90d7140e28d451c874f11a6236446888ab15362ba461f8c5312620a8c26d8bb708ba203c4248c0f079e0c8c79386c904ee367a1aec0c70ae60d744d28a3f141a44a43a78c0391a623644688b4b11562a6c5748c3f18a624c415184db176e11744078849181e0f3c79386c504ea19721aecc03018e1a341ae874e98b3146c2a2435d8a3617ac4698b1506ba1afc392876f0b36316437984bd0b2131664698b150d7e1dc45a5865d03fa316496b920d1eff274c1c789e698b3018c46991cf1faa0d1496b89f886bb234c5a58cb30ae63164940901d1efe234c5a586c11f362c5461688d115d222ac37b92c512621a741ae89809eff234c58a89e71da641547bf501da05e234c944806525ae234c58a89e71da6407482ac2cf13f13b4e3668ed2a03b4ae428d85eb20aa082c80e88bca503234c5a58c5911a22ba44558b150ae609cc16591cf1efe1b046868c2d03fa0e2414a82490d3a1e244984f7f91a22ba446c8a9b11a62c544ce8969125e279c4e9800d1a0e4a044698b1519b20b541c7800d125e26744198b4d0a4e18842dd89f91b2605a419c834106ca26f41e48f7ea39f09cc469821325ae41564688ae911b22a6c4698b15133a25a449789e7001a341c82a91cf0bf217ec76c8a70a0ab282446c8a9b2546011c2318687043a4bf262cc8d30a3617ac96b8a0920aa40bc94d8a910b224a0c0a88157117a019425b848b00260b1446c8a9b18b14bf611e834513f1415646992d70596415490652d78a3617ac37b92bca41b09cc4688a6515d2236454d88d3162a26744b4892f1412274c0068d07241a4a068e785f90bf64bf2906c9d3059627e41cf931b137a482e5c690b78f1225fa82ac06311a622ac58a851b0bd60e9410982e5052a489c12489f90d82308c940869e9807031c3468c03179f435c5738a0695db2f3c5764c03818e1d3c46988d911a241545a58a9b15d224dc4b889a5147e283450d8aed187e314c4988c65087a309c3628c02a0ab42dc82a51cf945a249c4ca92c4a16f234c5a590b70d823e6c5fe8989258942de4698b4b1c62234457488d915362c54579899d12d224bc5048d0718ca2ff413e91cea0ab285c4c6891f2589300e15181dd1e362edc73b91dc88af26342dd42038d821b2c3b6899d125e282450b843d0b722c143d687c510c6010c48040c78bd61a3410186bf0e461b6469780c720aa28e450a82270e9e300c51540c784061b5c69786d90e461afc06385eb0d1a115c82ac51b205e4a6c2c88179187b3b3c484445782c217ac22b82270e9e234c5a58b15187a2bb43b78c09244530f63a788d316963e6c4688ae911b22a6c58a8c3d263a1dc43b78391253241545fe8a12a0ab17e42fd85af0b6625644c69242844f45dc9884203818e17ac346822720d2080c82a851b205e42dc94d5055818e1a3410189e5142a1d3c468905513a23dee16a8f7aa0ab080c063822720d217ac3469055217942de2c8849300ca052c0a78f671105415605a92db22ee019492092a91105080e11380b5018e1a4c2f588df040624dc4b88a0d143627ac632874f11a623445a58aed04fa30f417882d503fe22d45d68e4b096622c43684c3d94362834632874f11a62d2c576827d11b22a6c4198af3087a27ac4d28971126e1a4c2b98c3d146217e42fd8e891be647747224e898e6e143c7b981dd03be1a0c3c4870306d60d8c3e781671d1130f650d8a0d18ca09f44d289370d264b6c98a80650966058472248df8a3640bc94d85910926178c48442038e9e031c11390690bd6234c46c88d1162a2a6c57490b72416237c2cd922320aa234457488d91536234c58a90a10ca63d9c0c682030bf2)) (q (ReplayFast.packedGroup 6 0x22740638ceb134224cc45a841d1e2723dc74bcb9d19561a1c7618e879532157a20ec5bf0f161e3c37a83c918b210744fd43678d1a0d9c0638a07133224ac2318d510e9e23644688a9b15d22e645ba8dfb9d862a6434343679792031c1b3874f11b22a6c3c784631aa20cbc3434df78b7e146c2a2890901ce34bc03290e90596443a67dc51b093631dc0a885cb0b2d2d5e28d82cf16ae31642b88351208210140938908978f06746a84b578dae124c80a86b906ea479a5a9c08f01163a5a576c4631ba922d605a8ecf1e7e34ba1b3c0c7141a0d9c45a8bc9139227744c4895512361a4c5ba8f74916b27744c4895512362f1c44788e911ee3b4c5ba878f079227bc3f08a051db24bcc2d98ea086cf28341ae80c706ce272445a8a050e9e234c4688b15001a2ba478f8da312362624502895516ea1e2c381874f16ae4b2a45ac89d255a1d4446988d116962ba465985bf0f161e3c37a83c918b227bc20ec2cf2082102c31e81cd225d0d9e28d9055205e0d9c36b889d016a31ea1b3d02f25d23f9c032837b25123a1c05a435d8d26031c346857306ba24cc4b689a1146e282c5218a1919d60d9c4ea841d10e62864244d0e71415107621e8b4b162a2ae47188f1f18d207fc3e487cd10b2392c244889705b21ebc22e841c86cf290c50c836713d237dc50c89e9141633ac5a58b151c623b4c45a89a112da24cc3c783c925e627ec3f08a2e86cf282c1b3887321cd0d9e505843d1696196c35f8367116b23dc5ce90e686cf1e2c3c786f5079241e47a989fa86bb031c346836706ba22d46fd89e4916b1a4c67d893712e2283450d8aed13d6275c632827d05aa1d3c0ff88b511a612cc44b8b530da133ee3498f1319d633ec4ac898d123e277c4e58f758e9e0b541c788d311a22c545a68833001a2ba466c8ed30f1e3a8c70b880f02e605a41838f7383fe47f267dcceb087a31943a7802511a623644688b4b15e62c540068bc515362ba45fe8f0525b21e3c3668cfb25da2712789c91b12aa26244ee8a0113921d3c46988d1162a00345748ed318d24bd21aec35d1ccf281c50a84d78e9e23445cc90e686bb1a4c1ae893712e226945068a1b15da275c21e8c65040207fc45a84b30da222c445b8e4b26490d7626b874f11a6236446888db16862d2c54d8ae911222d9c68392d916ea47a41ae883515d2003458a8af3169610f46328bfd04fa33ec93a89ce86bb0d7450044d7913a1d3c46988d911a22f1454d8ae91a0e2dd43c5878f09ae4b6437a883507922d2c5b3800d162a2bcc21e8c6517fa3c1413e86bf19f6271c16790410e620a6c205850104ce3c4a67dcc6903fe1f247258bad14db0be429a44d7940227244c4895512362c540068f1f18d23e2a1b3c693018e1a341b384d712e2269451c8a0d14362bb44f58ceb18ca1d3c13e88d111b62ba4448878f079227f475187e110b628c472486d089af031c34684d705e224ac4cc8965140e28543a788d311a2236c5a18b1515d222443c783c913ee1f845158e4924e91f8644e88f089af0d9c17880c70fc233ac26b874f11a6236446888db16862d2c58a800d15362ba44488b6725b21e3c8f48a6d1426277c5ecced325e529b63c7800d162a2d2c5fe86cd24ea4bba26bc7e106ce031c44e84d700ca05845e48ceb0f1e0f2447889f1087a31943a7802511a623645a5800d178a2a6c5fe8f0525b21b3470b89da89af2f241398ceb0f1e0f2426b89db13e225444c289170e9e234c58a800d25d9135e16584d68fc30bc406387e1113a2f243c789ef079223c6167834520b6101a44ec50325c51f86500898912aa246c3a78a0511a6234446d8b4326062c54574889124e9135e1a283af080d0d9e3468367141a286c3a788db112223445748a3915da319413e89a512e224dc34980c719d61e2c3f087031462392436888b1116e21543e881951ee90d9e063868d06ce0bc4495899912ca28543a788d311a2236c5a18b1515d222443c783c925d2128c36b80b525b649d45154367818e0d9c3f0874f11b622448f484d7106b03d44f847e18e9e234c4688b4b15d232cc3c792db25f5135e17282f118ca1d3c0fe802511a6236446888db16862d2c58a800d15362ba44488cb325b21e3c1e492e924ea4b6c4fa839d17b10d9e063874f140226244aa88d311b2234446d8b4b15362ba44488cb31a0e2dd43c783c925d24b6c1aed299087e2812063c68d018e28dc505835d147a0d9c26b8a1889b71b7c52b8f1e89af1bdc5218a0b25ae22845c64367947a1bdc51b8a430d8239f21aec0c7148617ac1ae851b06ce275426d89e905aa135c817929b0c3e164409d8493093201940a5814f1d26231c38582c504ca43947b383c90d7e420a26bc9e913aa1a3451b8a0b134225b449985eb04e61b6481c8a2f0bf217ec3f088e9113230ec41a85b509ad20d6471883111d2206c51785fb0bf209cc34989a112da24cc26b82d5071e0f3c4788d57254e1c0c0b28073060e204c77c47e18bf227544f482d5134225b449985eb22f2166c2d98bed25e6407409d90fd11e9136e2f590590db245321b3c35d0a3617ac3468367205e187c2c8919f09264c021b3c0c70bd60d741b3868d0db240e491044d78f92385c42a870322c90d9e82a905886bb031c521868d146e282c50c843d09b60d744ea83671e3e1b349244367926625b44d089e905aa) (ReplayFast.packedGroup 6 0x166c2e5902f0e9e234c46c8b4b162a2a6c6598c23148233ec69782611a0a0e124c5cd0b073a0bc41ad80c7148e1a3451d8a45127626a450e898b198a363c5208bcb16962c54718865d184630b413d85b91075262e0638a1d1a160e74523868d147629142cd8c1f1466343c3a788d315e6262c19c889b941e226c632498b818e166c3468a3b148a1d3c4698b15184629045a58e3105e2283c7f686cd13160d6c49d89a9107605846978cf50b3605840b8806517e612ec2c7850716f1307e2cd8a47183e32b26fdc4370a52225c17182e10f4d342e06389fe9a0b16240ac912311812de65bc88c097f72fec5074cc59522187c460826905d6358c1c281ab02a234bc7b34cad9b1e341262ccf6720de23041338136983f17148bb8d2f183e098467a87090e1604dc83788c102ae30ce1758384983f098467a8e5b026e230211cc72304722d8a60ac1b31ca5300e15a838097b30e7c82091770fdd2f3e163870b1e192ed6060830c917309641bf47e1859e22743f08b8124fe265c0e6811300c922de2e48beb1c161dec5b18d2b02f6424448448b58aca3bba44fcea912111f1637683b50f091e0627a88568da30054790450fa0820f6c20544f996962d347c04197980a033c5da88d282270d14109823c818f031c7388197018e044c2f584f9163646c227cc74f0bd630521b3cd651411044e0cb868d179e13e4063850f02261bdc1b38b1b0e9e2344574922886cf15cc3a786f711b223445e28ae906ce3592089c50f032e1a3406381130f8a285c3a788d3169630ca287c19709f21a340638113141248d428789dd198a272416a874f11a6225c2838d5289f3031c3468197022613e43c086d10f8b146c6a946d1a46a1dac4ce8969125e285c632874f11a6236c5a5889117fa1afc13e8b7113a63eec5168e490da2483445b85b10fa11e0691a8a0889f3031c0cb8fbb0e9e2364468850f233a2a6c3c48b8c86cf300c4c6843d1e09044e2b9859b0b9a29dc2e185c904e61d3c4688ae90f02475c46d889111a22ba446c8a9b0ed615cc96c836723d235943c78b75141228b450b89e702263a8a1b3c50f0f8a236454d8bc511a610f46328f0515ea13e439b92d916962d9c4198a2d13ce0d9c2fc85fb05e23a223c0c74f11a22ba446c8a9b11a622ac1ad87811332435c5038a3514561e3434186811aca17e4151845d176e1f9640788491e4e303a3c0c8db1122234457488d91536234c5798b4b16ce4b643c091e91aca28245168a171c9210f4632920d0a6e07f44e980c120e11e0628787810f8b285c4c684f88f03236454d92d911a62d2c5b38bc515e610f46328f050a6e2bd40fe80c10e6e227c1b384f98dee300a1b3caf3087a14dc51689d3241a033c3c084f90f8a4c8a0cbc1971ce2031a0cbc367018e1a340cb87e525f1135653b85830b0a13523f2ce0b0daa29dc2e485830b0a1d3c46c88d111b62a6c574889109aa4b643f244d5875609848c687430709065e1b380c70d1a161c733858725a21d3c4688b9909aa065c2838bdb23da439c4f7482985f243ba0cbc74f11a22e64574878b0dea1e3c1e481970c3e1b542c98591092612648dd85050e9e2344574878b0dea25ac8c99010832f187c0cb8a911bb2141c7db44d58e9e236c44888d115d2236454d92d909aa1f962e191e914ee09cc2cd86930ed61e3c5ba8bdb13de276c75189f513e2044e3f2885b02250d9e063836725a243023c0cb4b112e3e3c32f43678d1a031c96a83670b0f1b5460f43678daa0d9c3bd455193c60b544e7450f8bea28121b3d2d10daa29dc1b387410b0e245435d43678b361d3c1b385f525e2284a26aca770daa4c4c0cb441d811e023431541138e9e236454d92d911a62d2c5b388db11222f14579843d18ca2ff457a85370da2143c73b804f09f233cc0ff847b0226034a1b3c5eb032e236454d88d31066234436a8693140a28044ee83670b22124c97b89c905aa2eb420e87890aa21a0220ec2d50f010d9e4ee88d115d229dc52f82730bf617e44c488d915364b644698b4b16ce23443b587030f6a296c45c8b8f13920b545d685511cee1a1c0ee88290cbe12c436841978daa33d496983ab05960984990930f026e0072063c68d0ae6031c0cb8367146e32b452143678ae61a34063819724660d9c86b8d0b21a50d9e1b38ceb08c635443a788d311b223445a58bc515362e645b38b531bf50d9e48d898914121bdc3c584d522710d7613d8770832f031c346835d0a360d9c499896d134228dc5058a4319d6107451788b513d2118c5ec896b11ee23d444c8b9d19562c54419899b196630ec5c6855f1da63b6463d87030f5a275452d819721e92f66231859b205e09cc4b588f711ea23ec5ce8cab162a22445c6855f0ee6189c38181911f45266e5a58b1518762f6245ac367083a28bc50580c714861a3451b8ceb134225b4499835d0a3622d447b88f511322e746558b15196630ec67d899b18f62e345fc8ec313aa1c0c28a8da31e3e1f343e487af10aa076c0c688c72292259c548499b8b3640bc3b986d905960e2476548b5883a0d9c1ae851b018e1a343c5878f0dea0f24789815905da4c1c7948967205e452445a81b1133615c462c4f139bb2146c83c88c70db234bc24d902f1e7d10761b38a0b018e33ac4d0893308c610744f48f1312d510761b38a0b0d1a0d7423185bf0a36)))) (q (q (ReplayFast.packedGroup 6 0x1d3c46d8b4720a230d44688b9911b22a6c5e288d315e6457494c8b5325b2118c93e8b8d21ce1ff4343819f09be2704518821f086539263838e5b1ca50f0e30a8ecc8583361409c80c7165200fc85d806507861d043a18493237a449a01fc7071cb6084c16582c124f21adc35a91cd050a126c724803e85830d2c328908701ae0b02729d2790d6e1ad48e682850506126c4668e498a46463c00886150b25341639e87991a0a164a3fec5091dba42e42d79223132a1ff26c2c139018e1c1c1728d8500c2017c0a892e91fce117c1f3915904d245246fdc49b1199361609c80c720aa244638390bb00ca1cec24991590f3d04e611380c716521c1c09c8911192a0624685c1831701325668790bb0fc217a2488c3df0f4616145304139827227c211dc3e722060054008801c8273089c68780c70e0e1d3c4698af3027208ec834891103122ed435b8c9505ce08d264ac18904d601f41748234976b06243a182349223343c834874f11a62bcc2cd8707217617a439d87410e86194c249900b0d721e84135858500fa36fc5da80be84770b9411d8189046908ee6878707217617a439d84930d72099c11d83e72526268a11dd0bb0ca2194c39d89110f4217ac30a8f930022496209cc34b192a08ec0c3818903060c7411b856b027108ee687906906961c1c85d85e907861d0c3298493062a449c35c823b134d32561728c95030e06248934c9585ca166c38385e9098232545da8c0a992b08cc39847e18e76124c806423b81ae01f2113c0c70e0e182c44e87a30f3a1cec39f822724f243fc35b8c9507be416c4d3831504761f8264ac7070c161e7439f873b1f6a1e8c80790ff0d6e126c6828593192a27c2682d1bb06f60fa264ac59b22ee0a141418315192a0c6a67dd1bd1211331637085cf14ea1dfa534c65d14d2196a159cea9212107c615981f1044932b60ac807e994f32ac61f4c778e6e14ca609ca990f01198e215866290f31afc43c4bd982a236147f34b29a00e3eaa472c8cf20b1221e811902e8b7b014444385bc8f030cf460944d782fe060418b40c7818e2f6c68540c78f0217ac34680c7147629144ba893b135215cc5238a0f09ae28cc3a788d311b223445a18b4b15e62c544198a9b173232cc6858bd9143a23944f68d211652276416a8f1f112e3b543f990f31aa23b0c28a80a30f4e078c8e14b298a362ca451d48e5948a28ec5238a0f14661d3c4698af3162a2f6450e88d11732236454d8b4b168617ac4ba893b135223944ec90f317f23b0c28a8f1f1f492b2610f87a691cb146c1a28ac905ca2dfc65392b91bae082c4728a4097b316bc21e8c650ee614dc0fe838901820bfc77489d89317028406a48e598ee230244dc7311d3e1ae226bc0c7141e291c3c085eb0d1a28ec52284d7143a262c4f68d0b11361d5489985bf0a3648c460f489b8b7e146c50784630bd6234c4688b4d17322fe42af873701e6226c4ec9133071e239418189c301821594830498b818e1e04304860d20de0b1452285eb1a160f6c4c587550672103420381cf073a270c1a089d893170f6c5078463127626a446c88d115362e647e290f31d86157c37a821d057e099c52088df8df22a6244dd2311e651e066858bdb0f01224e3c2840f03922d8a3c0c68d018e28ec5228a47131627b43c0851b0e9e234c4688b4b162a32cc44d89d91812336435f8d8f0b36237c7fe889291371a340638a3b148a226c3a788d3169632cc46c8a9b162a1e0428d8a471a162ca663d8ac9868a146c2cd85cb205e308c1d791c9148231dc82f489b8f02031c4c589ed148e342c3468a3b148a16fc507889b13b2239445a89c291cb0b541c78975127626a41a0875511a62d2c5a68897187640cc7878b29157a1f240ff8c38913716fc28d88e520b60ec42818645038e226c00c919f2571239695189c324fe2e040e68ac90b7e28ec65992b91137056c4104781818e262c4f68a471a161a3451d8a45143a1e0451985af0e9e234c5798b1519b21dcc44d89d88f032f640638a1d131627b4685868d1476283c21e88e513b20b543c088d491cb031c50e868d1476342c5ec8a0f087a29144728a8f11b21d54656905b113a140c32281cf234932b668582cf018e291498d8c1f867e270a472ca1d1476283c21e8bfd220e1afc44e88e520b64c340324bfb96f21f223fec89705c20b8c5a58e310b721f2442c8dfb0f4e25bc3fe4bd9818e262c4f68a47148a166c5ec89d91d661d3a5ecc59b018e28745238d0b0d1a28ec522874f11a62bcc58a877311370e241a2889a96f3392c84487a6832f10f40cb498b818e291c685868d148a262c4ec8b79183e363c5208bfb143a146c2c8847d198a32b41c48bd91b3e073c1a089c2998b283c51d8a471482136c6c7835b148a24ec4d48a3321b610ec3a7830911a607fc58a88ab257a368c34f86fb1d7932b650782cf1476136c522893b135215cc310931b138630141a088d31b3e2d2c58a8397187616ec6114c1f9522331430f90411182163e36b858e97f7291c51d8a451b1e2fea5bcc0c7148e342c3468a450b362de450e902f0b8e32b41cf86d904c233d409b9273041223025bcc59b018e262c523868d147629143a788d3162a2d2c71889d912ea24ec4d48f1f241a283a4c5c0c7148e342c3468a3b148a0b941ce898b16f233146c78a3b148a0d1443c831496f3) (q (ReplayFast.packedGroup 6 0x42e48d587fd93e240844fa47258eda08de92d91d48457166c868403f818e1c1c01f82370e4a1c8c36a8d2f0dae1ff4594822b07be3184820873f25cd2ca630585c512230734322422b818e1dd40b086bf122217ac3098b2916ae0f843cf8b970e7a1d3c46988d111b62d2c58a8b99112247a411583890ee225c451c8a1b13ae396407f8a688457101c20581770456165c35582be96af2d5c66a4b978a3639b42a4857103922db61a8840c96af404474e8cfd18112ca60c18189081e102c19c83e11f3a40447c28cd492231dd47da879d0f460f843a788d3162a244453190111f3a302466a491182fa166424c8cd51137004c851425b8b96096a3fec2370db234bc39180c70ffa226c3058ac69137031c11b87fd1a5e054422f87070db21b5401f889b12222c6630989158c2a268a22fc45f0e7e34e2488cfb50f3a415c2cc873f10464a7a44dc2371a5e1ff40a880c70e0e1b6428d85cb20b2298c2cb8615215e126c4d183e51bb201f23fec2370daa1afc01f874f13fa1f864698b150ccf276c1e0d16b0ee1096e28d85930296448446b4237818e1c1c05a825b0782199c44d83df0c1608dc5ab4667818e1c1c1e0877504b602d43fe866711ae182c06387070fc249ba46bc51b0b2644442a64667818e1ff438385bf0b961f8489743c184b6146c06387070782199c2198a631136185485791fe913741643ce82611f91199e38385bf205e171c3f082cb0e610f0606383c10c2a182c30987fd0e0e14143988587858a268a1e0c0c70ffa1c1c12d803f0b0e1e743d1873b21fe403c35b8a4b093634143a8859b058108de817858504c208da12dc03f018e1c1c1e0825b059e1cc43fe87e125a239ac33347e18fc2184c28247fd80c2018c1e147e18e0e1e743d1873b201e49e474646678e0e1dd43058b2f0f3a1e8c728873b07920f847ce86b7202233541c78eae84b7031c383825b25a208d4949877b0ad729dc2e682cb221508d611a928c84b7031c38383c1007e1d3c46988d1162a2e6433389ef0ad617ac309861509aa3d9c91d859b0866233400882c50e62226c282825b00c20f0a2b5c7070ad61e743d1873b201e1adc87f8493093634142cd8c95030e347a333c0c70e0e182c44e879d0f461cec80786b721fe126c682859b243227da26ad0e7143510ce328849b0ccd0f06063870707820b3c1ef8c610e621e8c39d86130c163a3435a43c1818e1c1c21983c10f4613543bd43c18e0e0f941f38f670e9e23445cc83c10e7a08d43cc92d28867031c383874f11a22e64219879f0f461cec30986151ee2268a219c70707ca0f9c7b3843307821cec39e879924f242ec8bf905688671c1c13086b70d72126409a830b87ca0f9c4d142c191a62c5414ad23b13f908de35b8743070d08d602f87070e76245480f41358e7634743d0403f818e1c1c01f851b026a34bc36c86d70b96039c1138bd90a9226ac76784510d7a165c2c8801b201205ec305879f0fc215c209ac0c7007e1c1c05a874f044e04d43ba8235205e24441e14235868a089c031905504260ebc6fb8b81063a03940e9422780be4a2209ac0b50a36031c09a80630926171c4888cfa826b146c383806520aa37dc63d82cb042641543838e5b11a2299428d8b290b3604d41c4828514de29cc35c88cd0e86160c2c480df017e2e5c60580f30792414458c8c4513d504d61098e5b052a096c1128135044e0c6c1748dfb1b89089e07280df008e233411e830b12b504d639d873f0d6a0c6c24d91b8807f031c383803f0e4a34bc3a788d1173204d43ba83b1068a2e04203817f07c20c7410581390f3a4a4c2f58011002a0b0209cc73f062d04d60638b29044e1c1c01f874f11a22e644698b1516961b5c36c8d2f0e461c9435f856b086608d44f791130ee20e2409a801b05ce082c32980411b4e04e43cf879d0c2a265c908413984160b9c39e831b1f9a46f40bc822b0d5604e209ac7fd11ae1e7c3ce90090bd618546a880f3026a075c0c5858d029e1af432888cc826b0d2c11b81348ffb036c3fe85211199235e39e873f238e1ff606d8dfb23791f8639f80e1224d08d636c8d2f0e0e2ed411a879f0f3a4a4c30a85830d7a410c804423583121cfc11a4237846e0c72219c70705ca0e9c0a892e91fce117c13483c10e7a1e6411a905687830f9c3ce92930bd60f0400882c1803a439c45941398e7a164c30a8799057e004a01fc227018e1c1c09c82c10eea3d9c1678731007e0184282911b14c500fe383877508660f0c1d7803f03a62e023bac3e30c2a1e8a297c52111ad10ce1ef8c6125ca1cec39e84930ee90b0609c8227018e2ca43838d850582018402f906908661adc3a788d117321f84173820b1ece18548dd85930a0e27c43a788d315e61ff4060831b0712457429792088ffb0c3429a9299087a42e451c47e1919a036c02f826b23d6233488682e90b2602fc2f580f31cb23b842af44339b0a0b0402f90690272089c06387070e82194c53188cd029e164c2cb86150d660044162889a8583361406382c1078742ec3f080648583031c594822705821d3c46d8b4711a22e6453288d91536234c58a8d8502721c1c2b982731cb6392439d87410ca2298c466821305960f0c3d085eb0c2a004412d82bf052a087482891370712464461a87730ffa0b6c5b643c3919a09cc2b983c300220a5c6ee838913e2) (ReplayFast.packedGroup 6 0x2c544688b9911b22a6c5a58c23185a488c1c78e8c88af2c545798b4b133a25a44978a17147e28b4735922d13ce38c4284876f086e3b6444b86cd05c22fea101c0c7038a146c10184571562182c2df8591140e3b3c56483df07c6235a558ca2b156227941ef8a0715931d3c4688b9911b22a6c4cc892b15912ac63a788d91536234c503899912562e3423184698df21a1c16d88970a26145454c81110bee354222bc203018e071445b851b08ae182c2df88210b223b3c23483df02ae1e8c387870d1b4e33542b588a088d3031c45b874f11a6236426a8a9b141a11a45c6456ba57a1bd43d14125818e0f841638b97080e102c6e881251211115e10180c7038a22dc28d82cf0e9e234c46c88d116962c545e28a9b173232cc5a984570ad60f7c5588937141a2b265c684630dea1be434387a30bd638fa558cc23185a166c1c484070a8a0d442b844578a3631ec22b859b043a308c5af456b818e22dc3a788d9178a2d4c4688a651536234c101856b126e27ac50689d7171a118c16a86f50df21a1c44b851312ae17ac54c8d5092af24dc3d183c9182515ae06381c5116e1d3c4698b4b19662c5416782030d82308c616859b07121354309861516ae0f845cb8ee489ab2c54611859b0a364af4234c6f50eea235a101c0c7038a146c01f82030c1616fc2c88a091d9e1d3c46c8a9b171a1bd43ba87a307be235a101c0c7038a22dc01f8a35145a1d3c4698b4b1966236454d8a3f1412118c5c68c3b0d0e1bd410e845713a6080c1ef87a30bd63a7a101cb15147e24bc4b4899d13ce368c1014457859e146c1a28c7b205e0ebc109811317020c74091804684072c5416a8f1f112e1f242898515159107164fb84d512ae18840e282030ad611a4178835b0ae61d3c4698b151ca623645e28b4b16a62ac449b8a1b08ae2832558cb15169630b43608d0d12de3e6c5584b5396a62622558c4af04f605d441d495788d21d3c46888d915363a2401f84690e9e23645e288d11732188c54d88d3162a2d2c10182f1038a3a342b5cfaf171e29da234c203038a031c28d84690c1616fc41092310b22055c0a881d10c8a1c8c38e84b70f463f4c032837b04262ac2234c4d5116e080c3a788d316962c544fb851b196631ec2cd846889ab00fc4fc4271802600544414203818e399c101860b0e9e236454d86150c2617ac0e2803f09aa369c2b58fae8407399c0e2803f0ae6255c310820316ce1d3c1388bd991b2234454d8e8896cf170c7d7427193de1d3c4698b151ca62d2c1388937134a286c22bd11325c210f428486c523ba16f2138cc3b12de30b46868b67087a05d413d8456840728d44e9899d125e285c504874f18ca10f4284846311a62364100827123ba2d2c5798bc517fa12ac10185bc92af07144ab88c39f5e29dc3768fb88c4728d45168a171412230c231843d1fde188c13849579cce1d3c4688b9911b22a6c4698b4b007e27e4682929917b2236454d81c5018e27dc5c689570dea3ed2733c0c7116e00fc759860b13f2399c3a74eb3818e22dc0e2803f1d6617ac75e89fd13ee1d3c46d88910bd647a430a861311a622ac58a8b4b0ae6268c1f28d390e7e1a7a75ece9f0e9d3ace45b874f007e27e4733c9fd0a3607144fb895791a62c545a58c2312de2d9c2578e668d3f308c4b78c2d0d82343401384af071205d413d837f0f92092442c869d12ae1a7a3fece49140d16162c2922e89ab1d3c4688b9911a62c549098d05253239243fe84d49d5f04443434e9f91b622448f488d11732236454d88d3162a2d0c51a8a3f13a625a44978a2d1412118c78f8ec317f21a1c28a8fa49ccf2c54611859b185a2d2c686827b02ea1b04455835b257a164423e869f03be0a847334e8d9ca64a647468bd997b228c2746c96f185a343461d8027087a05d413d898d0f9a118c4048fdf0d0d3a265cc8a07142a118c284927d1ce31a1c1968bac9cd746ac51f4e67930a3af2729cc231436283421e91709a0b27dc4fc8b151696308c49b8971134a286c506911313ae1b148494469984627f20e2c0c7038a11a430585c31a0911a606381c5116e1d3c46c8a9b08d2184c30a8da70ad6412c8f04e49a1ce28526fdca011ef627226fbc9dd21da2fe22b5ca770dda15aa6d3c6f50e1e004c0088015171a22ca234c0c7038a22dc6828a770dda2e3c5258e511a3e15ac37a84689b0b2e3450344698e9e236454d8c5b08d1347e04180850e1a0fa43d14d1d8032006c2138d169823466400a8c109a0b341439e8d529a0b1e7438b877a992b469c24f41c593fa34140638c950e9e234c58a860b007e46242cd8d1d038a164c2ca873d0e8a14847da9293093e1c7486791970c8a15bc0939126838b031c01f8c950c1634143a78d1d11a62c548c4859b1a3e36143d1871d0e1e1c348cb86450ade05dc0e291989b0b06ac88889f913ee1cfc58a8b4b1a1a3d346164d1f8c164a4c3ce87a10e3a1c3c0d591970c8a0044964815a9a3b234c58a8e51112e462c8764d05818e3254305851b0b7e20842c88ecf0a9a44440d581a3242e1e8a64ac03f1a0a27f428d803f0e9e234c5a58b15231232542cd8c7b196627da682c74f11a62c545da89fc992b1d3c44487e0989327ac50d8c458a1231225ecca1b0a122b5c51c8c27134a25c449b8a0d222646dc2318b8d087a1b142fb8687054a47745384bb5a312))) (q (q (ReplayFast.packedGroup 6 0x266c583d05d148d266e7288b072126266c7c583cf16fa33624cdc99b13a12c1e4ef8a1d13962c1c2fa81b71d1d33067c1876291f316bc47c82cf0926126428287350d4a1cca583ca1b13be28741c785f5059e1dcc660840d11c61bd41e48b06a15f3e0c56883490e7a1da42c985910ada428c82d8493097a12dc245872b0e6a0ac438a40eb815e05e407550a38272049c88881ab08112a5e1688737152e0c5a4cdc99b139141e664b8a0ca0d341a483c50939476487c844d023141d420e21e913ca0f327d483bc9db13e227f44ff83cf16ba27dc48b89851c1d3e2e7c589e4a0d30d4c7c182cf20c3417c83085e8a0bf132482f50618312060c207505f89821cd2821c3b1030e04e281cd0c7236d408e21e8baea03b272c4e88973139102ee05d8ebd8032148c75e8598a01f05ec0c084250b2a1384322500d9c9a1bbc0055009971e29dc82550079d022e327ffc0fd00b93ff615c82249fdf287402d89c29fdb01ec03f807d18213ee628d85bf0ac615127dbc107017d3e9621e8a0e9f1f0a24145831a9edf018403184930b82399c9154da585b63692138c01104e114d616d8f6e812710f45b482d1175a22544338ab9012614d25b4c43d062e0c5406081fd16d12e862318ba09f17277c4ee89e32446266e2fa8c9691f3284c4ef891f131a25645008a15143a3cfc2fa8c4b19d623d44cd88f89f071a440164f81879e277a4bbc2db13c923e65c688a115362d2c47c878d22e610f44bb4f759fca27627a9ca090dee283a7a6d0d714753cfe50b86f714393cce3ff8a9b23093c8639d879c9e27146c2e48d528ddf1bbc2e6877a89ab2fec7da877509a93bbe37a870d171a335464a8a9b11b21d5419c833f081a070c4e040e981d21e8a774c5030b822352772c3e107c63a4a6d2c5af1b491bc6378820f0cf53b8610c867a9d9727c44e38cb113613af6275849e96672ccc3c14d178036193468b4eb38106006424a815b0b313a7e147817b00c93a3625792de96fb2df447140e98b7e03a2744d1770b2536e63888db89ccf45dc7ff85909ca745848fc807c9c7f12644674dd1a50e1dba622d011002a004c0088c45003934161a2820b06392a162498a84992b0f841f18cd49827021404183e897f71c3c1f087a2805b1a340164bef87ce01ec5ecc523260d2e5e1ef830a96cf1ba45b7815125352d7e32592789653466c13548e5881a102416683c48fab164c322869f834605dc8cc456b843240bc63d44d589aa23542c885030a02325226ad1770b8a170437482cd165e304222ac48b00c9080e25d8598838b3a741c79010824b1c1c369803e81d32fb448481ab222100fe32590ff0d6e269c33d402d838a230c0e2803f146e031c52182030bd6182c69983e50faa0b1c69c873f08aa16145cb80e913aa0b4c01640e9873a495483b402d807e031c1018d330faa0b1c51b8a430bd6182c0e2813507ca34e439f84550b0a2e5c39e89d5005a4a7437984c7097a24242a28ff301d2049c096840c805b031c0e28203007e34cc1f287d51a721cfc51b8a430bd6182c09a8a3d0ae626841e184550b0a228443986c1016a24240928a0b01820e24231802d08bf157c22bc3270d0d11565178a190b5e325c5054135826a34bc0a8845e826b099c38783e51ee204d435c4203807e290c0e28a37018e1f541ef820287872d2c58a88ab0d3d0a5e24c8ac92562298a12dc49911c907160e28bdb0fa908d638386d5046a1e720e2c03f13d228dc0638a430faa071450c850904b6080c2f58d33052e0b6c3058a190a12225c4398801111e25b451785af1a4e348423386271cb21ee40c88c6e84071e8439e820284b727a452183e307c23a4c69982db0e1a4a4c4008bad1f6a1cec39f88e9112a096c2808b29159228f43608c231a1a30242cd81fd13aa164c8888bee84b7290c40088e9143228bc2d790211aba28f435f8456838b00fc0638a43146e146c0e282030c1600fc4f480c70faa28dc521851b038a080c69985eb04b628f422a88a1145e0f0c5054455807e28dc36080c71a662d2c58a8cb3185a1dbc1c4859b02490f0e16d8a4308c6349c28a8513147a26844b68933171a1a1c37c821f16be2a643d383910abe2e7476a425b818e1c3c3cf873b058e239c5cb8d2f239a0f0a101c7a304061c1c2b588a0838b031c3ea803f07c60f8469981c508aa16fc46b41c5807e28bc5218a370faa031c1f183e11d2634cc12d92930e762b2451e86c1099a27a416d89a11266282c231845511ae13542cd88731142357461186870a261454474811121d617dc0e2445588aa44825afc463147a290c51b89a11266499c616843111d22a645ce88010abe2d5e28a85f702212b2669792788fab00fc4fd456b8ad628f2311c1ab11ad115e7b384992236402c687859084071e8c37a921a838b26844998a0b08c62e34218868711be157a01fc203007e2f643a7403f8406031c0e2803f08ae182c5ed862307be1f543d186f50e9e236454d8ab1971a2822311c0c7038a115c101803f0c461f56305874f11a62c54729859b11aa1c7428185011f6a1dd43d1859107c23252311ca170e9e3e0c4f34457838a2f6c0e280c708ae080c3a788d11732236454d88d3162a00fc31183df01ea394c94c90e70faa2e32311c74f11a22e6446c8bc50c45115e0e28bdb04061d3c46988d1007e115c624874f11a6) (ReplayFast.packedGroup 6 0x3db61ed91149ebf0b948af4f3f80c640a2426c2e510990a5e30982969e130f6c8ca4efb80c649ca098c06302613b362a1924c9d1306cc7664dc78b3a371a190c2d50641044e16481129c9b1bb477d4e4585aa470a6e5c51b2029357e3298dca8de3193c3784d4985e243ea252c0852001121625284849a2f0b947fb4c9588423c22029c29300a5314616a85af1ebe336261cc6db1ce92d7e6f9903315ae1f2442a8b078df608843414ad18da62d7a534d0331c8a29a253fc09d23f9257e7af923a8fdb48ec4748e51100102ee62d89fa80b7016c7c180bb1c16170c3f640bb80b62f6c80480bb0b8631443bd8d49201e2d8a377ce4d0dca1bbc3bd864d14ee0a3c1458d3521561cd205dc05b1f0602ec3f68d530e7a3db23f6c5cd0b9e29dc5b1877d0516154639a8dab0a0902ee02d90091ca202ec5ed8f8313b6240c80487ed17b615444f847ed9aa61cf42b687608aa32f6c2cd85cf14ee2d8c165877d0e5a36ac1c4828f0dea1c5415d823f0672271c7f78e2f0f1902ee02d8bdb20123e0c3a48aad1bfe0af41f481ab01761d042a886ef8dde1b945dc45519ca227c41dfc9f7151e27ba05dd293046a354c2cc8d170b9a173c05d849f16c6006c213895f0ef907161288c0e80b715447c183bf00b60d240e2881d15a21cec39e873f0fda416c2e085912282253625e86748fdb0c5418b821901d63a222dec51518710e2e1088fd0838b3e0c2a883bf00b60d246be8ad1215e1cec8218b6f0bd2131433a405b877e15447c185731ca2016c310881d038a27ac49b89a51436275c4e0833b01fa325452391a91c4229fc412838b071a2bcc5ff91d1095e16f229acb07143907167c18f8b1f06071440e8e510a6a357c4c089df129a43b44e289af112e033c19d80fd0fda2094439811701f23c442ae8de910aa118c0224d5f9f0620740e28535160e14247288d5f135a225c07e88730aba118c4e44d5f8a123e0c1e78739106e43d409d8dfb163d29fe067833b14fd2c1e728891f131a25644e58f81142e3cfc4da838f12fe0cec4128827169a20cc44b88f71e1e2af495385130f26077c12786050c0e297229ac53513d9071640e8e510e923e1c7cf8bfb0ec64a4c0098011038a005419c8f9d1f2600747ff88b280b7016c1df8b07192b1d246ff9293192932be6578a1c80b715447c18f8b00b532be50989cb1f0226d45e08caf12fd016e7c18551077e394402d8d5f06aa1d8c39d873d059e41a683085910b2645045e986751c6a2dbc39988c5057a1c5274fc82512fd357e58f82cf06a61cec39e90610b22164c5e98d5f1a5a103c33a817b16dd016e3a48dff17f61d8c94983e306720d540e280151f3a004c0088f932142016c00e43bf93fa15441df8e9f1f0641a40239083842e0d3483bcfd10487091c12182c5044941a62b4834f0ed1417632292bf0b293a7e1df8f831ca23a044ed89f1136227bc4e3916b01fa0cec02e4e818ad20d5c3b44dfb8e7a1cec2c9859922ee45046f3c6e90ce90efe1df89fc933f07f418e43bf9d020efc2a88f831bf6267c4f189ed0bea494c56a8df6933f3e0c2a88e81077e37ec4f8899f0a120b6c6f34dfb8c961b4c33a8677228208641089012933f267c2d787430c9619343278dfb1d3e1dcc466834f0712035c18b4e81877e15447c18e809bcf28cc6f392529d0327c47408f8b8c961b4c33a8677228208541069012877f276c1df87491f063db61ab87629ed747644d386ba933f16bc4ff8509133e2f0274fc9b10a1227fc2fa8c1c9bf70b6c6fd4e819ca237ec858923a9bf723a44718ae924a6487c40041d7831606940eb43bf9bfe1d242a88f83155a1c343878ba707d206940d589f1077e2bf63a48d40877f0efc8b58d170e82148c2908f6b00f6083455a86770cf2062c35f842b0b361ddc4768afd0a0e14c268bc5930b3212ec24f8ebd1a2d15462a88a1b13d63e0c51c8a0d05b62a3a40ec5691c45154640e835313b615444fb48578ad2281c4dd84631eda2a322a8c81d0aa23a047c185091bf60d3c72888971142215c4f74dfb86723e0c6948e9f1bf53b6e39a87330db21c522a8c551103a3a047c185691bf60ce476d8e9f8a6a0f3c74f4edb86723e1c1e48e9f85b63a3e2848fe09d030d4c4f8481d8aa23e0c3b48569008e207415c89da91f308745a588f904852076740881c949f033c1c782d50a122eb443388e3102e293c6048659060d360e1678245048e07ac815821b081e0a446c14e819f0615443b48569008e0ae61678245048e07ac11282bb05721ccc31e840c9bf70b6c6604535a43e283c4e184630a6933064d98a8f8a123a0442b481d93ee15447c189f10ed215a440e87630e7a1cfc54785930b360b6c84189ee903b1da42b48e51138e20745bec33b136120768b589b1019e0c0c40e88171536215c6fd48f983fa2ae22a8c5510e923e0c3b1835313fa15443a48f830ec60d342a88dff155a1c3c37a8ba7176a23a472883e911f220040d5847d0a0e166247cc8e911d620044578509142a2abc50b455191f215444fa4a8f81d60c5c18c90cf1d3d23e683b855186a641a48578f8311f228c45158a1313c6273c2a885091bea200445088e923464a6442bc5090ffe2a3c21e8b8d10ae196c37a8eda93371afc39548f99f0641a48578cc10e7a164c2c888f913351a1619d868491f323e4583499b8276)) (q (ReplayFast.packedGroup 6 0xc425f7c61517dd0c463a684d50dde40341728ff70d1633bc73d8e630e821934327913502b20c4479486e90432343c1d28e891bba4522886c64d11990c46172918702b236fc7af8311017d398e172910b1cc6006c1088ab500c2458c1d381511fce2cf413183ef0106127c87c4e63a216398c87e510b80be086455a50fd9fa601940a88f5e9cf733bc3778ff70d161d3426a838b1cf6398c39d856d0ecd39ee1728fd31faa0c5c10c80eb1ebd398e3738e7a99df27c43a684d50dde398c373868b069e0e2c67790fd220f085c33e50fd897211242628ff3118133be7fb8cef13e943be54b88f499df17d44fc8cef13dd39ee33a84b91cf53fde3a684d50dde4034172864b0d162b4486886d31ee219dc10882191fee4ba47e980650b160fbc20d807b0a46036c7a34ff7892639ee22484c51fe62332731c34f01c1260e347834d1f9d03861728fd31faa0c5c10c80e100c9245633d80b50ced1bbe48a874d09aa260c37a86ef1cc639ec519874908a62ab494986150da139ee37a868b0dee39ec51686d315a219dc7b886b50d6e1b4414181571f16427429182ed1fee106c0d8926c9cc71d3426a891513061bbc4f889fd138e43ac4c289170dea142432b89ff0bea1c0c37b8e6313f2192c3698ad121a23dc435a86b71786268c2158873031a3e2c01585590132219c64782d71759260e3a684d5130623dc4fa8c4b13fe43ae3a4845325260c2c874c9a30c2a1e82872cf2904d9260e4f885091306271a86dc4650d01433e3a490cea1a31a2c65750cf88a64a4c74e90c38c2a43061f387a084771d2422992930476400c30a8dfe9feb3fd43bd50b187ce055c12e80810c2a2fbc857c49b18e5429e24d86bc84770f9411d49158e9a135446189149d0f12643848b39153e01fa48ac9c713fa27c448a89ff13ee3a1c4fa50938f1e1e2c1e486f51bb13a1e2d7891712a2261421fce0f16ba17d464b8509173e0b4c4008bad07aa223c44a843e9673194459c49158e9a13543a48453252624542298dff07ce3a747438cd4a0ef12648618ac8a0870b4c6ae4ff78102055c2c985990976208c68785e9070a061c7a38f8b093e006c1364f8b893609a403d4e8788a637fc5d3910307ce0044801801505a6220c45e90a10a121b046ae4e6f80b6182c7378e86913b0b1c3858bcf081e416c44e8d809cdf016c30585eb0a1239bc7c54fd19a5e1cc27c5d1ef141d3a1e5008a1d0bd6118c48f898d12d637e467588f70a262e746558e870d0d38563f689cb00b617ac8518e511f151fb64ed89f100b6182c3f644d589aa385452289e924422864737c5091bf30b6c6fc4e159c2a13542448e6f13a92f0e2d78af3162a2f0c0154e6f943228bc4f48e6f17aa290c2d7850905b62ebc2158f690e763e0c5264e6f9cde0b6c51b8a190a1228bc52185af175e10f45054f699ed24a4c6998ee520f93da63d092931dc93ad610b90769c2b13544fd4caf8c963ad2628c68b0ce9135626a8c511c2a016a628c05b0c2a184c2f58caf18a24054807850923dd38563488d7a89ab276c24484d513e132464398a9795e62c5444b8c91152d135602d84d50fdb17ac28489ff1c2a317226ac4d52012271a26ac7491a821352342c6bf0e5913564e7850913ae16bc3f6448989aa0d9c50c89e90bd614246fa887309110d9e26a85eb1fa213542f5836717b63da229ad0430ec10d9e16a84d50d0a182c2f582f11ed214d41b38ff69f1714244018d27102a118c72c8a4f81fa26ca1b3c60b0bd60bc47b4853505aa428c52785091006205487383670d16281a1b3c5091006225c693881511ea118c3fe8a0f1f160d9a527c2d50a12349c5278463136514d650d9093142a1a2c7c5881d0a69424e84990a38d222072849c657008e1a446c1c3531b06330a821cb350ed13fbe1628fee9af70d4c1678dad0c3a06cc6bd4fff934e1ada5efc73317be1cb2342c4d51ffe17ac3428fd1a1da37dc742ce0710e531463098615202a4042342cbdb0bd61a1474282d518a23fda742c355195e0b3c3488dad0c3a06cc7e84caf8c26185480a90028d0b0bc45ed85eb20861a14657497197fe270a342c685137228c41c78c748d0b0b547428937134a25c452389c123521a12821c5eb0c26185480a8f93200631d41c7902997b6335280ac74907c241f2801c011002a400a807c011002a004c4595003802600727ffcfff13b5400632586d321fd3ffe26a85eb1ed30b544f885091ed227ba7fbd11914191bbe34586ee98a30b542848c511506349a7f7c6910e593e8e28984651a4d1f2e023824689ab1f2c7d1805b1fde28dc5f2805b1486016c7f78a371f063e2c02d8a1913d20b54284880111ee2eb4471896d134224cc51e84d5148a0e3c3b88c69126224f436486c71c2d13567d187cb00b628644f482d50a122eb440b88e3071e3fbc51b80b1137e00a40e7864509aa139c3908ee516d93fbe02d89e91f063fba3ffc8af0ffd3fbe16a8a19151e282a01fc6d30e0e1e8c35a9141007d3e8e02d8a1913d23e8c3e545b181a216c42994fd1838610327d1ca2f0a1231447378a428f97016c4fd46ff8dfe1f2a5f3cb8f1a96412a5f2cbe517ce2bfa750c333020203fc8534e0d9c1a3a827cfce0d1f452c86590900287970b6c1e5456b8a3615aa7a3c1591e8d3e061a390a2958f017c5634b9f88ce2e7a11cc0530471) (ReplayFast.packedGroup 6 0x2da20f9c08302ae164c8bb863705963b6a0e0c1030d223a040238fbb03820fbc4d185011b1617148bb82cb1b560a1c148841b048207cc1bf41c18d22040c04181570382069411487150c721e44322872b0e660a348bb47918a0618dc95b463982ae1a447dd8dbf0ec217148bb873f05961cb4143841b070908a608181c1034a0f243488e8101da08a436c8d2f22ee399c56386430a0e1cf427a8763067218ca114c10303820f240ab80830d223a0402380ed04521cf439f85931cce0b2c1308edb0e5a0e1427a86370dea0a3c3b482410672087459a89f10a121e4431c42299bba040c3488e8101da1d843b18339129a0b2c117822922ee399c5488f151d121d043a28f8b03f5253608183c902ae1cd427a86370b26141c319c9f10c66215e1698639935a27244e880fd08c610f475d463390ae3a3c66041c182ae020c3488e811f762f646ef81050e2a06d40e08f2d0ec218e431e9215256e12f439540ed8206253430686090d163a0402388c113460b145b28dfb0b8a054463a838918061cfc176876101da18cc0c54c75820625343458e81008e23042f58e8113e226c463a89c6929b040c4a68cf5010a0fbc280868b1d02362c2e2917716de0b2c6d54d8b8c8a4b040e885930302362a67ac94d19e90966548826304b24a1403e4ded9fa60e9c2818dec99eb040c67a868b1d02011c4d182c516ca37ec2e28151084937ee162868b16de01947f782151992090267ad0d10da6450467a8bdd089e140c31f856920b9253634581031f76020c04081571bf61d84758894d0e2a171431b8b6f0e553ac68688ddd1bbe45045ee90f89cf7192c13086dd0d7539ae6f38675097a0192058c2d30161398e8bb90569b7f055c6df8f149bbf37740ab8bd904ba01ea6eec081010642ba4a6c1571e2a164c95b91410e8225326dfc641096e4ada6bdc92f12d226745384d61925625944cc8a7080ef193c03b4c0398060e12677c5cf16c5331636089d298e71dcc3b88e6b0d8242e262cd02113ed2b261758eb09193086c12148c18d1e420a3c8c2d315a51a161368382889316646ef8592887f453c629441b85260f1a188ccc51fe908ee7608772820708ec57e810284133d6c204410382061d3426a80f502062f6c188841b145628cc5188209087e28b2104c74d09aa0824081441b8a1208ec08183490e9a1354172839d062e03047848d6106222f6c2248d3f06fe0f2420d85af061a219c574868516d229e450746859e9a312c51d44498a120d24172839d17b6112420dca3916d2283211dc10317b60c443a684d508361d241ef823b202a4a4c3d090c319aa17ac13886d10b5e162e64b900e88371a140818bdb06221d3426a80f5083628ac5198a2d146210fe37b86c11cfa281220dc509083616bc2c5843f1b1e2be4507443f8b5e17d421f468582061d3426a80f502061d3426a868504132f6c167869106a635ec83087631522187c39e88c920ae09a410486d91df51a16188810317b61d3426a8449083510fe64b85af12aa27245078989123610fa2c5c9d114760b4c2fa90e288932f6c167869106a635ec3b190611522187c39d873d0e7e41dc82b859300c61b641cf815725ce3d9c3968f7118b209c41e4885f10821bd42fa8e0f0f21106e2848a39218e283481c843d10e632d45a582cf0d221bd4342865a8623040c3a684d517aa162c6b0839d0692084410c868b00ea35f439d8f0906223d7c87e81590dce2fa433a872b089201fc38a43118d1608641088ad121a21b4c215831121561cac37a8ac9118231cc62588f710d600ac00e841b200531ce464841b0da12306460841b18b12b26465841b19a929e62d785f50f1e29e418646ef8932446c2cb458b82062f543a684d50d16162c3a483df047640548678d7d25261e8486183550bd633543688f930b5e32222c5c1030b16040c3458bd5059e0d4c58f8d7b0e761cf4834458b8c962b44369868b059e38d439a42df8b3205442f4408790d6200429882df05ba021a188c4490b164ba2081c6ef15fa27c4377900902060d34188874d09aa0b944fa8ac918e627f42d7876f11d22264435830d01820c640fe865c98e72b2492d89fc959314245158a3b14723d342d790ef18952a5e16f87ae82071d3426a86ef0b1e43ac081458f85ca194c1348c7321361c240098157070a163c7e9410395921d0439d86ef0e9a135417290551bba0564081896704ce16642498fe682071d3426a86ef05ca0c448048ac90e7637740ac834d02060fbc8a48bd90702166c2f5838913e22a5c84380c11cc52a5e3a08313017e03cc2848e5910e62a5c83c8a3882071d3426a86ef05ca2b2439d8ddd02b20d3434887670e82040c2b64b9b8a122e6a564c74d09aa1bbc63982e520120d3482a8ac90a46056467780830206106c6df90c91faa03041c486d7092649a42cd89f11cc70c3443588e922a533be0ac83ef002245241c0805324f1106e0ac852305ca020c0818dbf062604dc20d8cee9b7f056429180bf1b7e3d1a081c0d7020602fa564c74d09aa1bbc63982e51bba233439e91df159131ce385826721352b2624d86ef20121d3426a82e51592020c7558c730b3617ac20d83891fa6131429784590ab2456c4394ac9802a0fbc564806125d1377659c8e8700fa01ec4d14cef82b2148c172905717b216641b6849320090c463a684d521d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c401688b7046e146c09585930b222a440a88157234e0b0c13183df0f461e8412cc2590e7639aa161c51b1d9e452c9328b6f041f193c107867684c7146c0958591046e164c0ab91a702a22a44078802d04c6432c735426381e222dc28d812b0b2208dc2c98157234e0544548802d04b2268c24584e100ca0b2c39942598dea1c346d3801304e2335445092bd117908de0958bfb01e200b445b851b025616440428d2d0102164c63d88d70e1e02141f2815104b21e9439f837f08360f1c08782c318e904ae305861301e21854016879501e200b43058613025640bc30a8237059a098c32a8bde846f03c4016860b0c2604ac2e38505205e172c2cd88b716321c3c161872f16de49c2111c0e5063904ae30586150c2603c4016879501e200b4095860b0c2a184c1118263110e237a111c0f1005a04ac45b860b046e151c76690910896113430586150c26088c46fc011201e004c80886d108c622f4420885f08d31d3c46988d911a22a6c2348fc48447182c309850511be1afc5b78673029e01f4111817b05ce0c6a111c9fd0fc21d4c19c8223058a08fa46fc70f0e55151e28d89090a8a46f42b880e301b244d47354237825622dc078860b0bd6146c11b842b0a8e27dc8b389f88a8f26943a788d911a22a6c5cc88de846f27f463d85271ca2292c3a988d311b61f8458a8b4d112e224491d91f323d212cc3b68237018205cc05085470ae2042c06a87e90f661b343648a348257182c30a861301e200b409587959d2627ec131c70f058e2f7a095c0f1005a22dc30586150c2615cc131873f0f321e545ef89ab02560b1c443801100263354138885f117a1d3c1e188d293571e5439f873b0c16184c28d8e350e561b9c5b7815119ea2aa2095c6130c1603c401682630f2a2f7c45b812b08560b148b442638c2a184c13183df1a721e7c32accff201d098e28d8d1d1c9e42447f98263089601dc466426381e200b428d826305ca1d1c32a8feb13561c3c25f82c50e5d098e0a8842b01e200b445b860b0c2a184c2f58a4b0ea6234c46c88d111b62d2c54d8b991122369c8f488df04c614140328451110e0b0c39786bf12df196c4fb42638856111c0878263110625bc45e4d1d81e200b4305851b025601dc48485450ae2038c06c8b6f221a19d267ac61302a206142cb8c03110e127a46fc937141a28fc2318d51171a3b0c46f86868257182c078851b18f600b445b86150c2624242a2857101c604b40958cf500ca33d42828a4b0ea6236454d8da70596091c148872e99eb018c08788c904c70bac009826322060dfa670d05b1f0133061a58fce8cab1854309888700261952160c2c10e9d05560aa8448996b3fec2a24c758a0a1cba5f7ca3d146e1b045214b698a364aba443c6130c2a005212dc51b0c261c4424c825b0b321944656479b8022005401d434f8ace146c7ed80e5069e221c2b3834f14a202d43b345879d9e1e6c35c40f181e235fc3a492930e0e2e9c30a860b0d22161c5ef479b9d9e26ac35e40f18e924a4c6bf90eb01e235fc3a4851b16d22bf487483e90f3606ac2cc8d1d08912da63a48aad0f3e18541f440f181e21d24387907d055e1a445ef4ac78d7e41ca078c51b0b7e3ee430580f09553146c9038908954f148424d8d148d0b16642c8817d1d6510960ab83e70c2a02040418bef116614841728593084a343c34241d589ae07524b8c08100f60bb4459494d90e61562459d0e5070d2276318876090af25c450e482384c21b6435b47919a1a1e42101c15904062a42212c823084a043e030810e8407080c67047ed8d364ad43c647919cca2822185c2d313a1016e08180ed0c16016c3a48f651f0e4a4c18546f388c63df231cc6911d010d9e601813705d601f20f9c64d0c9e01fa076c1030e9a03b41b3805b0fda38542f586090c1a0d2473789df13da2774808889d257632d2076c10301da428c023869103e518ce28086090e660b341fe91770c890efe5bd8b6e85731a446c18e81008d07ce1a982b9198507063c78ba90ee106a639f873b04ce326a076c1030d223a0402381a90c1218344d182c501da0d343b482450c620aec39940ed82061a4474081a90c1218344d182c5008e03b40e0846f0e6613d44f8850910ae0efa0e0c2c50c1a18243488fbb03821d8431887330e6a33240f9824105d60afe148821a83830b14348873f03e63fbc6c086390e7e3cb41c382671e9d06a608186911d02011c7dd81c101020b1415f834d048a091c0d4822304262f6403e917725090afe0e082c50102040c3488e81008e03b47dd82bf079211bc0d48fef0e663604120824509ea0a4419c91770de6415c283873d0c661d8215fc1c1058a020404281030d223a040238fbb0f221d843b1833911660544960894d08360afc6648ccf04820a448bb42bf8e6618dc12c837f057e0b4410e89f10a12225c412833501fa26c24a6c2c50102021408186911d02011c7f78cc903e6090416881fd13e214245d688171d9522ce45988b922ee014c55348b984b249ec2c948b3858a1a447f78735056e07cc31b8aa907051e4616286910e7e07cc7f78d81045218e60a88065083622e2114c73d1f8e164a0f9c081010a0adc664838706fe09040a88f968383040c3488e811f7603b40e082e51a820d3439e876903e60fbc5ec8d450426082c8bb9285110600744598ded0a12) (q (ReplayFast.packedGroup 6 0x2e642d88e5901fe04044d18bd504e237cc5af8a68821b16bc28488d311a2236c5a18af317322244690830d1d6e396476e86250c4e133c08647e18a1237923eac9f10f2b1424392c9db0e430b6c8ed4697880e1034820905b052606041e242c581d2016c162410d83220434637468581d227c2162c02d0e1e184c1628bde8ccf234c4688b15176a312232acc1d137d187e50990e71409098e4fd833904c5151e8fd929a8a5f014c81344af8106126468a425b867a0cfc4d6415b80c2123c03d815a845b08447e041378e761e82095cb5910961212078c4af09521892074c52f02561c1c12d822d026e03c428d85bf10423dbc531861f0e4a1e740748e930e76467c3698e528a5f04ac383825b1f061c8409581370e0e3e0c28d852f0106199c39242c387c21c4c3d1425b845a04dc09580f120b204d412d82c309a742c4749422d826e04ac078851b045a16fc4108a630c3e16442498707005a1c943ce873b058219543698e530a8d0b06411905885232e344ee422d826e04ac0788707005a134c14886850582192c3698ad1195e442c40c86770d6e08b494d8e53134d1a1628d80830e4a172c81785c71a5e396c282872f05020a2c1448a6f197601ea160c29109a604ac38381370caa172c8178d2f0d2e396c28d808509321a1403f86b91b8a037c4d390ac852304ac38380f1005a134c39081370a3614bc04182c10f4a1cec39285cb205e171c697850505221ada392c61f0b22164c249814b1a5e46ea160c12b0e0e03c401684d30e4214bc09b82350a360f8c0d585930b360b02390c64b0da62b4471a86770d6e1cbc16289a68a5f04ac28d852f0d2d1b8e32c84748d2f134c078802d025604dc38386550ccf172c2e38d2f0a0a1caa32ac51b0c3e467c46b45479ffe19da297c2970e764a4a269c0f1005a04ac09b870720b2096c03186d90a0a0b2c397441b8c96379a12dc71109322a7c12d43c18a36227c2c942c38b921b8c9314137825604dc078860b0c261c1c01682cf17bd0aae124920484b3480c1b4413781e204dc4fd42039d9e114435c84bf04b104de09b842b0bd627bc3a788d9178a2d4c48b80a6826f04ac309860b0e0e03c401682ab116e185428d8c7b026e080a155c5cb205e171c2c18d2f0a0a1ae4148c2810e5d080e3a7846b0a5e27f43f086bf1ece268c101807c84b30aac39742038a3632d44844137826a268a053c74f11a22e6446c8a9b178a118c6a88ec317f211d47e280a70202134c757412b826e080c28d812b0b7e1644789882101e200b45fd825905221c348e2869f0faa235c281872102960f8c032840b075e0f02148c51b0b7e164407487a30c6634b212ccbfb07be05640ab815123ee1e8c3d091a704b1080e07889fb0a3604ac09b85bf0b2211f478982911f060b0c95182030a061404696849f044e03a421380650dea442c88088d311b222ac54d923f1b0a2abc55842c38522146c09581370b7e164441082030a0234b4074870f0d3e190c2b28ec8852304ac09b882102ae146c2df85910406140c280849f234e08de1f281f4840720842df91970c8a1594960413781e204dc095802d05863da439f8547040608dc81785c7059a15441489226846f146c2c8859318f63b3425c854919c215c2101c12b026e03c410182c30a8e282c2318a3d148628bc4d0893313aa0b4c20d859b22f223a45ce8cab1002144c28a82370bee04042af441b81e204dc09582030586151c4f48bfb005a290c28d85910b26106c09d91e5238a34b41e484e11336450a2a3c0f11ed21cfc5fd83df0f461c3498442c381e204dc4fd423788c62e3434386f90221080e0958f12826f080c11b85c70586416c2e4813702563e0c81785cb0b36146c5fd82cd0aa21afc14891450a8e1bd43868c1107c6101c19c875311a6236458a8a9b0ede48fa2a3c73317be1dd42708d148587080c09581371f0608dc1618cfd0a8d15ae1658213048d151e2e3902f0b96166c28d91890ee6442c10c864f0c9a0e2465d8fec858708dc2e48137141a0b0c51f446989ea317a161c46313d628c44d2893708d1080e11b85c9026e04ac7c185c7205e166c16082cd1ca2080c669855084072fec4d28a0d13ae118c19e87591dde234c46c88d117be225c54d8a65099a144c4ab8686826f03c411b85c7205e04ac09b83df005a0b343d187a10e1a1cfc282929d0e6904de11b85c7205e151c2a18137042641c209bc2370a8e03c42e485c7205e166c095851b005a0b0c5b3844b041e23340ac82031d7a1664270872f05020a2c09b454781e208dc2e485c7205e166c095802d0a8e3f4c32a8b670ad619f232ad1e30ea6440419c8fbc8c47011c120454781e200b409582c316ce085433e42c39496098e8f18752846f03c401682370a3604ac2c882630586106c69682cf17a5106e28d812b0b2603c463d8623078322dc28d85930f461c3434f88d7121215140a58ea9025a2392161c26301e200b428d812b0b220b0c7668ecf1a5a15242b883c108361cec39f8cc0878303c413182c30a3604ac2c88ecf1a5a22dc016859302760f0420dcc1323950f0639d8a4b1ca21d4c46988d9162a20cc54d89fd083627244e289d3222e0f0434b8b8c8837292c5a68b1513b60f0466d8abc858703c445b851b18f600b41318547121203044fe8a4b1ca21d4c4698b15169a4624392866684c7) (ReplayFast.packedGroup 6 0x416c164840a8453126438880090c162a7c88d8e630b324a846564101828e47f202ec0090c16040438687a300ba3e0c3198c1280bb0024305810100ba1c343d183df13f5040602e82351d2608a40748009091227544fd8ee5038e2e0a02ec0090c1601747c181010e1a18cc3d1410184e200243058d1f00bb0cb413882350012040420989f907c6071c1e189f9082600240e383e313ce0b6c0748a17059e2e0c0ad8f7f13a626f407e805d14110406138823502020cb211bc215156904060748009051a1cf408087d5055e0f8c0e3823707870ce459b4237846e1d4a080c0090c1600540098100855f3e0c07489df20061dd437a874f01d2002430588d3257a133a146c2af20063e9c4f8427184e208d4114828d082509c61468bcb0012182c11a822913460f7c3d186f50f421cf439d832d01d200540088013005a3e2442f8573162a22ac1e1844904e21afc33a8ee9089d0a36004860b005a1404949870d0e561ccc39e828d22ee19142c8859302ee1152242c6c70d921f32224c0090c163742209c0150022004c45e432d865a03a43098235065a0024305802d0452335428092930e1a1ccc395873d051a45dc2c888df0b2508a6004860b07ce055c86182290e7a17042c9432d865a07cc11a800901d2230c7bb900920061e546038e9c865b002430581f30f42170c0d590f915564ada11ac0090c16104c07480090c1608d419642af8e9e08de28488d311b2234444b8a9b17320b6c4ee8463055e49f211ac0090c1608da0f9c73d0012182c2e18d5282b7070c5b6400981d2016c00441018022112468a801102b6127a05dc1570891002607481f309aa08d405d8009020207cc38884258f3a126439d873d1c7e1af4257801704d50c460a381df06d108d607481f302021f5411a83e3052f311465b4235801247d405d41f38176040400480e903e60c44269871109322a7c88d911d0b32343c0a8815900ca231c3288a8483e702ec00481f3052e1cec39e8797046a12648c086bc852f02ec00482350e22126454f911b052e16643a181591d0d08d65cb81f3817608d439d873d0e7e07cc3888db914c6014c54292e683e708d40f98009017603a408087071bbe335439f873d0e76326c130905711362a142f44235801202ec38387a483e702ec0048234817703a421284d5084a02ec080800907be3da439e87a30e1a07cc7494425884a3e0c45c80bb01d204042b9848b0a12184c30a8485145a279c4b1858b13a51216242874e8d0b07ac11244858a12234c46888db15e62c54455882117322244598802b0b5e107444f830d0ede1dcc36386c902e21eb4028886310ba225c42588b705a6121452d9037049e1bec35046158e9e234c44b861505b6279a30acb151042225c81089768c27312465b448b80123e0c08080e91436285c4ef848b099f2854267858b859e0d14577838b0449133e07482db13964aac1c787531f0a234c35f8b15169a225c7ec8773157a141c2cd81fd0b22471433e448b81d2277c16d810100121b043a788d3162a225c3b787711812141c167859b0712272c2c8859317022f4c34f442581d2002445c80bb01ea0f7c5ec8101084a122c01687a10f461cec39e870d0b16133c3098674899f0f7c3d186f50f421cfc39e80e9099e0e74530837f02a234fc351458b81d234b42cc859102a2339a267c5af0a121d3c4698af3061a2c5444b84cf0ee60bdc4e944cf912e4af4185448b87be040400487a10f461cf438681f30da110961ef810100121e843d1873d0e1a33540f9c15704521124247859881c31f343e487af110e03fc78840bb93f603a445c802d017627c4284858b13fa27d44ed85af0c2a0b6c35f8baf12be10ac88340bb81d222e40168685123a0d6c080800913ea27f44fc85af01760ce4525905107163ad41728cc1084a1e6c070873b0e82122c0f940bb930a245c3a980bb11a60b4c5798b150ee61dbc7c884ce923b27d44fe89f913ee33f481048df82a2115245ccbdb117122de4688b990bee22dc87384fa83e71d1c0f9859891af0a0c13648b981d222e446184d483e705640f948cd842e0d2c18a48b991861a1445c90091ca2316a45cd0091495212e233884a916f236c44888d1173217dc72c81910c51227e01c80351239221e42a87a701fe37a2425c5f31d6d20864f185091c050a6601c803505311e568088f7b1d39199e505843d146d0406074805b020118566d289fc8b630204553807c82030024080841397f627ea196c5b1065904060048101082616c65fd87948b17199c3a742df9c06278a080c0e902020214004813507ca104c387802d0f4a1cec39e858b0b62184c33a8d2d098a0b7a309cb6f0dce054411445b1810a22e42c881511a5a39aa2c5c13500122fec4fc874f11a62c540048bfb13ea31644fe44cf8d8e40da209c00901d20cb65fd89f0858b2ad410a8064855f0cb434341f58bee3ec2080c0090e1e00b40fa8fb5055e1cb46778d52813707bc10d400981d2016c30a8613058a004c44380110da203a42f58d330202335485080e92006004c008858b0e9e210401888d311a22bcc015830d1732104c04d90e70a12234c46d8af3112e224401582dd01e20022080c2c50c26185469986d10ed603a430986152006004c443801110be210401885090bd6402474e833d05a61d4c46988d911a22d2c5798b4d1536))) (q (q (ReplayFast.packedGroup 6 0x16c46d8498f95d229944b585531c4125ee2858d5c92ef249456a892c9207205449648cb83fe001c6d4830102e23a42441c9ff001227ca43fc5fd1ad921f68178cfa90bf1e2c153878e909b0d4459b4841901e1eac0a191fc8fc3142c81d46db8bfa33b2368c64b0db6131e3bd8675098a2ee2195cc130f3e13c43d0415f8106057c7db42ff85ca0ea41c28f5f00be018c14385e116e10bbe2a28549098e178a078c3a90efe03c417785c900b503c61d4877d0efe1324172801701e23554032884d015e3cfa177c3a90efa1dfc26482e51cbe0a1c03280f1830e3842063c6c70edd00c60788530803b0e8c6de401586561f82009c1ff1c8e225a008c9a312ee1b44534906f0bea00540098011003a031c43f8d4311060bc468b839d006225dc368895f1d2629a48378e5519aa1d3c4688ae9068a1e3c48183c91bae074c3ef40c792be3a4c4bb86d114d241bc01dc8cb0e9d00c64bb86d112be3a4c534906f00220054009874f11a22ba4177801d201e004400a80131caa33544bb86d112be3a4c6a1925505fe220a00ec95f1d263a7419e8e9d003a00c44bb86d114d241bc4af8d691d2500c64bb86d112be3a4c534906f0ea6234453282d31b3a00540088013150a234c43e80f9169a2d0c42f803b108200c44c7897b0f120b3c5ed80c719aa1c04120885503fa0c041ca8ed5201d25ee4af8e9316761d4a465ce7311a1007674e895f1d261d4c1698011002600544698b4d007633dc4c78f93003a0d441c48301060607f4060823d080604ba00ec013002a004400e88cb1d3a00440098015150a2f6c43e401d92ee1b444af8e9314d241bc3a988d115d236bc534906f12ee1b444af8e930ea6234457480150026004400e82ef978221fa00ec2ef1f260d4400a8013002200ec4c7837f003a09b4164828304790076009801500220bbc7c983511d3a2a1443e8a6920de25dc4af803b06fe4b9c13084a30926007432580c71191007613086d112be3a4c00a8013002200741619058803b0b4c3a988d115d2299400788d3162a368c46d889110be2104018801d214225ec3b986bf072a1ad45a886f51b290bbe0088013002a3a74542887d12ee1b444af8e9314d241bc3a988d114ca2ba44698b1510be2104018874305a20bbc8148b5d001e0f5416185f51896043437a86ff003a0b042094a8592ee1b444af8e9314d241bc3a988d114ca2ba400a8013002200c42f88b110f160f2415382d3001e25ac43f8a851f260d4455488cb07462f42554c5f111b622444688ae911a62c542d08da3154f39a4548cc6f0c4d2a164af8e9319d21d4a534c95f1d261d3c80788d1173200244c9897718fe1b42531cc05019e2ef24bbc97720de00244c9851119ee263c4af8e93002a004c008803b059e403c2318a631d3a0d1411e8a691f260cfc3de8c1694d30d140e7931b062604ba531c95f1d2625dc8378009132626ae288925e92ef403c4af8e9312ee264c4cdca7b149125de807846312be3a4c3c380150026004401d898f018e1d3c46c88d1153629945cc82cf048a0d141a88e9d1f26482c6ea40ab85aa14440a180f701863c3c055881e92c724b42fe8d2292bf268c4c780150026004401d893892af2f0c43949398d222c2248ec513112d0bfe3a788d3162a2bcc5a586210022004c00a801d214210f43b98af50a6e0e24060852d03fa0bfc74e8ca30639240e31080110026005442f8841006200748508bc90f1e366c1ea874f11a6236c5a18b151122348461887731cd2427a342c685048d237e0c485e6918f12fc2628644918728742d78a46917b17a47638a2691730ecc578469b89021be434d48b785a629945d687810662146428b8f18914b014c0c48651098a1084892806491371474225854d00a619ea443c991001226a2431cb1515e6142c436876f0a6209fc0b884b10f661fa443180d305ee225a431c09f112d212e3378fb89043313479e479b8ac63bb23cac6bf1add1dd602d8de080ab015443946df9ba6291a351c9fd0d3f16844f94667a43e00242c546338d7e1dc230ecfe1136118661e4837f0c2b240c4ed46139b1e291a305ca21144e1b0451145e9941a10f451c45b191ee2e74641458b8a12356a269c34913e9133e19089da895f3ca466f838089171dbc3b984a702ce40da244d1c900c911566db89fe889f11742308a5c889333c45138a310b3a286a212c2d31f590fa64f689e3138a22944d743c383620b0a196c7430e8a10a2161c61900121872157c4c90bc10a5e0898064851b416c842806484e30aec6c04235969634340ff86df162a308c6168e8d05ea0e5c44b87cd1c8e16ea114c1fd0cbd07ce6d88ba92475064e4f4832113a904d60c98191066503a650e8fa5147501763338a18801303a402d8008807f26c416d8fe080130024305805d04520a3401f80090c160174074827103e604d424489d50e7a3dbc77282c3046a3a4a146c03f13f509c6004860b00ba1c1c3ce4135807e017409a84d2807f0174004860b007e08a604287110452109201fc05d0012182c074803f05861c1c8fa877507be0a5a01fc05d0012182c1388f8301d21c1c3ce8fb50f461cec39f803f051a399c8bb90bb132e0fa42c982b521fe053c35f85b103f61d3c0fe88d3169619744fb428d8db224e439642718012182c383879d1f6a1cec4118e62846b00243058e67038e) (ReplayFast.packedGroup 6 0x2d8c3bf81811a560edc375822f00120fe415885570a0e186401f83c913621e842f58c1c8c3327144f189e113ba177e2f686f28aaf15347978feb1a610fe61fc8ccf15590fe63bc889d1a6d0ac63c3866700123944401881505620f244d887a10bd61ee2195c03f13b50ac6728873913ea200c40a882d17920ccc2ab8c8281df04bc37686d5045e2f846a680ef0e360ac43a4879f0f3a18643b183f90586177c19542b181de04bc5b181870dda353453b822f0daa2f8402985df059e0ac402b85b08563177c30a858b0b3608bc39f8e111ca2200447b823102bd03be09786ed1a9a29dc11786d517c20ac402b85df1b6e03bc2d8c5b113fd03be09786d50dda35341178be10bbe0ac407787631ca236dc02b83390f0e199c44b8873190617ac6ff83c90c3918663cf81b30f39131e00882c30e1e2ab2262c3e308150ffe0be8f3b070207dc13640ef8ec204bc3768d4d045e1b545f080ee856304bc5b1818700a61cfc70882b10e661bd409786ed1a9a29dc11786d517c21d242c58de1045e166c2ef8e511002200c0af88f7102a1e4c1e78df6856304bc3768d4d14ee162c11786d517c21d2439f8b63030e060c029859b0dd614140428e110bbe057c72890cd04de2004205861911ee08c63a48de121ba1e4a0eac3cf226104be1ff87490e7e13143bd877d0312166c11784c700c62aac82f85d70b9a176c260858b0e560ac431b8abf01e20d343b4815f025e07540ec8083024e1c547b5831882bf27b451d8a1d05b64222097c7490e7e1cf4078877b0b9a175c6f08abf0c2a1bd43c988f7173a21ac1a680f1157e1dec2ed85cd0b16175c6f08aab0efa06242cd855b0ab203cc22c87fb025e030418689f0825f0ac418c8f6b041608c438a807b025e057a31bc2cf0312177c1de44c78ef61df40c4806500162bfc81f828b1ca21cb437a85510ba6170c2c58f3287ff1dec3be818907fd13163bd877d03121cec1ffc76107fe019414587350c6e15421ffc7630312018c82f85d70bb60ffc2ef8d41077908be34586e51772131c39d87630ef61df40c4828b00ca13141178d34898f1b9434584c697731b94345873517721b9434587350e761d843bd863720be15425dccbe917710ab615d82ad0e59311e3a48c4698bf0b1c1f0840c98b3112c33d4bb58992014c5da4c4d8dea332a624c89703ca1a1a622c5d30f092f7633b867d0c9a2f743c14add85ce2b72619c34b25650abe3bf82af0ef90fb61f685f500122762174c2e705d201ea609cd4b0ef5036e06d807a8ef3183c3bc4c1189e20b0a603c73b0e7e260a56ec2e505d2404c210807a92f7192c3698e248ef31844008436786ce300c0fb82ed85da01ea352c5630a691a7e38e8649034e18fa311c7090e16004221ac7ab086a1eb2094c6d71a5e1b5438586a70e121c6c3528707002206ac0d2869f0252188c4fe81a5081e1de41a98a428ef30f2419c8351161a460a311c2bf17020faa15fc2e5070904a638386d51a5e1b4c352870b0e12004436b869f034a06ac38d87170d4e1bd435f8129057e188c1f58b8113da0fac1e489d906a6301c60446238e161c1c384801107ba27fa15fc40f07d62dc41c2822505ca0afc11f41298e0e1b5469786d30d4a1c2c38480110dae1a7c0d281b303561c6c38b86a70dea1afc1e4877907d62dc41c282250e8a1cfc1728599057e04a43b1878d175623dc2cd8b430316333c2248ddb01c64402094c12906b30d5c311412986b22eac120859b0252062a3bcc1a50e361bd41e483dd081e1de44bd8ef506721bd435f8add06a630244ea497b86722b741a989e88ef31bd435f83c9175606940d981ab0b36062c87c8ccf01ce112234fc1a503661c6c38b86f50d7e014c87c8ccf07120f244bd8c1118261a7c1f987690d0a11243bc4c13874e0ec41f54c11948e289c51885f10f2623d4288889705b60b4c4f583a713ad25ee1c483c912f6416c6038771148e289c5218a3113ae17c419e8d1a92f70e241e483eb074e25ec3b88c0791d2238c5a18ae90f1a451a4bdca47144e290c51885f11f951de666589d914522874169897a8d3f0f244fa89fd0d3e332c3bc89d911d20b4c79c4bd98e821adc27586ba97ab1adc35e84bd09392f4e0d98010979315642ae85ed128d2f0e262854a961716745144775870a0dfc0d583ee8bbf2f0c58587751792166c02d85df01e22f464e38c8913612f2602d85df01e22c2c2c580570e9227bc4e389f313fe3a145244bc3961627c23bac5eb0eea1d243ce87a1057a0f9c55280109617016c2ef8353074635c426485e103062c2a5dec5f1198d2ed61c0929d02fa019247fc5631676152474580dd81ba01ea26bd04107010246169809083a7135c0e940c58a1614e42988439019a031447f4ba991a623644688b15001a2a6c57487710ee6341c366904496e309a46194b6d8e060f443c64b678b423bc46b74b5f87c60f840084b598e7a3dda59dd01920cd2cde33b8675043211340324b31891a004258cc7451eb92c267cd892a95e31cfc18a4aef87ba0dfa2b5c3dd0021148603285e105924c6a03ec5230a4201ee03d807c89130d146eb905b091101fe023856a80fb01fc03e801095ab1dbc5234ad181d24312558c4b70d692aa60a58596950b41041ee840a8d0b1a442b380470d0a0912534ca190b4a28924d1cea3254a296a2d8c7871bc2)) (q (ReplayFast.packedGroup 6 0x166c98d838920b60a644c34d3f839e34fc3bc83e1109934fe3b586130d7e073c2f582cf109a494498d83c903661e3c00888f720e62d0c281875120b60a6619e8cc4813f0a64085809f0bd61d3435f876b001200b430686090c260044163874f0e5a46d44684299839e042c3a686bf0ed61d3c4688ae9013e0024309802d0532018c166815f0e5a143c37a8a5f19fd0a66085809f00121dac309874f11a22e6457488d91536234c5df91770c8a140c032829921a6058428482ed1842343a04fccf70ed61d3c4698b1515e62efc305886d0b4a142c29c91db15ea05c404f82f7087a034c51a89990fce121269bd01911692c9e1698b27016134ce69c87790f3934c60ab8a6091932bac6cd88c89a4717f43054cff93ce1b044f24aeb8d961b1c51a48c990be345a3fec75315d63c2a38ac05b05661c4a0afc72d1b561c52062c3551af900ae656805b02be1dac3058cfb005633d451a86c9133224ac4b28cf708c6169407e8c171e8621cc16e8af3018900ae0158cc313ed07962d28862805728d436386c9133225943b585690ace345485c8cfb00b633dc691850908c6182c3fe8cff173621cc43b809f15e6211c54d802b0af6232434a81e50d11348e2fa8e050012184a68ec2dd112d303e2608504849b09346074d159a2a28aa68bcd17146a1b346bd4d178d921b046b04d158d8228b2687c6c10d9a267460e4c218c0e308267fc58b175e200c21e88150ff933ee50b86c1142933de50486c1140d1ff670287fc998b33144e84cf5937a1b044dd4cf1a0b6102420381cd19df0b340324ced8ef21e8a262c1c7098933a67ee919b0ef111ce5ba870108e5339e4688ae90c022ea223dc43d0fa62ff410081ff1c961f0c3e484b3095a14dc23d80cf008511161ca84450ee133863a78b1718d1337e19e82d3001d33763808ade99b7073c42647618ac61d8266ad0190a9d255e30d807a89ab159c54e43e993b627741f489df00b627842858957007e1a2c4f585a509aa207488489af008e118c2ae887315e62ffc46089c489ab255c1f489e309aa334e2b68cc2998f1a2c3b043e987d20d4c4ed43e992ae27743478ca50ed21d2460385630ace011c23183e913b6330610e89389977193403d4cb78b4232d24abc9db1afe255a65ac5ed19ba31fa656c5631985255e4ab8cad13c6158c65a4cad995a277265accc313b532b64f685f5122626042318ceb1d2e27b493586f50bea18844ab88f70e2636c24abc9df00b6255c4f2805b13c2277c01f89eb0b4a277421e850b15f214c4360886713ce2e645d385eb1bed255e4f089e513da27742fe8c970b4a00fc4f544d586aa18843a6803f0d1627ac7118d7d0ec627742b384d51bc21cec4ef895721cd328e2b38766990f0d3c02d44f983fe13e478e4c7595d2366a27dc2e90635110e2218d7309f514ee29d821101bd03362dc80cd17e52eee3a988d3162a16dc9668bba983b00349214be18bf60654313486395e6218c29c44f98e6e13e221ac65d0cb607fc21a4bdf8336068489d48ef981223bc9534bc9838e19124b8c5650a9231ac06c48ff81be1d1a464c023119122de19e88b684071c2c101487d8a3621f22d8c0df11fd147e00d85b08a3b054c4b8415d80fa452a06fc51d02b901ee06f807a829b053403d415382a601ea06cc0d900f5035e06b807a82b3056403d40b3816601ea0aec51f00f502be057807a8133026403d40198032057200bc01702b9042600b8108977b26d44db886d138106061758b8a82ef06040bb8b70820b169402c40b7816e0412527c55b17f2293a47fc5d511fd25064a0895b00f52ee68d49182829f053c03d42ed8a122b02175c2eb05d92df63b785290cb50436468810d15d2217a5b5c16d02ea189a585c2d320451b6e23185110db52ace2d08bbc952316cc3b74a77828229c23bac0810ee923262be857b02ca105453543ab91920eac53a8d4d0ef523263bf85dd1aa922762fa886715e621ac5748ac1111a34846a7885f15211fee1ef84088f8b159c3b247b796d60c02159c69100b6158c3b4805b06ae0d3415947939cf228ca389c69106a6330c1678685010a2f7a1a7c34d0a360d3c2b380e51fb61cfc89391c1063118de493899512c248044e782351141148e19d89b882ab146c0aa8599225a41ea159c79b1f7216fc15941558a46006404181548c5318a43db87b88c3b0e14601826c8b631a3c2d8432b865628b230cc9f11362271c64389f28bc31c44389801086570cac50b45b18c9e2aca2abcb7d138d0fe62f88d64865726f45118e2913a50ac62318f4917f108c62fe89f2845f175c57f415f9442142c50a412f80c6017c2f087c4807f1a4401f41038c461cc2077c5110de503b628889f280af1674811403f825e1b540778faf007e1d248258e51045e1bb43bf8d2b00ae03b42c58803102a200447b8b63076e18540818e811bc208c48f6861f1616057a081c12f01de3ebc01f87492096394411786ed0efe34ac02b80ed0b161ce43df8b63076e0e244f889c7016226c202bc73d0a9215343ae8567008e3cbc00d88c8807f04bc077877f1a56412c7d786eb045e0ac42838557065604bc5b180ef0efe0edc7d7803f00ae040c2d840bf817e01ea195c2b10ec2158c02d858a856304bc5b180ef0efe0edc7d7803f0ec60ce402b8615065500fe3b1833900ae03bc8258faf025e) (ReplayFast.packedGroup 6 0x30406c80af0aae0c6c69a87430d7e014c2648b2300ca27f41438385099d0c6e10c89fb0c9a193c3a0854b01b2155c05785450b36250c4e3864b0e8607f410a8d4d13fa0f1c5b0861d07d108663a686190e861d041dc862b0432152c2a483390cda13ec18d46198c9627e44e38a4b05a627bc231875511b22a6c62989ff001233944f9421987760864595854b062e112c17443bb86320eec18e460b8bda17d444145dd8a22476a2c7c0d5000e29fa19bc58f066e23da2c7c00913fe177402d4337973a00244ff805b066e16fc4fa85f513de2bb464389b0866f32ac5ce8827001227fc02d851b122e261493089b10b1e03f4302860713de118c22d8c170e6e145408883370f121a222c7cb9d1362375423189ee8a77146c974858f0a75177628d91ad1b621e3c84983c925d214ee24986d70b8e165c219815889f727ec4fe83891a7d0eee3a1889b05d10ee61dd8d4d077217721ddc53b0c162c8c07383bb0a9a19cc22584fa8c1718643058b330c57193c65d46198a761534305c44d25ed17762ee8d4d16460864305831b0e863164174460b9a9a08642ee8b230a8619ec3788cba8c071de486080108bff06141c144f78e1e1de2229c3b51825067e0cf8d1281db002407642ad838e00420cfc6210ac615a415683e9033e1e1c229419f8f0e199c3a4885310e622840cf84719b6e27ba0cfcedd149e118c2ae809f16a62b5c0cf87d908ee1f1c2318c170085114e3338e02855b0ab41f383e500221d243bc8aa4855b0ab42b1856908a511864db80cf1421114e3a480091f660ce43af803f1b6e318c30c42ad88a61de46ff42a591d223dc6cd86fe853316840ddc5111ab906467a68a07147649ac51541138ac61da207dc5110bfe03ec2ad409f8d0e0a943404093911233dc3b5809f17de024c0c884630ace011c67a8113198a00ac6608d7883231dac04f8cc317dd044e67b876b013e2fbc049834900562bac0898b9d11ee06446be87690c26158c6a7893d10be34546908d1683231dac04f869117dd046e3488e2682271dac04f8bef012600ac35f8bf90226144467a860b1c4e159c05a8a508227118c0158dd4812733dc0898cfb0ed6027c5f780930692016c305850b0b4a00ac6488e4882271dac04f8bef19f6016c30585a50056325a049c76b013e2fbc6628cfb00b6182c285802b05a6349c2318cf680571dac04f8bef0056184c049805b1a45024e3b5809f17de024c6568d1481271dac01585f50c2500ae3b580090c1600ac04985ed1a29024e3b5809f195a2fba015c76b013e2fbc2f587491eca00243058cfb0b4a142c0898d1500561b0467b843d0a6221ac474886d07123dfc1a4809282271dac00485ed0c15027e5df8aeb0ed6027c68a874f0322044c0dd84df023633d43b5809f1a2a33dc3a788d115d2236454d88d3162a2bcc57586131e9a341c2fd8d170b6a368c76c8773198a33fc0b892551cc233ea0ddcae719ed044e14c876b19ee1d3c46c8a9b0c2633743b5809f1a2a33dc3a78b431a42184c08988d915364b644688ae911a62efc687809f1a2a1d3c63a88d082371dac04f8d1519ee1d3c46c8a9b11b622444688ae916860ab436084610532184c08d8d211191046e3b5809f1a2a33dc3a788d91536234457482ad0532184c46d88910d82118496c8b4711a62c543a68bbf0d7e17c42fd860b1a1e00b42da81bb0ee618ac0b884f502361bd4167872e82371a04238833f02350a665758bbf013e34543b5829888c334543b58cdd08c213dc30986810012137c6d98624855b1dac04f8d1519ee044c3098aeb177e0a663a78191801202943054113946a1b244cc874f11a22ba446c8a9b11a622ac58a8bbf15d6337486b8c3f18a635944988a890546117478d8bb71db21f92052c5ed0b42234c46888db162a2e64448877304fe211c288855b16d6189c20e88970afa064405287c906be420204fc2cf013e17ac67b876b0e9e23445cc811315d2184c3c783c90f161bd435f87310a0618d4478840b081a331419c88b6822717ac3b58009185e182a04fc6bf013e33dc3a788d915360b3c5978b5f189e1e8a04fc299038e073415683c9059e1dac309809f0e9a2efc35f80470e9e23644688a9b15d24b643c6878f12621bd486b899d1fb21cc401685030a02182c0328011132e180c1ed81131efe339a156c2cf0ed6184c04f8cf50e9a2bac35f82ad06720d042038cc50712416c1ce850319fe1cc439a86f5005a182c67b874f11a623644688b1515362ba43b98cdd16da1e342d583d31a2d0ab614c81c70ed6184c04f8bbf1a8a140c28088f119ee011c0088cc50eb2234c46c88d115362ba453292d908e631544ce8a35055a0e5c66f8d0e855b236454d876b0c262344574847325b21d345df82ad005a182c5d48d5515890ab616786bf055a1eec1204d558ed6184c5df83d71751354e2d58da09a8b0b3c3b586130e9a1afc39887350dea00b43fe860a85330b3c14c840b081a2e0c1c48339198a22dc3228d3f8b36261a45bc09f19ea0e241698aa10ed6184c3108bbf15d6140c8208cff0eb20f3c823898715863a545a18ef304fa05cc878429985321d4c1e4876b0c26027c67a874d177e1afc4688ae90f1e1e3459f86f521ae3f64360802d12d22674305860319ce22dc1c48b8119890a6604f833f19e9027e04f8cfb1a7e34dc45a8063059a)))) (q (q (ReplayFast.packedGroup 6 0x24c29a854f86720b3c3468b2f0e5a1c3c00883e3126914d658a8c090a4e1b241c78c2d0ee612cc31087c7169a0b5456c8abd1b2616ec2428809048a0014102424590660b5412240ed81da37d209bc70f0ef204dc38680110cee153c33d441392da24cc52e42f38f3e1e741f0877884d7002405a87c710662d3458a838f05aa0bcc29a8093144625a44978a3508261ddc55e85a90b5608041354535802600243c38833071e0b5438382030a6a1e7c8fa8ced0e7a183c8cd8c950c5e18c42a289a68dbf169450a453587920f84953877904923f243ce42f3816a2d341c782f303fa296429a84128d4b192c88f4413867a28f2179c01305e60f8c1f080110ef22cbc280870d059a0ff432286472032104c790867a882745ec8a0840d883e13ca179c0130ed60bcc5fd91f50f461c34209840d0a9e04dc33b454f838e231c004871f0e3a131432286470a7a237a206c1370cf50bce0098787169a0e3c16a860f0ef21c3c8cd82c70c5e18c431a840d06720c0c06082f30a9e269a179c013001202d4419838f05aa10ac64a8203147a288c504851105e61d5229ac707098f1a347ec4451816a24cc4b687c710664a9c87a824f027e29da155c68d059e114433e4013801202d43e38b4d162a0e3c3b582d518121dcc2cd84491bb6131c4918a1f1b46004c24287e7067a0c0c44b80c10a4e141c05085491f520352009cb150012131c50f8da3016a0e3c3b98ddb0026252c3b58449144637d419e864b12462c541c78773181212cc35f87c710662d3416a8abd06062a5413e80a1089a112c3e484eb0fe60aaa263c009016a2c541c787731bb60cf41c78b1515c2249c4b087730b56302425987c710662d3416a8abd04fa09ae3e68245912e15dc72381df1c89004e0048657162a02d40098a25143e30240498707071e1dcc6c4859b0d7e20cc16a8203048a0f2495382490d6e1cec135424580121e7c3d1873d09d2325419e908e84071ae435a82490e7632f41b14013801202d43e38b15071e0b5460487731e3e2b842598ddb0b56249c3e6892712c2004c56140b5816a080c58a8c09012620cc35f824484d709ac3ce42458e92067c5d387070f3e0f240d992a704921ae427484c6816b148c12280b5162a0e3c3b586df0d221a92291c245016a2c541c78523145221b450e4523848a2c543b5819f164509ae3cf83c903664a9c161824909d21ae2122c203016a0024122835b00b6146c13585451d9e493a135c0b5169a148a101c0b5169a080c135800900b6148e2b389c306762af40fe87cb13fd1146226855084d72a4c1c780b5040609ac3a48b1f13e509ae58a8af30ed628a436f85630ad228742d28856840714d405ac0b515ce080c5a6838f05aa225c2b182f10c72155c181851101823bb44f94203816a32b457340b595ce2d341c780b513ea2bac52c86911c4e148a05acae70f8e20cc58a838f0ed60b546d18c090ee61afc259859b016a195c10181fd004a09f469a897b0fa2202c3e582050d46077c7629090840702d43458b15071e1dcc2cd8c090d7e2b845738787169a0b5452c83070182080c4f98de11c4e251c59989b684070bc428d89090a9211342b385570d160b3c2a840b5962a0e3c3b98c090966368c3e3883305aa024c34980b512563e640c7c3cf1d4902d658a8c0901261a4c1c787730966368c5708ae70f8e3c7c05a892313e61f443d988130fd22bac2938833169a0e3c16a8a59060e0cec2c740b5962a3024049838f0ee6166c35f8ae7169a0b541ad851b08662cac18380c10a9a02d42288ecf0406467c03080631282372c75584f1031e09ac2c34b2b962a30241c787730b362b9c28d8f1f0d2612cc6d18ae10f8e20cc16a802503fe1f443d988130ff247f409d85930bd60f3c6fc92a701522caa599c33b17e92cae77c806f028d2b9e02d8ae69647112466c4ae785aa2aa62c588968ecf1d9c2a483391ae91f1e4c287c7131a2aa44d08b4d15ce2af4575c1fd0f97330c3488353059e159c3e54ae79986159c19d897895532d341c782d5155203048e94aa995522a4c4c84aa98f8e263458a838f0ee6166c484842b067a2a243a94a938a2237d2544c8d9178a3c123e3cb1519b2149c2d289910f8e016c4d047c7969a0e3c16a8df50a56474a292c52b112d11562d58986848b091402d434f998627fa122c009205e0b2c3488455166a01fc4ec87c71386011c19d80fd048a087429290f280ff1a441a7807e88ab002422a4a7f92b601ea04bc42b012d29462878010846f40bc2e582369497149c02d415d80fa0574727859685ef0bdc63b49a78cce225a4cecb1518d1222632588891229250675582c30b210b861708bac8dbf1b7c3b98a46927b01f40c481851552126c05f48c98b7e055c3068bec916f006c32984ea91370a3c0c280649113083410a8065029e4a6a118c2311905220e4d3808519291f9617587468f8f389c4ff4769889606023acca33007e291c50e89a91276016c5148c7f03ca21ca29ac68b0a691bc606c85488c3b071c54246198356005a27dc2e5128209a45398b7089d71adc35d84eb0939015602a8eb6899f287c4e784cf137112d603d8316885b10b425a44cf8a220cec1698fe08773158c5a740b1871e02c206dc0db017d0c6e18d8c030b26165c27480108637055c5494219938e08644fd864f0c9a1d042a2854b1286) (q (ReplayFast.packedGroup 6 0x149401287c710662c541c782d514662b84604877304fa12cc3d987f9112e01bc002800703be0962076c013000602d452282f12266004c00180ed147603e44e1852503fa02d452280470d1a0b3c120821d01fa24fc41688dd180903e6009800301da28ec346838f0a4a07f45a682d50606283c06082cf014200943e3883315e6073c1a88cdb0a9e08fc1e48997254e06bc0ef8275026608142b2880b143a199c21c87d081db004c001838f0a4a07f405a8a45169a0b5418180f9013a0b3c05087c7040207fc08080ed13860d4466d823f0792087453340ed85aa1f1c05a80130a4a000c05081ff169a0e3c18180f9013a08040808a45059e042c07640f9871e0b540508013000602d429287c710660d9472283c903be09d407c4147889e1a1a080c975004a2d2c016868d145228ec0a38a0e81f32d3466d89c31e1e25d40128b4b01f228a450781010d1a28ec0a3ce41187629aa080c2cf01da291207cc2cf148a00b4076c9c301fa07f40238241043a2c3449f40a18026000c05a8a45169a2c541c782f10ee644cc6c94003962a0e3c05a80030ee62d340508d491b25028658a800318120e3c3b984b30a4a09f401287c710660b543d987f9112e01bc1e989510e3e0014003831080df2c541c787730a4a20cc95390f503be15dc002406d8aca3f5a001c003014214944198b15071e1dcc03683cf254e077c58a8c09071e1dcc259852504fa00943e387cd016a25b416a8245000a225a036c0b510662d341c7876b05aa0bc41ad81610b6a05a46c98a2f06ca0ce40e783c911c9000e5a68b15071e1dcc001833d1b25000e58a8c09071e1dcc259852504fa00943e3883305aa1ecc3e687d10ff2202440980f9112e000c38f8005000e077c1b1836907a6051a002c525162a302413e838f0ee612cc3e380250fa2204c3e688090f661fe441982d5040a30b48fe80a9028e01bc0cc80ec8007000c036800512c208145708c2d020103e62928025162a30241c78773096609f43e387b30ff21f24050883305aa18840e78897109a0f2495390f503be02a42bb85bb028e01b472540a1962a0e3c07c841101420aac57089610e3d0aae58a838f0ed61dcc2248527181212cc292827d004a1f1c4198b4d05aa26dc50f83411b2e3c3c60287b30f9a114446887f9101230b42ba40a181f202d42088b15071e1dcc60486bf0a4a07f45798573005a028432b867d085614d41558b1518120e3c3b984b30a4a09f401287c710662d3416a8a13136a14ac6d183411e1e301424287b311a220243fc857595d208146cc8310814315cc2088b15071e03e43b98c090a4a2bcc0498693014242e432c852b0a6b16bc58289b88a572d341c789b506823c3c22840a1962a302404986930ae610441c787730966149413e80250f8e20cc5a682d50a4e0cf41818d930f661f443f48813112e163c0508451962a30241c787730966149413e80250f8e20cc5a682d50682365c3d987d10b763e643fc8813180a07fc8fe88d1028e2ba46cc4411962a02d407c838f0ee60b544df8ddb145e15cc6d188970a4a009458a8c09071e1dcc259827d0f8e1ecc3fc80b510660bc41ad8d570152051c0518bdf166503e605a852b137e0cec29580b5137e2d341c782d50606033c7878d970aea11443108525004a1f1c4198b151aae0f3c95381df04ea14d43bb80f90b7615dc44b40f9962a0e3c16a87c7016a149422885750a562d344df8d971e1e0c0c0678a191066355c1e792a703be09d429a87770b360304178835b094616a451284110fee20440a3806f17be03e477c882711ee0752208c51b12da009440487af040a104432b901a8a6b0b3c4b681fd0d7e3f6402382411992063429a86cb0d8e28dc73a8a3c8a6b00943d987cd0ff21ebc44b8517028d14ae5a68b15071e1dcc19e8d9305aa1f1c2928025162a0e3c3b98c090966225c13e87d1102618844198b4d060614ac2dd871f0aee00144ac853523f915d6310871d016a15d44a2871f005a26da38fc525162a302413e838f0ee612cc01287c70f9515d61c782d5154215d238ec525004a02d43e38833162a2d2c1c782d512da00b4512868d146e282c10081ff1c82225c61d8e471c2620443e691fd0b5630da228c5010e3a188438f80b512da13340418525004a1f1c58a838f18121dcc35f84b304fa00b451285ab1c2e114451e862324dd1c7e2668525004a02d43e38b15071e30243b984b304fa00b438f85270aea25144db87cb8b5609143e645758a4a2c54604827d071e1dcc25980250f8e2d3416a83411b2e1d442dd83cf0ae91c7e2928b15181209f41c78773096600943e38b4d0ed60b545de83411542365c3a889591422385c2ba471d8a0214940fe80b5162a0e3c60487730d7e166c395870909e2024c46a85010e3a36ac33e82cd089a406448880648e3b1ba45b790191221153e0e793190a0236ac3998dad00a6333a292c2d5112e2d3416a838f060e2c543b98173181229643e388330a5602842a782791d4a0da40cc8577028e1fdc3f385248a9f028429581730966008c3d987e90a4b0cec06a426b8c962452122cb15071e09143b940ed9df24a9a009c01300121f1c5a68b15071e0b5460487730d7e03b413586930126153c56c8abd0606364c242871d0a4a257443689588a4b0b54122852514211c760098b1518121afc076826b0d26) (ReplayFast.packedGroup 6 0x2454108808d0cde4244225814f166d023639e873b191619d203fc05b00de1cf4369873b00fe40bc48c8941092610cc29a826a80ff01bc369821504d501be39d806f03221c2404680630db2141403f86bb050231b203fc06f0322188c37a803f0e92001439f873d0d6201fc0ab8387070a0f240d983890b26166c66590c724ee283203fc06f03223b3c384808d00c6141436c86f5007e016c3a480050e7a0fa452f88f5162a0b042a2859b00fe158414a407f80b60d3403f42c18eb60b2c39a408d80de064431186f5007e016c3a480050e7e40bc91284931d9e1ac461e80650a8e089c07190a50bd60fa4046896b1b0e27220c8c06f00b61cf439d8191058240bc18d89410b221ad443e853b18350c6e39d806f0582427402d902f0e9200140c883e9079e00fc39e8f451d9e30f44a1822701c61d6c5b4872b0ac217ac35f89fd22d60702160c73b0db2233c35b8f4522ad064602d873f0e7a1cec160882311ce42740a885970636061461e406f807e016c29387490e7e01bc5188a0514561e4c5168b8d0c6e228426992c280df00fc3a480050bea01bc5069129147e4a44654904f065e10fa037c0930e9200142fa805b0e7e1cf40c88575235a23dc47a8ae922562c54037842b0ede1dc42cd8389121215142b3856d247115d63488cc30e2a0d4c1678e270d0a011c5e6456d9d520c6a2b0c71319860d4c167870b0d0914ee00d8f2e8a6b1cfc39e8889042a08341e1858d00ca037405f452b8366190a292c463173513466868a39143617a432f44a3974a12ec45b448587523cc4157447985b627a2228ca451bf227a21f6c6bd09d22f521b5c39d1ed90d960048347073a0b9458983df06ca23140e18019002e035c18b4365873a1fea188c02f10be3484553412386c60dac0b380a2807317f44b54037842e0d14167868d0716091c11f8035212e3ff402381230fbd00d61a2868d042e0b3c123838b07622ad4326908701ae011a017c02f062100ce01d85a11ade1dcc2bd857d04fe129c0b38f98805f00bc4b6803700722b943a7402f86ca0fb4017881d12a100be02d811306721e6c0608037006600d401c8945005e045c39b8d250fd50fb602d800912ea0d9401b803912c217d41f6887710f62e7454d882d11ee2d144b48451128a2d741e4800912ea00dc01a80391af23c8c4a4853b07d111462b38e2312a10fb6004897512c217d401a80390abd0d9601b803500720d944b683ed12ca1a1c45088a71696205444f895908a225740048cb312ea3ee44b085f50abd11461b2896d12aa00e401b8687114e205401a851118fe15844b085fd033e00121f6c3650d1625b21b2c74d005a0c464ae8511006e00d401c8f4a85570b7454b427587da273a05ac26904c2054c0a4849100c9023e047803f146e1a34368408f807e1b54505877d011e0b3c05a408f807e0e8c4f48aff17b6023c7048a190a161b5455f89d505aa10f42818fbf175d02d601d803f074627a457f8bdb011e382450c850b0daa2afc4ea82d509460e2421e8693126625b405a8731148a1bd46fa8bad0e72228444a883719ba1a04341865f08ba07741008e1310823a8c1b240b5876a2bfc1d186d50e0e466c5558ee2811f00fc512408d87d2297c47b88f5104e02d45dc404b8b6e37c2010c03b004200cc538403b80762684046899100b6012c2b182aa809700ec4d0808d1322016c4438995009647a44458ae918961bd43898984811b0c44046808f0a2209d44ca804b0c5109d6188810b04ea269401d89a1033e26a42fe82ab0ac626344c480470b4a118c64b8b9b1332033c460897c855700ec15589a0862300ec4d08979062218e44ca4311807626844bc831100b626444c68275134a16940468cb513110c4601d89a10ace0aae661898484eb00ec13a42138dca2bfc622408b8ba23c0a035cd331a721c34301403b80762622034c0031601019e1d1873f10de2ed43be404d829a019201dc03b08c6022a025c5ed0bea221a024c34f042500ee4c2803b067a25f201dc451132a00ec3c388871caa26942d082ab0e9d00ee01d833f12f100ee4d48451132a012401d898080932624035806900ce0134024804b1a8649546b083111319114619c833d067e25f44bc8985039e0b3c66d810107920e2482d83b3073a140c4d2841d1352114432285eb0366070456383f088a3166c2648afb199510762818c5f07c61de4008864509924a3a015c2cf11a6234458a8ae90f1a1e2c1e48b8319e2101c0e383890c461dc401584118d1a2d921a7cc290416037a188c74f087a2a22109c0e51852084c83142ab91b6224420e4275807e2682045c08b011e2b2c23c42298a9a10ac11442598ee219745be839307220b84835424589a2189a0efc1c70c76040a080c347263103e6130838481430d145bf400581f200fc52380a10d1e199c50e8a0f000a3a044e18f2b194a301c02d89d908c628a40678c17150e14e207cc0f9000a350415c89fe81f31a4451d80a10cce2cd450e80050c72283c23189c3008e03f460b8f4b11f221ca076c6750cee113410682150b620192050c0050ac60d3a037c89511c619743b881fd07124322002c34f000a159c02389ff06a60b3c49c871305761a12003c46301fa0cec5328b99127e305c22d8aed18ce2d5a002c56d02161d6450740038026000c00280ed13fd001605080130006))) (q (q (ReplayFast.packedGroup 6 0x70c6e48b3100c902e602c803f0172090c104874900de28342888de10de502e612182090e9201bc02c8de1000a09641a980b904bf159c18889b881731d2403782430a22001410482d300b2378470f825f1a4e02e4541425f86a6096410482430a220b4c03780590e7a1cec2cd8db30b4215242a289b901c610ac1b58a2b0da631ac22684eb01b2097c032436b975a2bac44a865e86a7082412182d30e9201bc02c8de101fa0d262888f410ab50c4616985a10171096610482430e9201bc01f805908920962158c88f062109666f0800504b214445cf82b1142647b45008b9d196e2e8447b8d21032a0f541e042b184e2249c30f871510e509c616980b884b3042c66940b98a2202e444b880107ae21cc44688f519c60c42121c20905a61d24037803f00b237840028a1f144e090c2c584491422387c6448a230e3a31e42158a03192e4344510424380de280c02c8a1f0e92096400242098e9201bc02c80050412090c50f8a0304b349ac37a8712848700fc0378209144e016450f87491bc200142c58a11048621cc5ce8af3162a1632104c2590e9201bc02c8de1000a082450282710f1623dc5ce8aed0c3e046c4dc427186921d2403780591bc2001439f873b0dea1e4c1388b9d11ee4bfc3c7839d1046424c1e4916d167a10240bf85e3015e12446e442718ac2187a104c5110e9201bc01f80591bc20014104878b11ee23d45ce8bf919c6283448d89b3023607945004209869214443a4806f007e01646f080050dea09c45068f530b420ac444688f517822d741f483c9073a0822158c5a10e9201bc02c8de10e762c54423857b08fa1e5435a4271869214443a4806f00b23784002873f0e762fe45d0887307920f3c42383e914c20dac5bf839d027623141bf858103da0a0c136847d1b910966288874900de00fc02c8de1000a1cfc39d89d7139e16844e48bf9174221cc5ce83cf108e23dc1f4857b07f2312c154847d13a61bd41d08dc884872fe45014231865e1fe20f5c511139902462ed8d4d15fe38f202cc03f03d608c403782590b161d2400280591692286c4e580f514020fa42318523129901660f5823100de09642c58059139a0d4c50184630572147c347881d008e26dc1218c1703fa21cc5a6809080b307ac3a48231000a1cec02c89d7139217f42d284631986439c64b80550eb615a443b89d10856011c54d86750da6274c49c821d168901663a4800504e228342d280590c7226ca138c749000a17f41699118848f220447488f70afa15ec4b5848a83d708c466182310eb615a40238349059e24e412381eb1ffa089413888f084fb0b2c0fd42318c7201bc12c8749000a1d642c58231122e27cc4f789f113ee21cc43b85fd08c610f41588b4b15e62f1464b8f7d0cb6197c10f84ab0b4e09f433947598c7201bc12c858b0e92001439f873b130608c474289c6869b0a540fd42ab9492272212cc25902271a441a6811284b318e42b18cc30aae0aac80c859b0e92001439f8259138e26c42fe851105a63f8440083c90c2a220465f8f28855718e42b1873d0a92030412c85111d5232b44e3855713620b4c07e873905a61d24002873f0f7e20b418183331c420e241e4838107d109662b1806f198627ca017c02f055500ee01d8258800f00ec0034147805e00ec0a344138076104a3a6c03b1f3106f601d81bc88f700bc01d847a83cb00ec0f242a5805e00ec1524435807600bc21a471f807600bc60e471d805e227238ac03b10c51bfe01d88ca8da300ec01789a2889f00bc01d844e8d0b00bc01d8f62891700ec2454235807600bc11a4673807641aa070c02f00760382053c03b014d196601d8ea08b7b00bc2de4087805e021a31dc02f16f118de01d883a88ef00ec01784768c5300ec0178c2a879700ec1e5460b805e00ec709401f805e00ec00f4603807600bc81645bb8076383a2d8c03b206d163e01d90348b1b00bc01d8b208aeb00bc01d8de28adb00bc7234547805e3e7a29dc03b191d14d60178e768a0b00bc72544d3807616ea21fc02f00762d421e0c02f18dd0e2e0178e0c866f00bc01d8884865f00bc3d84321805e1eaa18dc02f007638ca177c02f0f5d0b2e01787a6858300bc01d8a5a856700bc01d87d8852b00ec0178854851300bc01d87b484df00bc01d87ce80e700bc01d807284d700ec3e8405180760142113c03b0f99083601d87ac83f700ec3e44191807600bc37f411180762a62076c03b022101be03782b300de016c39d81910da6212c076419180b6158c31c869102260d34470414f80fe0cda046d1ad00ff182c4fa406f80de01fc374806f0e76314403f806f0e76245414480630cde154203fc07f00de016c39d902f032224540469091089a112c032820d029d0646037807f0322016c817803f0e7a1afc1139091089a112c33982ef00ca1d742b3814f02a207ec696894083f71d2400283e9079e394409d873f0e760214866826f118a07ec4fe8557043a450c7ba8ad2844f1afc037807f0322016c817803f0e921cfc39e873b12121514060875b0eba159c33c83c11d52259c2cb8f59002212f424f81b3034e226c00d88b308120fa44fe85570642271a0c8c05b205e1cf40c882270b2e424425e9300844f016c817873d0e760bbc3ad875d071609ac11389091cd602bc4a08dc10b2109ae39f844d0ce63f320c8c05b0e76) (ReplayFast.packedGroup 6 0x187c043810b0b4601d400483c70b5e031429280230289031603a868b018a27ba0a2cc7f03ca21ca043c61f0b5e168c2c68bd080eb149c02d807511f6224447b886b11ea142c043861f0b5e14c434585af000a2c543b785f10a16211c2bd84a70ee609fc2be81670d7e009c21581fb1a6a19d43f981ef0c9a200404c835f028a06e40f240758c3e00142f8850b0ae6021c29385af00b2070c298842b21a246b403a866b06aa3594195409d813a05940a241c3800a17c428585af10ce21ac42188e90ede1dcc0ccc27f0afa059c35f857b094e11f43c7878b10be066437a869509b2070c6bd408794960f1c30f80050be2142c2d7808711ee23d44358b15108e1dbc03787730af615f4253869302ce09fc3478a8b123609ac41e88011bf20b4c1cc40878c3e00142f8850b0b5e1e3c3c5896b07921bd41f4808710ce21ac42188e90af615f43b7848700dd021e002861f0be225ac1f4878b0dea1e3c1e4850b0b5e1ab4043888111d215ec2be876f090f1dcc23e813b0d7e0e2431640878c3e16bc00285f10f161ab43498d9b10be142c0438a070872310429882c1085e212442d84870af62d9c42286cf11da09fc3b940879b3617c442f850b1516246c62080868d5b3d4c54590d68d1f24ac3a64087810e0aca337c0cf03c90aa65748843055119ae02c8ca48c3f16344fa405b80b60f1a30ec5f116b625aa0ecc17f03b1178e01f85a68bb7054c1c045a780b236dc4fe45838bd6160a2d1c07f0b1b01646db4585901e0b022c1c7a10f3a1c345af44579e86228422b4561960e14ea2aec8d311a23904532865884470d1c11145438e821522291c22503e21c2c35b41a9835233b228fc7310a02140c30e80108a3b16c43b944bd8b7a07ea24fc56300b234421abc05906ae328a213c71d18f1106e80b878c878f01646db89f287771934327874116de19ac06e814d0a9a014c1c043a5865a0baa1cfc2e51f2902e639b8abb173202e2143c05905ca09a447f422b8456121a141c0df0a990a061a5908484db01ec2a442638e8a0d3a115c8490581083e072834b042e0eea0aec44d02b9070e32586b4834f039c3158ee100c90646071818a81af193432780d682bb1b9c33e415584160282090cfd31805047613d80bb82ea134a016c51b0102055c107802d003602ec090811d05ca22cc0d98bed253616642cd85c9074a109c15f8747050601641318af0823b0484016801b02ae146c08e85c91d562fb40ae848f04da40fc3768782823b048405d802d0036083c0ab851b023a06442f581a702aa23d458a822b02ba15120d3c02d003604840ab8081032206cc4598743023a020c28d8567034e3aac29e928a834f048401680830a36160c696854d04da017c54e419182ae048408e80bb1192083c5f6859b13fa01bc4718ae900fe055600491ad0009047608e8121805a146c6ee849b0ca23aac8178261231a0a4c7bc411d8012232410780bb13f643ec0ab818d023a17ac8638bed0b362fc4037411d93fa27ec87d8adb13fe43ec3c589f9138e1d4c4698b1513ea245c0c840bb805a006c10788c902ae00241ee8d310176069c5f6929b0b3617242e3839f1f1a0a1c140811d03860554090840683f328f419e89d2824306dc19c81210ebe1542090c12100de23a44768b4311221d4c51783110c4d048652190c7192628c208ec3dd02ae069c5f685c71f1a4a6c14080bb0106146c2cc8d2d073e00b400d808111661cfc3a181b5080a02dc090811d0a95069e05d83dd1a6200b400d81570a36069c0fc8eab02ba123c2a6854504da41047c6805f05022a74096840483f3069c1ee8157205e171c7c68281150902ee1ee802d02ae146c24d8eab1b9640bc1308f8c80df024c3b7402d805a07e41e3402d82ae02ec5f682eb25363ca41ee800903f201bc13087750516014c28d85990e8e1ab4016872c83f3055c05d8bed0b924a6c00482eb1e520f7403782610eea0e2446483c90b3600144fe877311c62ba403f878e817701bc175851b036606c42c2851f1d5501be17581570106146c05d81b3070e14740fc841b00de1d1a20dc51b05d6020c05d81b302ae0e1c28e81f90e8e0f1e004874a841f055c041851b0836083c1e382eb0a463ca41c3873b205e4a6c75581b10a3e127c28e84bd03da245228fc15707023ca4249825d127a01921e3c3c70da629bc2198261205d0f1e225864d0036106c1078157010222cc17283c704da4a6a1e3c02d1bcd09b600d80810a3640bc1368eab0a9a3de4247903f030a41041e3441b82ae020428d806f00ee106c817929b1d5606cc28f854d0a46123c24d806504da06147bc452380ee060428e451f8a36112c0c09090883701bc0ab851b0836112c175818122a23ca220dc15708363ca43a1868f1bcd106e28d81b30d16106a107c51b0366055c94d85230a3e055c0d9929b035e146c337915108961b4c175820f017d148e0ab81b317da4a6c28d85430a3f00b420dc0831bce106c32680ba895701f40ac8596891738bc3c7436b88f22eb21a9c6c90d8e07ea188ca2f244217b40048a2484e316042bf856d0b46089a033c3df00cd09664688b9911b22a6c05cce710ab9016601f80b913fa02e402c89f500b21d2401f80b900de3784002891713e61a8c2888271048e2e7463f89ee8487168413889c684131cfc39d8c9b04c206a41c08409118a)) (q (ReplayFast.packedGroup 6 0x289c08089cd0372140c820840393c2000c46983f580560fd20dcc389016a289c01583c7144a04044e6926f0d7e06e45108b6f07423e144f041b9816a289c0158239078e289408089cd0c42248c66d89b714061d544698b4b162a2d344828c3b17fa1ddc10084d305a6365a05ac239016a100c0dc84a50c6a1c9c20541b9880608e40dc878516c614960e68b1c88072bfc28186eb24dd02d605a8aff0bae140c375864508061cc205ac0b5094a2d8c3938b7a894b140c7aa90750e52108a05ac1b90f0a24445b1404d84ce098405a8011091a12940264521878e337c51244c389862ac211cc3c7144a04044e6833d04710ae62e985d91a96175c1da8520847304044e683c7144a0ae451382390a020f8c03489e084730f1c512823914520ae451382cf079204044e687310d7e1f043a8859b11a22ba4532878f0bd619143c081cf128d0ae611c8a29059e0f241e38a2505721cc40dc86d516c6288c48885eb0eaa2ecc46842b98572140c57f42b9963604044e683c7144a066415c43e387b615aa11cc2cf07be0f8c1f0877913c200442928501165e1ccc0dc82390efd14961e38a250202273451380131601096612c875489b326dc4a38d910f71118628085030022416c5fd83e1058e4872080c1011452280c167846100560f1c5128621006e1d444698b15023a1c1c29284d90a022d7c11b411d878e2894015875111a62d2c5108c3b162a248c511809300de30b408e8d0c8a4b0f1c512846100560404514875111a62c5401b8a21068a0b3c38381f30e62136443c83148203118401583c7144a2b6c08086f50f1a0f2452f89e1073a08de1678345080d0406230802b078e28943a888d3162a0b3c26c8101046e011c14b4237878e2894230802b0ea223444698b1509b2040411b835b0e621afc3e087710a4a350c510452582ea2d2c17889230cba09ec746863689b30e2482d87710a061afc39844a78d96083208ecbfd023911865f38a26846f29941e382371449025e1e38a2500561d4c5a1876b1246287c22483568057121404b802b142227cc1e38a250076129a146c0df164a09b201dc1cf0aca022c82d8b80806b107482d402b812e121419c83c7144a0cfc4f989b7039e336c1678b81006a416c5108503083a28a41678097051a278424282f106720f1c51289230e9e234c4688b4b162a00ac3988a030d7e30ec01d402b8dea00aa146c3c7144a129c24280971b8627ca101c5af2165025e1e38485067228943b58203142211241468a21042e0cfc4f989b701ae11844698af3162a1dcc3b783890d7e425c04b867a851b0f1c1018a11144a1d3c4698b1515e62d2c3b58449090a0ce43b983891a7a14c429b80c1133e14b2101c3c7090a0ce4512833f13e626dc107925501ca28843a788d311a22d2c58a883315d20b3c26c86bf0126080c3b98389224e0a0468287430e8a0ba456e90130a9a1244685828c84071afc92a89e105b6287c3b68bc114521c1c1018f450e611366072876f0ee2166c1c4912704461d140fe86630a99129e19f89b6890f11cc38f4485939a0f1c19e8a2488e30b3c98c4461878e1d3c512443382e218da1fac3c70ea628921f2c75311a22b0414a8bbb03f509b606f826c877f00b421982eb02b20e1c7ac826700210e2e5a181c305610d7e824903d1ca102964698b15014a35ba1abc88f11d223dc69086250ede1dcc1c584ad0b610d5658a884718850cbe9288d1e86570f9c1f280110e1a1b541978aa509d20cac35c432f8daa1cec35b832b86da1df217fc3a905ca0abc242916302fa07b417f42978a02140c478905b170206940e68997052d0ae64db834108c22844501850315fe0ae483a859b180a0b4c4698a0314222bcc5a68e61196228840fe868d17b90ae635f86e514423f8c3aa4243937e27a450c8a2513aa0cec6424237936e278419f923681af035c843421987c20f8c00883f500a64a3a0f9c73f05e507be1a88db48387236c44888d115d22f820dcce4d1a950666167931a83031a3416783bf1fb1031e2d980c6828b145407641178cfe3752010c117020a00144f7805b13e2008423185a30ace26c457689b1122e0bc443d8b9d105a23dc5ba855705a6003c6bc8fa301da14546934117820a27bc4fa8009078e14442ef402193de016c4f88917020a27d417880590d2234a41ab80051362155c1698145078e146c0c0859b0b6616d42a485a30182118c0038aed01fa35e463e88170fd62e7411083d70ece045c47b839516ea00820c0c05b13e21a446948105028a0f1c28d82f10332060410c82370a89066616989f513de016c4f8869106ae26c400282f10aae245c4fb85a324d6118c003870318fa238c44583d71e3e151c3b9418180b627c428d82d3020a27d44f7869106ae26c400282f10aae245c02c844b0b4607cc23180071af2060463e88e3111608844fc83d70ee63b442a34145820a1a44694800513ea0bc42f88242820b127c02d89f081a7099c71b405b80b601d602c8d4080b7016c08282b900e9016e2938075033e001402d863900e9016e069805a820b292c1e385a50a1601d40cf800500b2331c2b485fd149e21cc5ce8b15108e23dc43681990edd034e4e3810513610316069832f0fd1021e23e8ba480eb01d457e80870b4601d400483c70a16187c2d780c518fe325c439830b112d031602c8470810f) (ReplayFast.packedGroup 6 0x148416982c1088a0832022c3c7016a00ac5128097139a287c491875311a6234446d8b1514ca2d1c44882d30272368c09680450232042c2cd876f0ee6189c3128395026a12b40de412d8a2a144c2f985f70aa603b449f411982720f1c512802b0ea6236c5a388d1012e27344918045025a288c50181971aa1011628a85131732299405a8a1f124626dc26c897f18ce001c10f80ed0b7a011408c412d8e0e31840708a110272141c04b89cd05a60f7c1e3802b144a248c50180a70856423c2a2854d071204b41044139812e2734169831281c30f1c51280b5143e025c4e6802b0ea6234c57985af162a03842938aa881c30bdc3b9409783ea077451383c7144a00ac3a988d11732038451180970e0e0f7c09c91f50b160d942f587b9136d04e60708a23002607d40f481f7027234bc073820682730e7439d86b50d6e138424b804d00f629848708138822f09fc41c886111620e64027817102da045c36741f583ba289c1e38a2500561d4c4688ae9016a287c4f082111452366c62081f48423278416d83c7144a0774513802b0ea6234c55489e105b607a439f873b03ba289c1e38a2500561d4c4688a6501c2288c009821121be26dc54683c9046d084638383b120b60ebc5398d2f09862ca20f4c1e9012d081e1ce82e5215107de1ce80e114460f8c6b1839f14c2099c026899302a605243288dc883eb077451383c7144a00ac3a988d115d2236454d88d3162a02d450f89231db2121410841178a6e10f412240979452077451383c7144a00ac3a988d11732299457482f1016a287c6f08d691782025c4f09255136e045c26c41e983ba289c1e38a2500561d4c4688a6501c2288c4918c610e0e27843cf879d05b60f245af85eb1f46133432c41dd81c207dc51140e1878e289405a869305e2287c49181e914421d3c46988d116962c545328b9903ea289c015806f185a343419982ff089216d41c481fd044618dc4a382db123a0cd40ee80e083eb0f1c51280b50d260a0c4f082db23b641242c541e983d222e451341e98cae0f1c51280b505e2287c491802b07ea234c46c88d1162a29945cc82ff1a86278416d8ed905ce2474135880b040e0384128821f03d1038676c82e703f60b6c2de81f51db20b9c07043338d9209ec6cf43139bca0fd217fc5b30d8e1f02173c6c90722367a141c86f16360bfa108c037144107de1d98dbc823b27cc08e873d0b060f1c5128525144e00ac3a988d11732141c2ad81f7193e27320fbc745069e251a08ec3c7144a02d42928a2700561d4c4688ae90026288c50f80951451004e18983c7144a289c0158753144e234453288d3005604740fb83c90422278400989cd05ce0b6c1998947041630a2108c11d03ee0f7c4f9411d83ee0f2432980b5143e0f1c5128923145204741348211144e0fd446988d911a22c5454d8ae90f1a424c59f86f50bf6357c35b81610d7e1b4c3b88a210e3e09ec1844211945207dc1e480b50422234457482831d7e1e3a141c3c700360474329874b0fc908461e38a2505061d5208ec1f7079228a44f084f7144204745138b1b07d504761e38a25016a287c491802b023a1d442fd85f911a623644688b1515362ba476c848483ef02d450f83c7144a248c1088a210a4a289c015875111a623644688b1515362ba40fb8a29188214a44e6852d13c23b4c6cc8ed90e3d14b6134839f13e514a61e38a2500561d444688ae9016a287c62088d91536234c58a89231e3e000c6d189e10e3e17ec84941f783ee47d2108c65300360f1c51284f713c209a46b1825d071205ec36e81010946018c1088dcf0f76273227bc4f7144e149658d89f289ef0f1c512802b1602194c00189cd0da62e42242cb15083b3b4c38f43159ac609740d6817b002d07de0fb80b50e0e185a0fbc653003637641f681ed03ee107418983150d6a13a424e84bb078e02d4513802b144a1cf44f08753062a234c35a800309d2273464a8c7a862b1afc4f083c7144a289c0158d9f1f0a0e244e68315068a27ca20ec0b50c2e194c00d83ed03ee37343a343139c1227ca141c3c7144a0cfc19e89f3136e27341d9820b044502d605a89f284233f4c226867b04220c4c141441188c60ae614a892908ed065e23188d911a22a6c5cc8ec3171a1a1c37c8110823b0f1c68c8a2482034b7427540b5816a0f1c5128101139a1884491811d0d7e1c6415c8a270056065c2cd8411122234bc5b78751144628846cf830911a6003426d87a901760bd429491da882302d42f5841109ee28a2208c0b5023a0ae4513802b0dea0f1c68d8a2485731c6438d86eb16c62bfc2ec81cd081619140dcc2bd036613c400841978056047435f83c70f82289208eca03078e289405a86f50202273408e8cdb136e3034602411d837204745138a21032e1e141d19075059e02d415e841104720fcc20e917c832f04044e683c7144a166c2e982b91422065c4db4411816a06e408e8a27090a288408089cd038e0fdc31187850822288a242c101090910461e38a251246166c2e98d4b142209cc21e875511a62d2c57984f9184e18a211cc7ef20e906e608e8be5144d06061678410823b00ac1e38a250eaa342405ac2390372060405a8a270c42280c08e8101139a02d4513823907ea234c00189e10372149414d8267059e147a292c2390372149469744a58f464bac67641b9816a))))) (q (q (q (ReplayFast.packedGroup 6 0x178c24f8a81000a004c35f861709e607d427a88ed112201e44fa40af807e02cc355858d007a0bac02c801b1bb200b42d386bf0e86004c6e4818702fe02bc02c832d0a823442057c05908b213b427187a5050600146c68d7703e902662888d26807b016400d8dd9016600b413380df12b623fc5c586b3015e0e0406e809904da15142a48feb097e00f4020803f021e311c0788129212a185a094c4f3036a257a04cc03f0ac6169c2d1805900363764059802d0026256c06e8211015e037c04c80bf12ae12bc62380050252158c07e825f135904a62b185a70b46051c00940998ac6169c2d1805900363764059802d0026256c06e8211015e02640798107036206343d2812914c2051e0bb85a1029a273a094c0050a22156c1a4897710ee21ec16e8329063e0f5454d87f1186a051c4f740dd803602bc1c0838900b2376406f895b016600b400982610b36353480c85a701ba04a405f80f307861e9400281f70ee505de00285a70b46004c00d8a61029a243c0f58875048d05361698348825302cc13380dd12be016400d8dd9005a09846a680af0702406406f895b12ae00f429f84af188e03c430b81b481e30164200876481bb016400d8dd9016600b41308d4d015e0e040c48065203223fc35980df12b6020c06e8957095e311c30b80f081bb037c12280be815f02cc02c801b1bb223fc359895b005a099c130814d02a6019400880af2032130406e40af80b2006c6ec88ff01be256c05780b304c20534032826702a60044359802d0a8615342b184bf01bb010427987d70c2d00b61338261005a4164817801109d23d64255837d167102ce00d8dd900b202cc06e8743214e0baa06ec95b02b20e1a059c01b1bb2016405980dd12b602bc1c340dd81ba02cc00d8dd901be1d0c17282eb0d7a10842a28567153a3aa42ff40dd8166006c02c8f3b0252019406e82930dc20dfc1c185a70bca0b947548e01020903766ec829b0d6e3f4c81f90410e86194405784ae816703740598129899212ec35c40b38036037479d80b281bb006c6ec80df00b215343b4858681670194411801b00ca376406f87430c9621c4059849f0bc902ce2c3854c8037163400d837b00b20de44ad80b301be0564057814d0356095469786b901ba127464a84bb0a99037686a84e9155902ce02c801b06f2256c1bd8ac90ca6146c30c806109d604a402c8ac901660f7c28d8005003618641bc83e302fa05dc05e85070ca6256c1bd813b153e0fb423e84e1050637842c0884711ea424a059c01b06f60164564851b06f2256c32981ab04aa2f541f68ba721a9006e02c81b901660374564826916e2006c45b8bd907c600fc087401b81ba2dc400d83a11a5d006e06e8b7114ea1afc1c482690ca6006c0dc83c9033e0abc881871107da2e9a157c5a70b460704002419f81ba06e413486530036067c86a812917a90a1e13480530945037601f80dd0166046e2d38021138d037605981b900260f2402c8e0907c60f7c2d38005023603741c4904107e61f1424687650ac6185c26780f10b42313208dc3e300b2256c328849706ee1c2435e40dd87be06e41ee83e301be016417587e5070a098435486b30d5e037405f811b020d091606f81070ace2f0c10840dd81ba019407884e5048a406430b424580b2132c2a083fb0c2d03c627f90b481670164172895b01e20e748b68b710166255a078c1b9002603c42d38059079209143a0850701be0a1c5b883891fa60e9c27d86f520da09540d283e7000a1e3447b88f519562c54423827d09462e9423e84b70506168c2bd85a124010a0e2b1864084fb18cc2d3424580b20b944ad8ac92366255c05f81af048a095413e836d1c2109f615f86b9204a3f4a12ac5e108dd091635982bf1fa612ec25c854c8373016428d8ac9048a146c1f186ef0932171c8178599208209840dc83850e8638fa122c02d00120f2486a83ef08de09145f6849f005a0b0a122c009000a0eac2d3859b0b7e40bc950836707121dcc4718ae90b461e3a095c12b0cc1084606f85670de10826279801083ef23a45ce892c83eb35bc4fa41e990fe24920eec54509aa153206ac0d5060d065e1f489e882e300145224139890611fc13e4135841a3fe2097c6d30c961ad47a2908c825b1a3440c412399e62a4208ec62b0cda495a080c255024503860729126817b047406f40b58f060e2484740978f060a6c1308d4c81231e7c5558a7c80571c1c36a877d06561e7c81f83ad0e762aac6e4401d85b20bba009c9f3078e289404b89cd0026289c048802b07920f7c514833d0ea623445748931003a288a015c013144e00ac04880b5025e0e8c157886f1b7a02f455183fe80cf0e8c1ef80670f421e7c6088c150e3635c2048c02b078e289404b89cd13c20b542c591da808b024483f402b80262c6c5134013812e273420180b5012e273450f8923008a28a41fa88d311b2234458a8a9b15d2368c620801314423c7c6cd871e802702d450f8045145200ac2fd80e114220fd44688ae91882025c4e688d3162a368c49192cf058204b43c683c90d1a004c51180c71da20832009c0130c961b4c657844b089a0bac080814d09ad04b605a86f50dee288c32586d3059e1a3408cc6b51e8a1cba015c0b5008a0fd44688ae9140628a450f8c41012e27344698b151b46236c4488a65169a00ac491885f1c72) (q (ReplayFast.packedGroup 6 0x18920a3c1070132002400989f50a22013492f89ce809b1c1c630873b07be37645898207009a05e46974107813200240098147020e278a0a3c0f10012004c0a3891313d6279428885ed0e9e234c5a191db162a419469082d315c2052636585b0828f00240838012824f027c382410785b6177204cc0050e0e002400980f3020e02644fd89db05b604944f7410781e60f240838b97024d0496288812519c9049e00280090026049c4fd81398a2204a44ee8e03160104a62318258824f002400989db13de0b6c288812588c6225c22b411f800a41444fd411b800a19544f44107800a03cc38380f10106183c5ac8501020e18fc322811b03a215bc7f880610a9a406c767840c82371c1c307879d0e7e1cec0798d1f16b2072c08f81271abe34bc6e4804d092e02fa083c70701e6183c68f879d0e76208c39f8fbb0a02133407880090026406408d81830c8e041c35a86bf000a06240c3859b0ade449c002810f21f640743aa88d316962e54169855c820f0014280860f01e6347c7dd87070f3a1cec4119019023605f439f8189070a2dc40c387870cce166c5ac808301e2002400984970d5602fc398872b020e08cc605810b024a282c50c8a3716162752092c00521f61d544698b4b15e62e544f887151179046e38380090bce12ec6e4410f800a282c08d8a1881e700140798b5f0a021c1c1798799059e2cbc69786d9039a24443238219203206642b740f381e237f438382f30e7a1cec0f98009002647d404c8ced0bd62f3c30782c718be102c19c810f0d7a1ad46e482650d7e014c1d88e6d02f603cc21580ef0eaa234c5a5865b1472279400189d081df001450580ef13a903ce002833900121e1c2a6866708d610a405f80f31dee282c5218a1914d2046e4b98a36821f1c1c67691f5179e317c19c82c70816183c2f580991bfa0bcc39e80090f0e325408d8d2f00a60ec4736854d021d046e19c82c70c2217ac00487872336443c230862f0a8a043e1a88667021e1d544688b99149d043e0028243148503c6087864b0e0e1b4c35a8009211a140464a80f1200200441f3812481e3043c38386d301e2192c35a800901321a34369864b0cee220c65741138b4227d2087c64b0e0e1b4c35a8f450da647c2082c0050012004c28883111486376c2bd40f18da61a9206ec42b10d102de17585da809b1adc02686b4813306a4035408787be0e8416784a523ce2a0203ac0051486431c53d855880b7001449989e9147a050c09f8138800b1634002403f88c6026200bc60b015d001601f85a700b6001403a80b7002e0fa42d189c7010e317202dc07513de118c02d89c6817b002400940b3861e29fa057c2710b3e15fa043c00311e9016e00480130a2202dc00b83e9007e169c03f8003129901662fc8cea804323dc1528c4a802f178c00b80591b6e008200bc0170bc6016c04389f10226271a043c0170bc6016c0438cad1395021e2f1805b00b20ee407a401780b236dc4e3814f13ea005c4fc8917007e169c2d1835b00261a8c28889ef18fe32d44398b15108e41942be86c702c6147203cc1ed11ad00f609381d2805f1614129402d805e089a00dcce31361005e00b803f0b4e016c07a803f0b4e016c4f880178756005c2d1802d0a3602f400d80df04ba358c09d8389062a141c01e86f500b21e84002878b11ea2c54423827d010e160200bc01b005a037c12e851b1ac605ec00b81a3050e0c54923402d807a01645648079005a054c311402d80f2006c02c895b0ca20df405786bb084200b479d8ea6805b01e402c895b06fa194405786bb08421244564802d05ca02cc0ee83ab0bc902ce03c805912b60df432880af0d76108417285630a9603c454e40af9a5e00f403c81490c4501e602c8ac9007a006c059895b05ca01e435383830526014c057844b04361c2c38d8717044a0d643b140af8a9a15140c284d480f3016400d803d0166256c56480af020a01e42a5854d0756158c06e4079888e01e403240dd80b200b44ad803d0a7a179424880dc820b0164564801b007a02cc0168013015e256c17282d1153a03c42d187070dea00142888e1c805b00b453740f180b2380405bc1050bc502be02c801b007a02cc3288ac9015e06140c380e302fe0e0c1df80b704ce1ac4087854101e2046c00880590d3e1d8208dc4f109ce1902087c059003600f4059895b01bb0e94277846a815f016400d803d016602bc21086b11e761532057c03d0e0e016400d803d0166194406e8567016e158c56486bb005a004c4ad837123b21bd400286171bc2043c3c1818b0b4e06dc31181bf0f1602bc47d410f8a7a060c1d281b509de257a06ec0591592006c01e80b30ca21aec016805f0a9240640c180dd01e31c1c30b81b50c450376009803d01e61c1c37a8963000902ce1758cb90fc901e63a182eb0842463201ec0b3007a0df41b882eb0e86016400d8dd9005a099c13080df00f21ad45298491092e01944af89430ac6159c05b8a810c2e06d40c1817f0a9901e606e807908d5037605986ab0d7e163401e837d06e20bac02c801b1bb200b4130832d088e019401f85a701ba14f468840dd8026016468885630a82168c0c581b703ea23b4057c89116aa27d203cc0af0b1a00f417582e50166098400d8dd901be01e420f854d1a9a046a03cc0b30d56163401e837d06e2016400d8dd9005a) (ReplayFast.packedGroup 6 0x116c0b883cd017a14440558de901d904162b2809101fa1504226844b028e04140bd809908c60b4c7a18511017a04d2082c565012214f433882cf01fa36ac39687351a5a18c431e840b081e060c1f182bd067205c40cb8011246e06ac415890303a100e6057844d008a1afc01c810502e2059c59784c5026e0044338870f0e59059e16682c7203201943bc81cd0c8504de59784c50306004409b840b0f4618d48cd41058f0e041409ac1990d1a0b3c263804702be0aec12041058f0e1134338866d059e131c121815f057a2dea01cc045015e00e422682130292416c04c9041032e000c47a814d017a097c13e81710a9207542f5863f116a14047548d2d03a100e635f803902e204143bc870f098d041622682130292416c04c9041032e000c4398147020a19a4048410599d234dc280828f030604dc3d14039889a084c0a4905b013241040cb800311ea00e2057c0450d7e3ae40c34045861a05c402280af06aa08cc05e403f836200fc0a3404583620c340b880bd0a220c340b8814f015e01340228149029a1b1c3648355017a058c0a485a102a62eb440188e311162054422877318fe04142be8167090204d2119c16301e2167428581b11cae2ebc7d1888f1a4e371c231846704650d960d8848a856f1a3439a815f0e5a0af415b838306fe05443a18be904850c361aa830d029a0d9407841c58512064c42e81c486cb06c4715430d815e01340a7830d06ca065c0028149006e02641b3c0031e690d961868149029e02bc026835502c6053400281b11a86025447a8b1511ee32ac0a980991b46387c1a98d670b790d6647b8cab171a051a14fc64f1a7500be14f802e85bb19342258674823b1a3410b8b91023a19f2152c2dd05490d560a7819f05a602640578d4300990ca62f88356815f1afc32b8187015e065c6b8814e854b0a940324225857e300c03c4219810201e411240af836202ba09ec77d0ef60a9457f40af8d7e053432b8187043202bc1948171000a04f455f814e827b075447a8907106623dc65583cf1dbe23f436286c302a602641a7850503f60e346ab8363027a093c340844f028d0d3e12881ff043e1f6a194c35b033d02be32b8329030d005e42388ab015e15e42bb8016815f211c41983690d3209440574349833e3c1a19ac1d31c86004a199ce4f1a5a492c187432f829a00146c38094802f1a842bd82510a2e005a10cc657030e0864194c0f1061b2c6c0a742198362058c05e859d192e051a052c0a5138d03fe37c8ade818b16942858354814b02943a78098814b08644e780bd11a22e6449080ff19c6144413a88d3108e2bcc487800913a6029468e89d71636019c4e589c51ca216741868ead1c820312052c9cf121e029210cc09904320ca4196ccdb04b50cae78b80108433026410c825b065108661f087791f3a073c280864504320662194c9c9013202f4288875511a22e641948cdb1a0626b2194c0bd01320f7c18fce5119c9029646980a50d8e41920c2c351081e0614099400185ae0002086c5f502190c5602f8e7a803315cc00c43138ae61282188c5730c2d004e2cb8012861f164c009415982b2004a183c49500250bce2e3801285cf172c00942dd8b9e004a162c5890025052e0a5801282a30544009415782ae004a161c5c900250abe2478012854b1734009429b8c1a004a145c60900250a1e2e28012850b170c00942838b82004a13ec5bf002509c624c801284db126c00942658926004a03ec07d0025097e28d801284b3195c268400180021bfa12ac721029104de5f2813684a73e6c21a42478ed631ca122c743077500ae015815284871a3416242338952110a112caef0ee9086e0138684804b009433942118e9e0522033cfbb00cd07e6956814683ef0dbc02641f3a55603c20f6d13302e107ae5c4815283bb2b8c0a941d38b22004a0e8c5950025072e2cc8012800b001486c41bf800a07e20dcc00521f506c60028310835300141b541a3800a105a0cfc00508f1064e002841280db0014036418b800a11420c4c00503250176002805c830f00145f74183800a3b920bfc00511a905ee002913e82f3001489d4177800a45e20b1c005145d054e0028932829f00144fd414d800a28f20a4c0051485051e0028a0a824f00142b84107800a15ba078c0051431026600289d4812300144df4087800a1d2a026c005146d00ae0138c71123d002e232812721b50026002800b01321c1c004801301e227ec521851100561afc6978087000a376c23c8d5c8057001400580f10012004c2888099062200ac23c889710e62fe4505402b800a002c07889fb0012004c288809906221c1c5218ddb18c2013439d89d50d6a0b4c23e8803108a15ea005c70700561b54705877d00160ed40488afe8017382c00586d500561c1c0048189077a0a2c142832f203e19445f1903080171b540158707171e1df47d5800b0123024425d900a81e303c40048693028e05344fb89fd0d46041c00289170012004c3c38d4905a6261c3e08751072e0e5436588d311b223440fd8227112e2a6c53288bb0ada087c6b3868709ba36743824107828e053404c80f113ee041c004801306b627f4351891700fe05220a6c147020e0d6c078800900260f7c02691f50bd605344eb890f13a216840a4c74f11a62d0c58a90651a4205243b9414d801226ac0094135826a))) (q (q (ReplayFast.packedGroup 6 0xf8c72889c50e9e42fc46988d110662ba46ab83631d4a1e3459f819b05420d32010c1d103720ce435f82cf0152008419e89d700b6273c600931880b7008419e80a513b206e40e880a913ae243c02d81f70d7e042c3a788d311a208bc5a58b1515d21dbc3b88fc31862166c2da81f304be196c215805f1a5e06fc686827b178218da02fc0e30a99014e1ea83d7087d008602981b903a202a40a482cf0d7e0ce401080090dae34bc0f681c903de0a3c1494021828606e40e880a902920ce402d82cf03ee06fc010840707124912010c05b037e014c0b181430372074405481490132054c0fb86bf079206c402f85a1017a07b401081c111320bec330405f80a6058c0dc81d10152052404c82d30d7e1dbc0dd88e3017a2ba45ae81ec80a7050c0dc81d10152052404c82d30672016c16781cf19b64c64099805300be07cc045806d02120f141f18baf0b4a069a084c1d1067206e402d81f701320b4c16780a919b64c64099805f03e6014c0e78149028e0e840cb800310e604243228723151d04262f590e681170b3c98c80530266336c0e78f030c86192403281b30a021c8c0c28997047e0424815405f839e15940458d3700ca06cc02f41438672074402d81b9059e10ac02e8143039e4c642b281330116014c70d8064828707440dc80a90292026416986bf02c6050c14c80bc828707b40dc81d102c602a40a481470d7e050c1c4877111d2238c4768b9d15d222440d88b5d07920c94426855f036e11b20a1c1b903a20b3c0a381ef1a5e0cbc0b140a9859e050c5b1405b8da602a402d833d014a3dd2054c6d3037e02a40f9805b067e0cf412d81b906721ba45b781c90322273c1968565203214ac02f4191814a276437289d716de058435f82ba815302a402d833d014a276419c81b904b60f241e789c501ab2dbc0e483a1081102a602d833d04b606e419c80a513b21afc16786e513ae1e345d588f50b5e2c544e7877107124c6202dc05b0cae06e419c809905a60cec048819103da0b3c3728b6f0dce1b4c0a481c9051e06fc0b0809102a61afc16483e3032e000c1c78c09228623bc47a81c111d2066c1258251049e2cfc40d829505821f8c4028801040a14d405480d48593072416786bf080a336c149c389036207020a5c14b061d064637281b900b6060c19c82cf0dce1a5a099c2c905264c6a02fc56500be038c8318bf70265050e1db81ee80b71afc0dc8339059e1a343728b6f0dce1b4c0b081bf00b6050c0c8809902c60cec2a78090832306e4167833904b60cf42a789ce828707b40dc82cf0286096c19e89d7037207240f6808501060ce417e88f5162a1dbc3b88c310b360e240f98191080a0fc4832815085fb2d745e083c9138a410420242bb921e3f943a788d311b2234446d8b1511562a6c5748891018e1dc434e8b071b3609dc21f4143867202640a482d3067602440e4829902860a3e1e483cf080a41040cb41438c4206c43c781c111ea0e2417e838f162a29e40cb876f01e205442cd819080b7133435f8339017a0294386833d0d2e1ccc0a9814907920f7c0a384f50a02065c0b185a11ade23bc8a188eb04a2092c127805b028605041608193085a0832120c0af00fa08e613882338516074a117c8d115d217c42d0838a84272bfc1db83a316c608bc28190cd20e62f4c11c41d184b6026419d809083570f8c1c0418782b20c3a0bdc5fd21cd0416170863a815f0a0c143806481571b6c0a340398156053c0448d4300710116141828719de041201cc14f008a02ac05780890d7e00e4141828720820194166868d020b36ac39a83e3084500e604c82d3015e02f40b8814f008a02ac002803901e204141e4817b030e02442848b26830f073c0d381ab00220a6c0c386450a0641020d5c147039e0b1c2878f0300da401a0d3c501051619120bdc0af017a05c408283d707aa02640a78045015602245f28149029a054c35f8389072e0d4c14a84cd02f5061e0ab829b07021d14187417b82f602c4008417b817a0b1c15b4105815e026405e8171000a00e407880bd02e214241698eea8113053c05780ab008a1afc0c38285011102be05580af02923eec02240af815e05c4002803901e205c43f0814681631a3416781c716ca2a12057c0ab008a00e404986bf015e0b4c04c8b9300d502be07885a50a162eb4433814f01e20f7c66d803701222ffc04c40ab807203c402286bf032e067c0a780ab030e052405780bd0a162eb440b82cf006e2cbc04c81830162336c04840af815e065c0b883cf029a067c87b40af8072142407840ab829e011435f84530ef900e60a780af008a1afc01c80ab020a018403185030ba22cec31f84cb18d6097c2748312820b02ac35f80af007201140828b03051e226c66a4105820a06640484105828e04140b340ab8d7e02bc01c8147008a159404880ab02ce0604082416788c6305c43980371c0e026209bc4631e85041628387370a2202f413e854d018204140d38098820b0cec0828817103e29945a38a8d19f20f240db8b1c820b0c140fe81348157159404880ab0a2202f409e817102920604820905b032e02641e780031d3d02ae0c085650122084c820905b0292065c04c800310e6340a01cc0af028e01140a986bf089a084c0a480390aca024407e81050712410482d8197033e0264001833b104a21cc91b8a8d0cca) (ReplayFast.packedGroup 6 0x142c53140978a120dca020c29b0021007603e8186802f053c11089f513de005c05e904903721d5a00bc221209227fc00e89f503721d4c4688ae9002e17c46d84017803a276c4ff9049138e06e43a988d115d2234c5a682d5002e0b0c372868d0f060e2418081fd18720f3c62b401d93de088400b86e513ea27fc82481b90e9e2344574801d03be2c441fc86f5079227e404b812d207d0076110801713ea1d3c4688ae911b22a6c37289ff2092271c48b81b90586097c020878313f2315c81f8c41187e359462982a303421134159845d016a006e16b801c802f053c4fb801b0012412411081b90036029481e8e510ea2234c5a58b4d2066236454d89db112e02f472088ab106623744fa891713f20d3c5838beb0712038c2f786f90d361b0c00b40e38a320c6c1e540bf83fe1f4a020c2c30daa1e0c117903e8037053c00d825f209206e410289c6803727fc00d90490082053c0dc875311a22ba42fe8db0808302fc02089fe817f0b0c7054041829e088400d82c303e6049c82481b90ea6234457480410a9a3b3c4a781d28083412411081b9058607cc2a080e316c636c41618275241e0b5405a401b875627fc0a7804105863534139859b0442412400d810b03722b6c4928f0b0f120a9c3a988db1122271c4fc89ef13ea02fc0f586fd038638ec31382c102d6083205fc1b915b6249478587890ea6236c44889c713de08cc0f589f5038638ec313816d03790106110904903ee1b543c1903f075a053c117831103721d4c4688b99008228cc63f8a0e808306e43a988d115d208bc4928f0b07921bd46ec81d905d606d42a4854d024e3b3c25f858704ce0dd402080bf09e60caa0dacdd901b206d20ecc65109221ad20dac12703b23aa454e8efd0a8a06d476784bf0b0e099c0208208845f0994009805380a6055c31141f7829e27fc11781f70a9a10ac82481b90ea6234c5a589c713ee197c32d86bf0f060e2411982f90bb907de82481b9018208f407181f7071208ca11ec221209208bc00dc1b9003508be82481b90ea62344117854d1d9e074c2f591ae845f088411781f70712412406081b904671d4c4698b4d1902271a117c15103f215342a280e3024d08860a790490ba63c043bd90531a560d7c010875311a608842838896844327dc35f854d08561ea2109c6f515b648a2102c2d319c9080e1718320803727d43a98c8d003507ce12f81f30a9107e60098e4f061d07de5b1878283e7097c19a83330a8907c6183823280ff185403f90be83df1d3c0a741ed800a2e320f4c1a116ed077e2f88d1a83a30d240cb41c997ca051c02686f70d2600e458d8e7d01e106fe0e683fd1fa106ee14180af20b60b3436c81df081d06de023823c835b0ba4826807a83371d0c32986510969027e7b583350639026e3a2904d01bd018613286ba80b7004c0e981ad19a1014e0a881911abe0562010c19b017a07b402d80210dea051c04f81b100a5008602d8147013e06c40cd80bd03da0084002805388c635645ce8cab036e157a010c09f033602f402d81b9011e05240a381b102c607b404c815300420744085833908c6018434681f7013606ec44788e911ee348478f805316b906ee5ce8cab08bd027e02d81b90672074423881cf033602f466d8213029202640d99041032e000c450887310a6051c31081ed0216118c343809f064e337415c86070abd06de193868883670a0c84c81a707c5066e02d809905a606e40e88021030607b42fe80ee83070b3c01f8b2f0306336a0c8c26d0ca21ad20adc3d50e06088420d409b9f86295c61d4063843e1f72030c2cf0e5e023c0a482cf01323d142a8806100c613fc0ad819706ce1bd404d415b859e0f8c04d815b0c45026e35c8dc903e2192c04d823e830b084c66d414387ee43341f88785181e41ca099c261231a0f8c1628f8c822f09c41f1406d84e20c545d2824080b70cf405289d900b63dd43a788d911a22a6c57481850d05016e19e80a513b2016c1c4833903a206e41679319139e042c03681f70d1a1d3c46c88d1178a2ba46208d9b259e0a543e18043195e07e42158ace80db1a4c19e80a513b2016c1c4833903a206e41679319139e243c010813303e61d3c03688d311b2234446d89d715e62c540068a9b15d222442d78c311a0e31046cd86cd052a07ec1c9811682670cf405289d900b60e2419c81d103720b3c98c89cf121e042c58d874f13ae234c46c88d111b62d0c58a800d15362ba44488d071b3604cc0a1418586461e320a1c76f061216d413d843e8267273c085876d04ea0ac2084c6b510460994032405b826607dc084805b067a243c05289d903a206e40fc87011636275c0a189cf039e159419683c908c642fc0f485eb04fa190a0a1c74f11a623644688b1515362ba43b887731b361b342da871e82671a3401081090dea3f640dc4109821206e43a788d115d20cf405289d90f1a0f241964109867a1d3c4688ae9014a276462589ce81172ba41768d4f0581016e0f9833d004207440dc8339059e016c98c89cf00da080c4eb406d859e4c644e780a513b2224c207859b036e36ec09e861d1389016e19e80a513b206e402d806d13ae0e8c4e283cf04ea42fa036c1f3067a016c10189ce80bf1e2c234862480b707cc19e890f014a27640e881b9065a073c1e4821313ae33f43b8886d0ee6166c25985b9034e)) (q (ReplayFast.packedGroup 6 0x149c074825f04fa271c001823513b627e40ab8053061e004c2f5828b04da1e3c00882eb01a503a63a888d115d2236454d847311a62d2c58a821b14ca04f44e340438392013c16780f300862764074825f04fa283c3aa88d311b2000c54d89ed171a055c02986f503d103a6074804381e60b3c0e48621009e1d444698b4b172a089412f827d028a000c0f98042828b1d4446988d115d2236454d84731a0e2f1400686211392118c6a3817b052a218427e84750862051409442258ea2234c5a58b150436234457488d9153611cc5328221027b354c09e42218ea223445cc82aa84371b343b8827b0cb908263a888d115d2236454d88d303ee0e4c22a41f7962a3b4c239871f079e2b120f9c15700a6188c0f4c30f00263c34145826514a1061e2888c9c81e707240498621009e149c3e0875111a623644688b4b162a2a6c5748b99172a1974746877104f602ec07989d9046a2902079c47301e6061a0e4c01713ae005c52380170ea2234457488d9153611cc6838bc50c424a44506868102f60ae45cc8a65216e375202ec6230e561cb4280805c8087010c4ee40f38a22225c16c80f28387234c00189da836709b435e41a585ea16f444b418591b622444688ae911a62c546b785a10d7e017a05bc0b70021052e14d814a82fb17c469040e382ea1974746827b09a501761638010809f038c078804d028e05f402780e302e203c402e8099002e05240b185af030a14242134185802e05240b185af03623222071c0e313e2005c50d89cb0e9e234c00180f513bd038e01080e28307005c4fe409791a2005c04b8a4681c7038c62d4097a18e025a071c04f05a6273c3a9801713ae029408689d8809f013c02680f10132051c02e82d302fa0084071417d802e052405e80090a16169401c8af881c7005c3108153029205c428480e3204602745d68ee71762214c45085b7112a1b340648cdd157207fc0be40d1872a0804410409d872e16e40688af6809f013c4e58a150306287400480210139060e00b8621123e272c50d8043140105f602881fb10ca0b2c27e843108ba11d2021c74f11b22a6c4688ae91a0e11cc4698b151e3e2f14231925f0e6e05ec38f829508ee033c3e18341008505ee3038bc7217d03ce78e8d07162a3c7c0068003108e17f46a9892503f61c7c2ba82cb08323a6a05fc5130a2a02fa067c397130e05cc74a40bf80a207ec42782cb088202fa027c04f004202f421280a48057169401580a8809f033c02780f31475014e0a88d2f00a503ce50389f7002e28e43a788d301e626ec4688b9902f6000c4f281cf19b606640d9904081e71d3c4688b9901fa49f2027c0cf009e1d3c4698b4b172a03cc01084f8809f005c3108937141a17a43a78c6511a623640ff820116962bcc0718bc50e6e11ec282804f0f862184314890102ea2a84021414388e604f666f871e81e71d3c4698b151e3e2d2c6708e3103f614148ed82d9043620a43e940cf93a2033c4ec40a981521d3a067c01713ae243c98f874f173e234c46c88d115e62c5454d8ae917324b1c610871f0d9a0d7418440b58ea623445cc8ae918420f92054c1e511a5027600b8a1b01263e1441a89de811f0e840f9408b935e019e07e892c805f0f8c00881c70811005e00b802f17ca005c01786e50d1a3e8416781c8805f02a45f38017015200bc010809d0a22022c04780671636394452a804d0072051c55b80f0811f008407481708117005c0478b1b01e6022c05a409d8042005c054802f017a3eec4ec8b1b0cce0272054c0a91caa005a054c13d0a22005c01080a90286019c067414381520084017813d01d3144464f89d8815300bc09e8511002e05c40d8809900ce0b4c08d80a9030502760b88def13d900be0178fbb005e2f9c0c2408b81d2005a017c02f0f0e005c0a18021027a06941ad8b1b01ea022c09e851102f9022e2fe859d0ea6070c56d88d311a2217c04e87f5011506963c38143030b0084017831f027905f63c38143139e0b4c0108a55005d050e00b82cf07660d145c082371cfe36ec0d28b630285033e7288a54805f0134067802e81d3073c0c28198805f03c42848017011e053401c86f701d206c40e88d7102fa02a401740cf9636005a017c0990042024407e82d301e2033c28488970e723f840dc88730f7e07a41e78de91b520c0c13b802e83931b942a884c11e01015e285805681d3005c0e4814c816b276450e80e9016a270a09ec017027a1bb45b182a517ad07ce1f1840a83bf112c76441338c9604cc138831483b342f470c41bd8a1616741544017802e053a0dcc7ff0d3905ae579809d1d0608c200bc16b037a029405e8017037210944f841bd829e05ac004817d02d602f40de850b0e4905f682583a905ca2c3c5b1916302fa0892018c59d0be2142c46988d111b6070c579884715d2224401885310af6217c3008415045500c62d68030813b142c579809c837b005c4f8416b82d627fa0dac8d3112e236454d88d10172241c68e8560813b211c299809d1dfd05ae0b581ef002e27c404b88d08343163c92e416b8bea05ac4fa41879eea3c2a0b5c14f02d62f9c01087531f7627fc30a88d115d224941428e0a82d706847dd8017030e05ac50e41a197ce00820c3cfbb0c2a05b6882875282d732644f6415782ae0a6c187412d8bfa3862071cb4b15e6225c5368ab8816b) (ReplayFast.packedGroup 6 0x236c44888d117322ba458a86930da600c402c8185002a2d7202cc0530b5e1dcc02f83890bd62dc403e801a80a3014c12e86b70d6a04240c8826704e20e8405b401b80a6072c136827105d606aa005c00700161d4c00d8051139604340a2405185aa01a462d81168037277c08680748017273c079806913c5001e00380010132053c0b1817102a6052400d835b0362007c0a68039000a025447a8b151da2002c4068050803f021c02c400b9b46031c005401b859e1a340b18149032e000c47a80951896053437a801a800f000400389d9139e35a437a812f1fc9001e00389ff000e060c3a988d115d2234c00380010006007c043808d00b31a34369807305ba0baa00fd1bf003e1bd4097404f839235940b2401fa57646fa003c0010d1a0b3c00389d9139e35a437a8fe50037192c00d4007859e00043468007019607243a988d911a22f145748d650f16059437a86d3195e1cbc21584f50186089423a401b8da60462003c2cf00021a3400d8087003e113422582eb00e6022402c800716de097c02740738d1a1b4c5c5829f01bd007e3a988d10002006c167868d195e0224003919d00e6097c1e48127003e09142a282f300b102263a988d114ca236454d81eb14662904507846302520b4c58380ff0d0e1454289821f0cb2044419083371aa101ce1a8868d195e1d4c468808700360b3c003919d04be0f2403b80d505ba016406c82f30a99013e0a8804e80b30b3c3468550809f0b9c0fc401f8ea6234c5a68b15000219d433c86bf03fa1dbc2cd81a301822dca003c753000e1e4c3fe401b8d1a01a448989ed13ba006c657842b241e029a00dc2d31226278c4f689e713ba4aec3a78d1b00b2033c17f88d311a217ec58a8ae9003e002e76881fa800300040a7800100360024044814d001602f4026809902a60524310804f0a4e0b3c0a384db046a21cc45080ff160e01cc4748d530ee21dbc1c485a9263607ec04880fb052901ce000801b01320b4c79b80bc803701cc00d4085810a1c2428f4073800205c4039800b009e149c000809902a618840268149029a08d445081ed028d01ce00081710002013c005804d01321a4c03980d1032e03bc13e803281a30524068815305aa000c1c78c09114223d441088e911c64c1468381ff11322004418865b0a2614540a3843b05de204430191fc80e701cc077c5fd000203ba039c001009a052404c804f001609f401981970006228447a8d07260a214c36586cd0d7e188429382cf028e2e3423186f50d0e1cc427a80730dc62d82039c1490132065c1c782d502a6134c6c98169102e20c45d68e4502f2144c28a81e307a6064a005c00102c6052400580bd0b420264031c0090072061a005c00b003700040a7400b800206c40b88163009a013c04c814902a6149c00d835b00c6002c0a68005012a2acc47a825f162a01ca005c15b11c62ba43c790930792037c00585a1030f1444821415b8ede35bc2cd803280c700e403188e315d21e3c84983c901be061c005406382921b2c36686c106b6054c6d181fb101a0b4c0ad8257044e23dc47a88010b7a07fc03142279882353c14a401b813205240cb801b0dee0d9a00fc01f1b2a0a5200bc01704a9089600b92908423005c12c4205802e2b52100c01722e907ce00b88c283d3005c34b41c9802e431a0d2c0172251065600b82108313005c8d44185802e24320bdc017126d059600b8a3e8293005c0a44145802e275a0a1c0171381045e00b8a1a81e7005c51840cb802e291a061c017141902fe00b8a3880eb005c4f540739566136c7e18c231b46166c135820d102601442f585f90bf6074c160847d0fda2abc1518ca7115901466b2904f11ea3c9c6b5401b802e02640a48153032e0b54001838f114223d42398d071b320acc03982c10fce204c00d80510ee2062441088e911c63be440088311c8a05944c54051871e0b5436680431b4616d4471823b0f6e20c40b28f728037005c0a48099032e0e3c0a9801b00861dc40c4882111d2030c100889904a5010e36684a680370e3c16a85b5019608ea000c00100360c2c67280bc803700044fb8001003628ec3a888d117322924503401b803600044e8804f002e09f451c8a3b0ea2234c46c800315362794869803384be014c00581170025006e00089f7002e00045158a3914762744495804f217a1d4c6b488d311a2435c37b8b15108e000c57489e50f1e424c1e480df00161444019400b827a014c8208f8d07020984175806504da0b9c00940078be20612000c0d3002e010c02780750ea2234c5a58b15172a086c02880f31466368c0a181fb0002184c32e877103fe0692000c26b117e07ec113875111a22e6446c8a9b11a62d342938693001602fc2de80070001002e44b8ad70016006a0a1c6cb0b661f02079c75111a62d2c5ca80f2827b0bcc36b822e81e71d4446c8a9b11a22ba44698b4b162a086c53282d3019e050a028c07500861d444698b4b172a236c44888d115d2236454d8b4313b211cc00689cf16962c5410d82751a42121c028819502f63fa203ac0170086275c00b8a470ea2236454d88d115d2341c2398b9914ca234c49b80750a2614546a780ed01d323cc6a34075912e3c7416c8017148e24dc03a8c210a75010e02180d3814a081405e40438392013c021875111a62d2c5ca89ff0ea2234457488d30c42)))) (q (q (ReplayFast.packedGroup 6 0x79c29d83610d021e242ac402193b6003e007807501960b6c3a888d311a2263c44b400f8002003c51d89e503b20b3c00a89bb00764c6c82d812d1c320a0c28185eb02fd003e011800f127627b416d875118b6234c4688a1d16962c54419889714ca086c28385150a22144c074821f0b7a0bbc40288111fbe197468686bf01261b2c02281fb07121dcc0b491fc801f003c3a888d311b223445a58af3162a20cc54d8ae9172a086c683847300aa43b401089de801f000400780510ea2234c4688b4b17322e54104803b01150146011875311a22d0c5748f0b124a1e2497f81dd0b420d5a007c00f04be09f43a888d311b223445a58b1510662a6c5748b95043611cc0288055803a1c7c1c980550ee501460009231135e44245cc8a6513ba0a44576846308b61e2405c8658801f000412f834500a21d4c4688ae914be234c58a8ed311b22a6c12f808703ba1bdc0078007145901a6000825f05e6099419a82290631018e0008093068a0b3c14b81bb1792017202fc02310da10cc29c405d8d7e040c04940598ea2234c5a58b15043623443e087710cb60e4c05d843703f62df4082400f8d261d444698b4b172a23445328ae910662c540078a2b16da31046cc82db1c5a38841e782c1043e3a943fa880f0201003e000852700b20e241c9819b0e8e0b443a888d3162a3b4c4688a6515d2236454d800f090d01663a888d3162a3b4c4688ae911b22a6c41989870ee212cc00384d300ab05a46ab405193b6244c4f689e313ca1d4446988d911a22d0c5a58b1515362ba410d84731b361c7c0b085b5130e01bc1c48d2f02fa011600083450336011439f8af1091209947b5404580020d140cd82cf0e8e186c174852304da3dac11181b680631684194402385e20002010d2c70169007e6b78c19142500460ab82390021007630383d30f1d00060108000801707dc1c98ba2800f2c5476c8d99090d00060008007029d000e2d08a128003000c0528001000e007405e8511001602440b3814680171a34005401d817a05240b185a100c5002e1678cdb06a2153c5af400781a6000e00e814f003a05c404c81530292000c1ad800b000217f4288800701e216940a3846321ce01544398877085e211c54d857b08fa1b6c624814d02d6192c369818d0c461ad2003c003000e0004058801e803b002c00e89ff009e27ba00ec0030016001c000802313b202c4065875511a62bcc00f8a1d0b4a007442b4023801608840018007004602c400040238016014400180230006001c000801f8302007c1679041008a17540e6850f006101160c08b6f00ca085409a4031859e1a340c08011006214046d68910804703d42d2850b0ea62fcc46980230cdd00c65b7868d0486192c0af40038062065c0058099028e05240018873149205c2018c00b006227644cd89c8806300c402280518186013e3de8a48808b01a4019c99b13b900c602780ca803b06048208198802b1d4c4688a65246d002e0058031029d002e00a80070002002c00e89c68017002c018929513e100c60008007002a007600e864b0da6014c03683e300a20974311807d02ae0a0c09980ae803b0604346803120820a1c5b78044802b00540658171009e276200ac00b002a05240a9809901e2065c16a800310e6228447a814f028e1424231839b013a00740a68039000a2d140dc8bad053a092c43386d10872083200ec0010da602640a4800311ea0f3c3c686f5098d00560058007002a0004019875511b2234454d8ae9003a0172019c6210ea6234c46c88d115e62c544198bc515362ba45cc8033121e272c4e2931f13924b1c5b68bbb08c62e7c6108d0104de0b0414480b518921fe44328391014613f46cf847504f210bc101836880671d4c4698003252a277a00ec6d30d1a3f6437a81890f19002e005814f001627fc0058007000200cc3a988d115d2016413e825f010e46b403b85eb12e20c3c0ef801c80bb030c0d28b8c80b309f412f81570c961b4c311808703221f92019c00b002b1d4c4e381c30305002e0038001006600540cb8149013205c4001882511ea09f4005814d03aa48dc2f588b5012100560008007002a032c112875511b22a6c629800b02c9013e03489ec806709f40198030802b001c13e800100161d4c4698031002a27b400189d8802b2344574801522de2712018c2cf0302410415b8b6f039a069c047401591a623640018a9b13ba4aec5c6400b8d1a060413e825f0c96002c0a5824280171b4c02e4007800e002c0b8814f01e2058c0a48099000200540188039000a3332018c2cf02c605240a9868d0c961b4c169803103620d94717878b07921bd40284031806223dc47a886b1c520792018c5f10b5e1e2c02f86f5018a223200ac163029216bc04c80010d1a065c0bb82d5071e000c5b088e911d608ec47a81fd115e03246cc8c41170a053400283f9126239741e881c48017001c0008657001628740658a33127607cc4ec8e990ea627b446988d111b627fc5798b15115626745328891040a1dcc13f838905ee00545208353112e20fc42c85051bd6143410f8331127e06741ec80710df6093200ac6930e9a12b425886250a6217ac283850b0035002e00589f5000e002c4f88183021a1d4a005c007001603d400a9295139d0056003875311a22ba400580f5059e00043468015021a013a00ac75311a6) (q (ReplayFast.packedGroup 6 0x41c4000407f804616c203ecfd3000101de6eb800080eb186c00040739a860002038cb81000101b6073800080d72984000406180460d0a024c317000100de172800080630e9c000402b873a000200fc217000100561a280008017002c0c18001002a0024003801f006202f4085834b0002001c172874f0056234c50a92c3142d00c6000806b0e7a0b94072923120c614bc0988f8f172e1e5c596401f8016060c00a8009017a024c00f80150012024c000800705ca3004070402d810e00b200ac001000e0b9400b8014805b000402b807d19ad005e000834b042e035c0184011815e0004172805300ae004200ac0150016060a00ac017002a042c01b8001000e0b94024800b13e1005600b802d0006002c085801513e100b6000834b0016001c1728f510712044c85940178016060c00b8001000e016c04982e50092188400588070e9e234c5a58b15161201bc03089f70b6e201c0ba865b16fa1e4421b827b005a476a030cb0901c6285202dc00105ca41540298057015e004603e8013002209940904017801601844ff805b000e0d6c3a788d316962c5400b405b800e014402bc00100a6015a028c0010e9e2344574800700a60b9403e8051057e300c59e83c916820fbc3c681cb035e1bd402d406180020d2c00382e504c63d441c48fd3027a024c403405b8d6609b4355805b0211015e1348b710ca63f4c36b806080a300043a788d3162a001c1c48fd32166091c36b859b045d002e000800b000e0b941ce88cc808f2bcc58a805e801700040039255068e0e7423880f5001e002c04b874e80170004003839d068e11c4007925502161d3c4698b43162a2bcc5a5800706b6005c0058acd0152014450e40178046024c0378247161242e494b8175043630ec31b400f80020b3c1ce8b1307be479a005c001000e0e740298a6116e22b441e4807d217e17ac00d4007800e003c08f8001002e083c0038339042e035c007800b017a1a345c88183156a293435f8c3308560e2402385a50eee23a44358ec6808f003c4f84017801e060c0058009002e000400781830126011c07282630aca418c2a4854b0502166c21583890eee23a444c896e808f003c0c1800b017a07d402388e8802f003c00b40378b4a00562858af5004e02a2007c001006e002c003800f22aa02f4020801500da1694285800901262be419f89b2801f000400a800b017a0024007803700e201d405f8117018603cc16d805680e3002c05e8093003f007c3a74015800200dc00580070672002400a804122aa024c00082cf100e0c24031838903fa1d1439f8237036e254c7fe40638002201c6508308802b002c05e801500ea01c4061401580160024049803b017a1d3c4698b151ade005201dc03b0001016e06d800080a3079400e8a128017001c005861500a21f54000818313fe047c0248263041e03942b282e92462418c2a5859b050210ac1c488a5199627e49228f4c80a301fc4ff4047968607ba00bc0511795002e003800b002e010619f8142802f000400580cb00ea0624020803b0402005a020c0cb039242fa019c28b0081002e0008007006e011c02d8c1f22aa00cc3a788d311b223445a58b1515362ba45ca800a80b7011c02d8cdb0792018c4f68a0f00e30b6c09240638bfa42fa02ec00120b623c45c090cd057a0ab2023c00100b600dc038805d000e307c1678339008e1d3c14b88d311b22d2c58a8a9b0ee20e245c08237038e43341f88997057a06dc0df81fd0cba434a02ec001059e011c14b806305360172038c001006e0b3c02d8007067200ec66d847107920e2482d82830a0605fc2f5829b00ba07044f68a0f0cce47ba036c33f1369016e000803700b61d3c46988d916962c5454d806d141e2e544f68a331476118c76c82db0d0e476c10d8c3b043e12f2036c74f11a22ba446c8a9b178a042c03692ff140a48046838d4f09be104202dc00700b60cfc4d7406d91a22ba462088db1122234c4198b151696042c5ca806d1db22db46cc83c1024610fc16d818e80db001c90789dd217e0c946a8405b8e9e307c46988d911a22a6c574805b067e26e202dc33f1b322c5476c890b1376310420e405980020ba41368743059e37140d986b5056a1b5c0f4405587921e3c056405181262d2c4f789f717fa27c2001c5a50005008600082e904da00841d8805a806b000403e820b1631007e58b801e8063422c00040158a220b7a003c007027202f2007c001059e0d140e78cdb006a11c2003c00f13fe003c30a8031000e005400089db13e20b6c28590f7170e27e200ac001001e001c4ed820f002a26c2018c00f13fe003c30a816d010e00c4007800704260004369864b03221ad4174874700fa45041164031801e27fc000800f0062097c13e9231000e1d4c4688ae9170e18549148931257600544de4031801e27fc0078615000e1d444688ae912621e3437a812f13f10086000826d013d00760118030801f001c006c0370001001e0078183001e27fc00789f7001e1d4446988d911a22d2c58a8a9b15d22e5410d800713b600742438ed713e1001e000800f0ea2234457488d9153611cc68388d316962c5410d8b9511b62d1c006883300420824003825f00b21b0400e82c1090e203c1c989870b3605cc0b4816f13ea48c44d8811501ee014439b855523fa0da40f1868680a32e64419889705c2) (ReplayFast.packedGroup 5 0x6c08b8011001201043aa88d11732059405e850b02f630940da40118002060c000801102ca032c0d2801b017e002c020875511a623645a58a9b0d06087400a82cf036e07f41084011800e000401580cb0016050c01980170021009e013802b002a00ba008c03700a603e400840338002006c08b80970329006e0008183000e00ac00d802387be028a00dc01b0002032c00580c30082013a00dc0010036060a00cc02b04be09f400c809f014605640f883e28037001c0158001003602f406581a504be002c01b8015013e009402482f300f60abc0e985eb0082346a00dc00b0002050c00480cb00ca005e0208751002e234200cc037180600cc18740179732019a000c001002e006c0058023023e02f43aa88d311a22d2c58a809300de006436f40238012005a00dc007001600dc0158015012a03ac02440178046024c00d80010016047c88087c111a62d2c5798b150ee227dc4f8817516fa012c10d8309002e476a011c01b000200d401189f0806b001c00d800100b6015c02889fe8037000400380f50036024c003835b0e9e201c4698b4b162a22ac5ca806f0b7216dc023401b800e000407a874f11a22ba45cc801b00471d3c4698b150b4a008c3b7401b800e002c00a802b006a014c00d806b0bd60152023c08f043609dc51d8a3521ae1a72017c071059e00bc0e68d2f0109009e1ed82670139008e28585a5000e0d6c3a790b315ea234c13f80270962011a00cc5ab0b52197410d802303c23d5a000c001011a149c005811f22021f0446988d116962c545ca877102ea27dc746821b0cba008c0ed81e101be2eb400c86210a22038a00cc00b023e27dc00581270135000600380370056005404c8077014202bc0418001017a02541ef8019013a020403c400180160054003802b000200dc0468025014202bc04180a70e9e23445cc80631376019c51d40a7800e00dc17982af03a617ac3a7806311a228ec8d08a348107001c01b80250056005405080af088e000403b865112b612442148087017a025400c808308d5026e3e087510b36234c06e8544811b024c004800b011a026c08f408d811a1d444688b990136002c4ff80671361026e0498007013e02640508087014d0236049806584be001c005803700b6023409e805300fa0094032838100da0b9c0eb401783c2008a005c007006e005c005400181360002058c11d000102be0d68000815b3d8400040a78166000201ec03d000102961468000814708dc00040a1840e000204fc155000102761cf80008133028400040959626000203dc07b0001009624480008047008c012408f804618da046d0550001022e92a80008113))) (q (q (ReplayFast.packedGroup 4 0x21c13e825f00ea0054005874300b2008436b805c8027001c0008003009a05c40b18011002603c42d785bb0056005c0298daf00d5005e0008003006e053401c800500de24c447583c9115e0dfc124869c80270004008825f0a4e00ac01b804d02e2005404f8099004a01240fe82f3027a0294057814d0072001410c803d005a2c742f583c907c61e3c3f684cd11ee2264451812a8023000c0038001033e065c0b1804d02e206c45e08fa3031623dc47a8515104e2c547e18ed31db207ec13582cb105e087c7168f2301fa0182005c001002a097c0cb804d004a0bcc13286d700260114034813b071222544188d56800f00040a940038292000600d81830036002c0038011023e007c05e8001006e1d544698af3000602b4060853913e1000e005801b003e001c08f875511a62c541c4807d0062000c281810700523c92001c011017a000c85940118022006c0c140118022000400b800b023d00b617982af03a5004600d802d002227fc017875080230044016402f91a22ba446c8a9b11a6245c4fc8c57187e11cc1eb81a0805b006c4f8801f8002001c00f868d016205745b7806d0111006e000801780e6001a008c007000200b4005875111b62d1c61a88d3162a2bcc003835b0b4a142c43680a90f823b1c06684b100fd000600580010286) (ReplayFast.packedGroup 3 0x4fc0a082c1028e010c55b4011800200140b885fd0a22002c01d811a8017000c0038001000a01340b8816300220d6c01b802b001603c40de886711c630c47e186cd00bd002e0008003000e058c045809119c62e7400e4005800205c4009800b002a000402d8005007203c40268e7d028d0056000819f001603c4009862102e2395c28488f70352225c42888731142005404880fd1e86118c0a3401580021424085814708c60e6c6838d4f0571002e00980190002004c01d8171032e067c005814d000a00541ac81d4802b0004003809101fa05c43028607028e07b409b88a90a26145441680ed1e45002e000801302e2)) (q (ReplayFast.packedGroup 2 0x2401c80bd000e03c42d2810e800f001c01d8001000a024407e80bd0a22051c09b819f0056008a003c001000a02f4007819f007d0016000814f001a00040a780050016001c0008171004e053400080aa800f0004002801101e205c42fe80010006001c285804d033e200444085a5032e074477f87010e06) (ReplayFast.packedGroup 0 0x1029e00340018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h27 h32 h43 h44 h49 h51 h52 h56 h58 h59 h61 h64 h84 h91 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3483,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z863,(R Z4102 u100 100),Z863,Z863⟩,Z1625,Z2396⟩,⟨⟨(R u71 Z311 71),Z3737,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1866,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3897,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R Z1291 u58 58),(R u120 Z2045 120),(R u51 Z2823 51)⟩,⟨⟨(R u70 Z673 70),Z3987,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1477 u125 125),(R Z2302 u61 61),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3570,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4133,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u65 Z1673 65),Z2435⟩,⟨⟨(R u1 Z377 1),Z3786,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R Z1904 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z563,Z3918,Z563,Z563⟩,(R u27 Z1325 27),(R u121 Z2107 121),(R u120 Z2895 120)⟩,⟨⟨(R u7 Z706 7),Z4009,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1510,Z2332,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1000 84),Z4161,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1715,Z2483⟩,⟨⟨Z421,Z3830,Z421,Z421⟩,Z1191,(R u70 Z1946 70),Z2758⟩,⟨⟨Z596,Z3941,Z596,Z596⟩,Z1391,Z2158,(R u121 Z2942 121)⟩,⟨⟨Z769,Z4030,Z769,Z769⟩,Z1530,Z2357,Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3689,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1039,(R u51 Z1752 51),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,(R u57 Z1234 57),(R u71 Z1988 71),Z2787⟩,⟨⟨Z633,Z3963,Z633,Z633⟩,Z1449,(R (R u43 Z2196 43) u59 59),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u1 Z800 1),Z4081,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1569,Z2377,Z3408⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3491,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z872 84),(R Z4108 u100 100),(R u84 Z872 84),(R u84 Z872 84)⟩,(R Z1636 u128 128),Z2410⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,(R u70 Z1095 70),(R Z1876 u5 5),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3902,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R Z1295 u58 58),(R u57 (R u43 Z2067 43) 57),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z679 70),(R Z3991 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2311,Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3577,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z982 84),Z4139,(R u84 Z982 84),(R u84 Z982 84)⟩,Z1687,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z386 1),Z3792,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1132,(R u6 Z1918 6),Z2733⟩,⟨⟨Z567,Z3924,Z567,Z567⟩,(R u27 Z1333 27),Z2122,(R u120 Z2904 120)⟩,⟨⟨(R u71 Z723 71),Z4013,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2337,Z3318⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3629,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1725,(R Z2487 u128 128)⟩,⟨⟨Z431,Z3839,Z431,Z431⟩,(R u84 Z1200 84),(R u70 Z1951 70),Z2762⟩,⟨⟨Z609,Z3947,Z609,Z609⟩,Z1414,(R Z2166 u122 122),(R u121 Z3026 121)⟩,⟨⟨Z777,(R Z4051 u100 100),Z777,Z777⟩,Z1534,Z2361,Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3708,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1048,(R (R (R Z1796 u100 100) u107 107) u115 115),Z2571⟩,⟨⟨Z468,Z3876,Z468,Z468⟩,(R u121 Z1252 121),(R u71 Z1999 71),(R u120 Z2792 120)⟩,⟨⟨(R u6 Z642 6),Z3969,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),Z2268,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R Z814 u49 49),Z4087,(R Z814 u49 49),(R Z814 u49 49)⟩,(R Z1581 u91 91),Z2381,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z4114,Z880,Z880⟩,Z1640,Z2418⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),Z1884,(R u120 (R u84 Z2691 84) 120)⟩,⟨⟨Z532,Z3908,Z532,Z532⟩,Z1307,(R u57 (R u43 Z2076 43) 57),Z2846⟩,⟨⟨(R u7 Z691 7),Z3997,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,(R Z2323 u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R u84 Z989 84),Z4145,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1696,Z2466⟩,⟨⟨(R u65 Z402 65),Z3810,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1146 71),(R u6 Z1924 6),Z2742⟩,⟨⟨Z575,Z3930,Z575,Z575⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2138 u44 44) u58 58),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u71 Z730 71),(R Z4019 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1519,Z2342,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3652,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1022,(R Z1742 u100 100),(R u121 Z2531 121)⟩,⟨⟨Z440,Z3858,Z440,Z440⟩,Z1216,(R u7 Z1967 7),(R Z2777 u56 56)⟩,⟨⟨Z616,(R Z3953 u32 32),Z616,Z616⟩,(R u84 Z1418 84),(R u43 Z2181 43),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z786,Z4056,Z786,Z786⟩,Z1549,Z2366,Z3378⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3716,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1056 u69 69),Z1806,Z2583⟩,⟨⟨Z473,Z3880,Z473,Z473⟩,Z1269,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u6 Z650 6),Z3975,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,(R (R Z2274 u100 100) u107 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4091 u32 32),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1586 u91 91),Z2385,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z889,Z4120,Z889,Z889⟩,(R u1 Z1653 1),(R Z2430 u107 107)⟩,⟨⟨Z368,Z3778,Z368,Z368⟩,(R u7 Z1116 7),Z1892,Z2710⟩,⟨⟨(R Z552 u44 44),(R Z3914 u32 32),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1319 u122 122),(R u57 Z2083 57),(R u120 Z2888 120)⟩,⟨⟨(R u7 Z700 7),Z4001,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1502 u32 32),(R Z2328 u125 125),Z3256⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3598,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z995 84),Z4151,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1704,Z2474⟩,⟨⟨(R u65 Z409 65),Z3817,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1153 71),(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z579,Z3936,Z579,Z579⟩,Z1375,Z2144,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z746,Z4024,Z746,Z746⟩,Z1525,Z2348,Z3333⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3661,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1032,Z1746,Z2560⟩,⟨⟨Z451,Z3862,Z451,Z451⟩,(R u57 Z1226 57),(R u7 Z1974 7),(R u120 Z2783 120)⟩,⟨⟨Z625,Z3957,Z625,Z625⟩,(R Z1424 u91 91),(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z791,Z4062,Z791,Z791⟩,(R Z1558 u32 32),Z2371,Z3385⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1067 6),(R (R Z1824 u44 44) u52 52),(R Z2591 u122 122)⟩,⟨⟨(R u27 Z480 27),Z3884,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1277,Z2022,(R u51 Z2818 51)⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1466,Z2294,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z837 65),(R Z4097 u32 32),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1618,Z2390,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3486,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z866 u20 20),(R Z4104 u100 100),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1627,Z2398⟩,⟨⟨(R u71 Z312 71),Z3739,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),Z1869,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59)⟩,⟨⟨Z501,Z3898,Z501,Z501⟩,(R Z1292 u58 58),(R u120 Z2051 120),(R u51 Z2824 51)⟩,⟨⟨(R u70 Z674 70),Z3988,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),Z2304,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3572,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z925 84),Z4135,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u65 Z1676 65),Z2437⟩,⟨⟨(R u1 Z379 1),Z3787,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1905,Z2727⟩,⟨⟨Z564,Z3921,Z564,Z564⟩,(R u27 Z1327 27),(R u121 Z2109 121),(R u120 Z2897 120)⟩,⟨⟨(R u71 Z714 71),Z4010,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1511,Z2333,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3620,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1001 84),Z4165,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1716,(R Z2484 u128 128)⟩,⟨⟨Z424,Z3833,Z424,Z424⟩,(R u120 Z1193 120),(R u70 Z1947 70),Z2759⟩,⟨⟨Z599,Z3942,Z599,Z599⟩,(R (R Z1401 u20 20) u32 32),Z2161,(R u121 Z2943 121)⟩,⟨⟨Z771,Z4031,Z771,Z771⟩,Z1531,Z2358,Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3690,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,(R u51 (R u43 Z1754 43) 51),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z460,Z3873,Z460,Z460⟩,(R u57 Z1235 57),(R u71 Z1991 71),Z2788⟩,⟨⟨(R u6 Z635 6),Z3964,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1450 u61 61),Z2261,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u1 Z804 1),Z4082,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1570,Z2378,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z873 84),(R Z4110 u100 100),(R u84 Z873 84),(R u84 Z873 84)⟩,(R Z1637 u128 128),Z2411⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3758,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1097 70),Z1880,(R u120 Z2684 120)⟩,⟨⟨Z527,Z3903,Z527,Z527⟩,Z1298,(R u57 Z2070 57),(R u120 Z2836 120)⟩,⟨⟨Z682,(R Z3992 u100 100),Z682,Z682⟩,Z1486,Z2313,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3578,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z986 84),Z4140,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1693,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z391,Z3803,Z391,Z391⟩,(R u71 Z1139 71),(R u6 Z1920 6),Z2736⟩,⟨⟨Z568,Z3925,Z568,Z568⟩,(R u27 Z1334 27),Z2124,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4014,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2339,Z3319⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3632,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,Z1727,(R u121 Z2519 121)⟩,⟨⟨Z433,Z3840,Z433,Z433⟩,(R u120 (R u84 Z1202 84) 120),Z1952,Z2770⟩,⟨⟨Z610,Z3948,Z610,Z610⟩,(R u84 Z1415 84),(R Z2167 u122 122),(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,(R u27 Z1545 27),Z2362,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3710,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),(R (R (R Z1797 u100 100) u107 107) u115 115),Z2573⟩,⟨⟨Z469,Z3877,Z469,Z469⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R u120 Z2793 120)⟩,⟨⟨(R u6 Z644 6),Z3970,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1454 u61 61),(R (R Z2270 u100 100) u107 107),Z3158⟩,⟨⟨(R u65 Z821 65),Z4088,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1582 u91 91),Z2382,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z882 84),Z4115,(R u84 Z882 84),(R u84 Z882 84)⟩,(R u1 Z1644 1),Z2422⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),Z1886,Z2700⟩,⟨⟨Z538,Z3911,Z538,Z538⟩,Z1312,(R u57 (R u43 Z2078 43) 57),Z2847⟩,⟨⟨(R u7 Z694 7),Z3998,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,(R Z2325 u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3591,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z990 84),Z4146,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1698,Z2468⟩,⟨⟨(R u65 Z403 65),Z3811,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1148 71),(R u6 Z1925 6),Z2745⟩,⟨⟨Z576,Z3933,Z576,Z576⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2140 u44 44) u58 58),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u71 Z732 71),(R Z4020 u100 100),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1520,Z2343,Z3327⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3653,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1025 u5 5),(R Z1743 u100 100),(R u121 Z2532 121)⟩,⟨⟨Z442,Z3859,Z442,Z442⟩,(R u57 (R u27 Z1220 27) 57),(R u7 Z1968 7),(R u120 Z2780 120)⟩,⟨⟨Z618,(R Z3954 u32 32),Z618,Z618⟩,(R u84 Z1419 84),(R u43 Z2183 43),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z787,Z4058,Z787,Z787⟩,Z1550,Z2367,Z3380⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,Z1812,Z2586⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,Z1272,Z2005,Z2804⟩,⟨⟨(R u6 Z651 6),Z3976,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1460,Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),(R Z4093 u32 32),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1614,(R u43 Z2387 43),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3566,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z4121,Z896,Z896⟩,(R u1 Z1655 1),(R Z2431 u107 107)⟩,⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),Z1895,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z553 u44 44),(R Z3915 u100 100),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1320 u122 122),(R u121 Z2096 121),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z701 7),Z4002,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1505 u32 32),Z2329,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z4152,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1705,Z2476⟩,⟨⟨(R u65 Z411 65),Z3818,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1155 71),(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨Z580,Z3937,Z580,Z580⟩,(R u27 Z1378 27),Z2150,(R u121 Z2936 121)⟩,⟨⟨Z752,Z4025,Z752,Z752⟩,Z1526,Z2351,Z3335⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3663,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1034,(R u43 Z1748 43),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z453,Z3863,Z453,Z453⟩,(R u57 (R u27 Z1229 27) 57),(R u7 Z1976 7),Z2784⟩,⟨⟨(R Z627 u69 69),Z3958,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3086⟩,⟨⟨Z792,(R Z4077 u32 32),Z792,Z792⟩,Z1562,Z2372,Z3386⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1074 6),(R (R Z1825 u44 44) u52 52),(R Z2592 u122 122)⟩,⟨⟨(R u43 Z481 43),Z3885,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1280,(R Z2034 u56 56),(R u51 Z2819 51)⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R Z2297 u61 61),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z840,(R Z4099 u32 32),Z840,Z840⟩,Z1619,Z2392,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z868 u20 20),(R Z4105 u100 100),(R Z868 u20 20),(R Z868 u20 20)⟩,Z1634,(R u43 Z2399 43)⟩,⟨⟨(R u71 Z313 71),Z3746,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),(R Z1874 u5 5),(R (R u51 (R Z2617 u49 49) 51) u52 52)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3900,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R Z1293 u58 58),(R Z2059 u100 100),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z676 70),(R Z3989 u32 32),(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2306,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3574,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4137,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1684 65),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z382 1),Z3789,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),(R u6 Z1912 6),Z2729⟩,⟨⟨Z565,Z3922,Z565,Z565⟩,(R u27 Z1328 27),(R Z2112 u107 107),(R u120 Z2898 120)⟩,⟨⟨(R u71 Z720 71),Z4011,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2335,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3621,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z4166,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1718,(R Z2485 u128 128)⟩,⟨⟨Z425,Z3835,Z425,Z425⟩,(R u120 (R u84 Z1196 84) 120),(R u70 Z1949 70),Z2760⟩,⟨⟨(R Z601 u5 5),Z3943,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u84 Z1412 84),(R Z2164 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1532,Z2359,Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3696,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1043,(R u51 (R u43 Z1760 43) 51),Z2568⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,(R u121 Z1249 121),(R u71 Z1993 71),(R u120 Z2790 120)⟩,⟨⟨(R u6 Z638 6),Z3965,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1451 u61 61),Z2262,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u1 Z806 1),Z4083,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,Z2379,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z875 84),(R Z4111 u100 100),(R u84 Z875 84),(R u84 Z875 84)⟩,(R Z1638 u128 128),Z2412⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3759,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1099 70),Z1881,(R u120 (R u84 Z2686 84) 120)⟩,⟨⟨Z528,Z3904,Z528,Z528⟩,Z1301,(R u57 Z2072 57),(R u120 Z2840 120)⟩,⟨⟨Z686,Z3993,Z686,Z686⟩,Z1487,Z2317,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3579,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z987 84),Z4142,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1694,Z2462⟩,⟨⟨(R u65 Z396 65),Z3805,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1142 71),(R u6 Z1921 6),Z2738⟩,⟨⟨Z569,Z3926,Z569,Z569⟩,(R u27 Z1336 27),Z2126,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u71 Z727 71),Z4016,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2340,Z3320⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3633,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1017,Z1736,(R u121 Z2522 121)⟩,⟨⟨Z434,Z3841,Z434,Z434⟩,(R u120 Z1204 120),Z1958,Z2771⟩,⟨⟨Z612,Z3951,Z612,Z612⟩,(R u84 Z1416 84),(R Z2168 u122 122),Z3052⟩,⟨⟨Z781,Z4054,Z781,Z781⟩,(R u27 Z1546 27),Z2363,Z3375⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3712,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1053 u69 69),Z1800,Z2577⟩,⟨⟨Z471,Z3878,Z471,Z471⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R u120 Z2794 120)⟩,⟨⟨(R u6 Z647 6),Z3973,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R (R Z2271 u100 100) u107 107),Z3178⟩,⟨⟨(R u65 Z824 65),Z4089,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1583 u91 91),(R u43 Z2383 43),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z884 84),Z4116,(R u84 Z884 84),(R u84 Z884 84)⟩,(R u1 Z1647 1),Z2424⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,Z1889,Z2703⟩,⟨⟨(R Z550 u44 44),Z3912,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1317 u122 122),(R u57 (R u43 Z2080 43) 57),(R Z2858 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3999,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,(R Z2326 u125 125),Z3254⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3593,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z992 84),Z4148,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1699,Z2470⟩,⟨⟨(R u65 Z405 65),Z3813,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1926,(R Z2747 u125 125)⟩,⟨⟨Z577,Z3934,Z577,Z577⟩,(R (R u27 Z1346 27) u59 59),(R (R Z2141 u44 44) u58 58),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z735,Z4021,Z735,Z735⟩,Z1522,Z2345,Z3328⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3656,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1027 u5 5),Z1744,(R Z2537 u115 115)⟩,⟨⟨Z443,Z3860,Z443,Z443⟩,(R u57 Z1223 57),(R u7 Z1971 7),(R u120 Z2781 120)⟩,⟨⟨Z619,(R Z3955 u100 100),Z619,Z619⟩,Z1420,(R u43 Z2185 43),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z789,Z4060,Z789,Z789⟩,(R u27 Z1552 27),Z2368,Z3382⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1063 6),(R (R Z1820 u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨(R u27 Z477 27),Z3882,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1274,Z2011,Z2806⟩,⟨⟨(R u6 Z653 6),Z3977,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,Z2280,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z834 65),(R Z4094 u32 32),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1615,(R u43 Z2388 43),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z4122,Z898,Z898⟩,(R Z1661 u49 49),(R Z2433 u107 107)⟩,⟨⟨(R u1 Z373 1),Z3783,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),(R Z1900 u69 69),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z556,(R Z3916 u100 100),Z556,Z556⟩,(R Z1321 u122 122),(R u121 Z2098 121),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z703 7),Z4005,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1508,Z2330,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3603,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z4159,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1707,Z2479⟩,⟨⟨(R u65 Z412 65),Z3823,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1156 71),(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨Z583,Z3938,Z583,Z583⟩,(R u27 Z1379 27),Z2154,(R u121 Z2937 121)⟩,⟨⟨(R Z760 u32 32),Z4027,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1528,Z2353,Z3337⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3670,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1035,(R u51 Z1749 51),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z454,Z3864,Z454,Z454⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1977 7),Z2785⟩,⟨⟨(R Z628 u69 69),Z3961,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1430,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3088⟩,⟨⟨(R u1 Z795 1),(R Z4078 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,Z2374,Z3388⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3733,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1076 6),Z1852,(R Z2593 u122 122)⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3886,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,Z1281,(R Z2035 u56 56),Z2820⟩,⟨⟨(R u70 Z668 70),Z3983,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1471,(R Z2299 u61 61),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z845,(R Z4100 u32 32),Z845,Z845⟩,Z1621,(R u43 Z2394 43),Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z871 u20 20),(R Z4106 u100 100),(R Z871 u20 20),(R Z871 u20 20)⟩,(R Z1635 u128 128),(R u43 Z2401 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3749,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1093 70),(R Z1875 u5 5),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3901,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,(R Z1294 u58 58),Z2064,(R u120 Z2834 120)⟩,⟨⟨(R u70 Z677 70),(R Z3990 u32 32),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1480 u125 125),Z2307,Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3575,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u84 Z981 84),Z4138,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z383 1),Z3791,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),(R u6 Z1915 6),Z2730⟩,⟨⟨Z566,Z3923,Z566,Z566⟩,(R u27 Z1330 27),Z2117,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z721 71),Z4012,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2336,Z3317⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3623,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1003 84),Z4167,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1724,(R Z2486 u128 128)⟩,⟨⟨Z428,Z3837,Z428,Z428⟩,(R u120 Z1198 120),(R u70 Z1950 70),Z2761⟩,⟨⟨(R Z602 u5 5),Z3944,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1413,Z2165,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z775,(R Z4050 u32 32),Z775,Z775⟩,Z1533,Z2360,Z3353⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3707,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1045,(R u51 (R u43 Z1763 43) 51),Z2570⟩,⟨⟨Z466,Z3875,Z466,Z466⟩,(R u121 Z1251 121),(R u71 Z1994 71),(R u120 Z2791 120)⟩,⟨⟨(R u6 Z641 6),Z3966,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1452 u61 61),Z2265,(R Z3102 u122 122)⟩,⟨⟨(R u1 Z809 1),Z4085,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,Z2380,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,(R Z4112 u100 100),Z878,Z878⟩,(R Z1639 u128 128),Z2416⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3760,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),Z1883,(R u84 Z2688 84)⟩,⟨⟨Z529,Z3907,Z529,Z529⟩,Z1303,(R u57 Z2074 57),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z688 7),Z3994,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2320,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3586,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z988 84),Z4144,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1695,Z2463⟩,⟨⟨(R u65 Z399 65),Z3806,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1144 71),(R u6 Z1923 6),Z2739⟩,⟨⟨Z574,Z3929,Z574,Z574⟩,(R u27 Z1339 27),Z2135,(R u120 Z2908 120)⟩,⟨⟨(R u71 Z729 71),Z4018,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2341,Z3321⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3641,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1019,(R Z1741 u100 100),(R u121 Z2523 121)⟩,⟨⟨Z437,Z3854,Z437,Z437⟩,(R u120 (R u84 Z1207 84) 120),(R u7 Z1965 7),(R Z2776 u56 56)⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,Z1417,(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z784,Z4055,Z784,Z784⟩,(R u27 Z1547 27),Z2365,Z3376⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3713,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1054 u69 69),Z1803,Z2579⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,(R Z1263 u91 91),(R u71 Z2003 71),Z2796⟩,⟨⟨(R u6 Z648 6),Z3974,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R (R Z2273 u100 100) u107 107),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),(R (R Z4090 u32 32) u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1585 u91 91),Z2384,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z886 84),Z4118,(R u84 Z886 84),(R u84 Z886 84)⟩,(R u1 Z1649 1),(R Z2429 u107 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,Z1890,Z2704⟩,⟨⟨(R Z551 u44 44),(R Z3913 u32 32),(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1318 u122 122),(R u57 Z2081 57),(R u120 Z2886 120)⟩,⟨⟨(R u7 Z697 7),Z4000,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,(R Z2327 u125 125),Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3596,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z993 84),Z4150,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1701,Z2472⟩,⟨⟨(R u65 Z408 65),Z3816,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1152 71),(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨Z578,Z3935,Z578,Z578⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2143 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z739,Z4023,Z739,Z739⟩,Z1523,Z2346,Z3331⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3658,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1028 u5 5),(R Z1745 u100 100),Z2541⟩,⟨⟨Z450,Z3861,Z450,Z450⟩,(R u57 Z1225 57),(R u7 Z1973 7),(R u120 Z2782 120)⟩,⟨⟨Z622,(R Z3956 u100 100),Z622,Z622⟩,(R u84 Z1421 84),(R u43 Z2188 43),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z790,Z4061,Z790,Z790⟩,(R u27 Z1553 27),Z2369,Z3384⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1065 6),(R (R Z1823 u44 44) u52 52),(R Z2589 u122 122)⟩,⟨⟨(R u43 Z478 43),Z3883,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1275,Z2016,(R u51 Z2817 51)⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1465,Z2283,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z835 65),(R Z4095 u32 32),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1616,(R u43 Z2389 43),Z3445⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u51 (R u27 Z913 27) 51),Z4132,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u65 Z1670 65),(R Z2434 u107 107)⟩,⟨⟨(R u1 Z376 1),Z3784,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1124 7),(R Z1901 u69 69),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z560,Z3917,Z560,Z560⟩,(R u27 Z1323 27),(R u121 Z2100 121),(R u120 Z2892 120)⟩,⟨⟨(R u7 Z704 7),Z4006,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1509,Z2331,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3606,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4160,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1710,(R Z2482 u128 128)⟩,⟨⟨Z417,Z3824,Z417,Z417⟩,Z1158,(R u70 Z1944 70),Z2753⟩,⟨⟨Z590,Z3940,Z590,Z590⟩,(R u27 Z1385 27),Z2156,(R u121 Z2938 121)⟩,⟨⟨Z768,Z4029,Z768,Z768⟩,Z1529,Z2356,Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3675,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1037,(R u43 Z1751 43),(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z457,Z3866,Z457,Z457⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1978 7),Z2786⟩,⟨⟨(R Z630 u69 69),Z3962,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1434,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3098⟩,⟨⟨(R u1 Z798 1),Z4079,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,Z2376,Z3390⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3735,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1077 6),Z1860,(R u51 Z2613 51)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3896,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,Z1286,(R u120 Z2040 120),Z2821⟩,⟨⟨(R u70 Z670 70),Z3984,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1476 u125 125),(R Z2300 u61 61),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z854,(R Z4101 u32 32),Z854,Z854⟩,Z1624,(R u43 Z2395 43),Z3479⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
