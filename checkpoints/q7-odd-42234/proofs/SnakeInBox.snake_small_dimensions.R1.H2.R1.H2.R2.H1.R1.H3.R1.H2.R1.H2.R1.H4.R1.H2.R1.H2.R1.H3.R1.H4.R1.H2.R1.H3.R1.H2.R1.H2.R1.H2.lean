import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2464787 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (lf 11437512784544570728470) (lf 5839167571) (lf 8389533805)) (node (node (lf 46732801187861) (lf 12886007872) (lf 46732801187861) (lf 46732801187861)) (lf 1423205656265465884) (lf 136903762043081) (lf 2040037)) (node (node (lf 837756402579759250) (lf 12483625000) (lf 837756402579759250) (lf 837756402579759250)) (lf 13356277955) (lf 69825498701911) (lf 8523849841)) (node (node (lf 1035927981531652230) (lf 117661166649416) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 8560226109437932765320) (lf 1612353544764842054) (lf 3473717))) (node (node (node (lf 1188972293469110281) (lf 3408249) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 35737953558569) (lf 121510330671253) (lf 1080994217999302828)) (node (node (lf 47832447000599) (lf 12080021521) (lf 47832447000599) (lf 47832447000599)) (lf 9298010295745849426076) (lf 9150593986187708924056) (lf 8523800631)) (node (node (lf 14832345237) (lf 109963242962996) (lf 14832345237) (lf 14832345237)) (lf 117111747322053) (lf 123710025162911) (lf 8121098305)) (node (node (lf 8560118009301034123428) (lf 138552693194836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5167996997) (lf 57731273498665) (lf 3227973))) (node (node (node (lf 1679517) (lf 3408255) (lf 1679517) (lf 1679517)) (lf 101717107974313) (lf 122060287959190) (lf 140203773452495)) (node (node (lf 7896026205551422750854) (lf 15033171985) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015911309487) (lf 68725718605909) (lf 136904768684216)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (lf 127007083520195) (lf 123710025212121) (lf 3260681)) (node (node (lf 16040452263) (lf 139652607492186) (lf 16040452263) (lf 16040452263)) (lf 5436465223) (lf 108807751488355205487820872) (lf 3473749))) (node (node (node (lf 139273) (lf 14362386518) (lf 139273) (lf 139273)) (lf 136902151184553) (lf 66526963769429) (lf 132507191877809)) (node (node (lf 101715631349897) (lf 100065759117336) (lf 101715631349897) (lf 101715631349897)) (lf 4362477601) (lf 123709890928845) (lf 139104127525053)) (node (node (lf 8264866511433774596240) (lf 16107651184) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 57729259986953) (lf 59930430971973) (lf 3473689)) (node (node (lf 132504104607913) (lf 136355548954736) (lf 132504104607913) (lf 132504104607913)) (lf 1712209) (lf 136904835899561) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 101717107859607) (lf 51133264076883) (lf 68727060930661)) (node (node (lf 117108257235091) (lf 14630838362) (lf 117108257235091) (lf 117108257235091)) (lf 139101174472891) (lf 136904298930389) (lf 2072789)) (node (node (lf 1946378261) (lf 117659019165736) (lf 1946378261) (lf 1946378261)) (lf 1613893) (lf 52232909938767) (lf 8523817057)) (node (node (lf 10920940896786848227336) (lf 126457259802696) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 1663051) (lf 131407277777063) (lf 3408183))) (node (node (node (lf 7379382255801213173892) (lf 3506553) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 66524279136297) (lf 48934106488855) (lf 7584211047)) (node (node (lf 100615582834835) (lf 1523729) (lf 100615582834835) (lf 100615582834835)) (lf 69823350956087) (lf 122610379350171) (lf 2039929)) (node (node (lf 4228128799) (lf 123157382692916) (lf 4228128799) (lf 4228128799)) (lf 8412634141899923931268) (lf 140202699612375) (lf 14167657960940944228416)) (node (node (lf 8560118009301034107016) (lf 125358687682646) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027432139) (lf 66527500755017) (lf 3375433))) (node (node (node (lf 647185) (lf 3309953) (lf 647185) (lf 647185)) (lf 106115288719513) (lf 1777753) (lf 1080995317645164718)) (node (node (lf 84628054252200188107210772) (lf 15435874321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 140200551866527) (lf 53332555767837) (lf 1040507)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 118211393151171) (lf 123710025113761) (lf 3244301)) (node (node (lf 62126769446953) (lf 136354475212896) (lf 62126769446953) (lf 62126769446953)) (lf 7449862223) (lf 128108608659657) (lf 3408215))) (node (node (node (lf 1187977) (lf 15436128358) (lf 1187977) (lf 1187977)) (lf 9150418326558640242840) (lf 66526426865689) (lf 132506789224625)) (node (node (lf 7969714099905612644488) (lf 116558433779736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115691389105) (lf 139103322218653) (lf 8523735103)) (node (node (lf 125905692598437) (lf 109964048269376) (lf 125905692598437) (lf 125905692598437)) (lf 99135754527527676485877768) (lf 195720049893444) (lf 3277083)) (node (node (lf 1482805) (lf 139654620758136) (lf 1482805) (lf 1482805)) (lf 101553901350691461298487312) (lf 132506789159081) (lf 3424613)))) (node (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (lf 101167352037526) (lf 48933972254741) (lf 132507057823949)) (node (node (lf 6641530511650192507012) (lf 16107233392) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100906021037) (lf 136904298930377) (lf 1745077)) (node (node (lf 10805813403) (lf 126455112319016) (lf 10805813403) (lf 10805813403)) (lf 1459212463857270853) (lf 69825364418639) (lf 8523620417)) (node (node (lf 128104984289447) (lf 139651399532616) (lf 128104984289447) (lf 128104984289447)) (lf 113813212455107) (lf 130857454854310) (lf 3522871))) (node (node (node (lf 147339658625040) (lf 3391869) (lf 147339658625040) (lf 147339658625040)) (lf 66524816023605) (lf 103367511405016791359471638) (lf 8523735143)) (node (node (lf 118209782161559) (lf 13422362641) (lf 118209782161559) (lf 118209782161559)) (lf 106115691405487) (lf 999920078253801626) (lf 8121032793)) (node (node (lf 6375858207) (lf 136351522422836) (lf 6375858207) (lf 6375858207)) (lf 1630279) (lf 140202699579599) (lf 3449251)) (node (node (lf 12684992677) (lf 138552827412566) (lf 12684992677) (lf 12684992677)) (lf 14027432133) (lf 62129454227529) (lf 3162443))) (node (node (node (lf 1695889) (lf 10201636888) (lf 1695889) (lf 1695889)) (lf 136901614297241) (lf 48934106603545) (lf 7584210993)) (node (node (lf 88520954929301) (lf 16643981329) (lf 88520954929301) (lf 88520954929301)) (lf 9371810785588751483038) (lf 123709890977997) (lf 8389615725)) (node (node (lf 106113677910169) (lf 12886425664) (lf 106113677910169) (lf 106113677910169)) (lf 7896134315035445444742) (lf 123709622460577) (lf 3162383)) (node (node (lf 106114751783085) (lf 131956697071716) (lf 106114751783085) (lf 106114751783085)) (lf 16040730831) (lf 132506789404841) (lf 3539287))) (node (node (node (lf 10134659219) (lf 17046741118) (lf 10134659219) (lf 10134659219)) (lf 104466222637210) (lf 66526426767385) (lf 1085498367919390896)) (node (node (lf 7969822190145161560200) (lf 125354526933016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557171361) (lf 8265136760400524181660) (lf 140203773386943)) (node (node (lf 1026919682362613892) (lf 123158187999296) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 128107132035271) (lf 15638241445) (lf 3408169)) (node (lf 169328549208084) (lf 132506252353743) (lf 8855486620552901755048) (lf 3359079)))) (node (node (node (node (lf 1368199) (lf 3506547) (lf 1368199) (lf 1368199)) (lf 35737953558581) (lf 12544200348022960848916) (lf 139104127590605)) (node (node (lf 7822230220957885309060) (lf 10200743953) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139101174472885) (lf 9150593986187843240136) (lf 8121147479)) (node (node (lf 10805813397) (lf 139649252048936) (lf 10805813397) (lf 10805813397)) (lf 125907571876035) (lf 140202833862875) (lf 8389533793)) (node (node (lf 101716705222793) (lf 125358553464916) (lf 101716705222793) (lf 101716705222793)) (lf 113263389532354) (lf 1908841) (lf 3277119))) (node (node (node (lf 1286277) (lf 3506557) (lf 1286277) (lf 1286277)) (lf 66524816023593) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 14362001425) (lf 118209782210711) (lf 118209782210711)) (lf 106115691372703) (lf 1810525) (lf 16712016089)) (node (node (lf 14966595743) (lf 105565330604086) (lf 14966595743) (lf 14966595743)) (lf 1468220762757857351) (lf 9371954918370892693662) (lf 3383707)) (node (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 15906480325) (lf 57731139051561) (lf 3342673))) (node (node (node (lf 1433759) (lf 1523845) (lf 1433759) (lf 1433759)) (lf 101716973658265) (lf 66526426882121) (lf 132507192107217)) (node (node (lf 101715094462601) (lf 17046683665) (lf 101715094462601) (lf 101715094462601)) (lf 35738356260913) (lf 139103053766869) (lf 14020088513050138345532)) (node (node (lf 123705863938201) (lf 14631256154) (lf 123705863938201) (lf 123705863938201)) (lf 1646665) (lf 1013431976714698912) (lf 3326223)) (node (node (lf 132504104607919) (lf 131956831289446) (lf 132504104607919) (lf 132504104607919)) (lf 14966972615) (lf 136905372803301) (lf 3342685))) (node (node (node (lf 1220629) (lf 11275395112) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 119311441764505) (lf 974931)) (node (node (lf 102815008776339) (lf 138548666662936) (lf 102815008776339) (lf 102815008776339)) (lf 869299194305118368) (lf 9298167940976408625308) (lf 140203706269886)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (lf 128106595131529) (lf 1062977070777794724) (lf 3326257)) (node (lf 34638441930775) (lf 132506252353737) (lf 893003) (lf 3506535))))) (node (node (node (node (node (lf 1597573) (lf 3359083) (lf 1597573) (lf 1597573)) (lf 1396180759832092694) (lf 6107603027) (lf 8389501029)) (node (node (lf 1243039678521868309) (lf 13422878792) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 106115557187765) (lf 119311441666201) (lf 2040021)) (node (node (lf 981871590655615122) (lf 105564391079976) (lf 981871590655615122) (lf 981871590655615122)) (lf 13624713411) (lf 53332690001951) (lf 8523849825)) (node (node (lf 1384489) (lf 119860189937736) (lf 1384489) (lf 1384489)) (lf 8560262138234951729288) (lf 13208400242012188368966) (lf 3506485))) (node (node (node (lf 1188989885655154697) (lf 3424633) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 35737953558553) (lf 14832803989) (lf 1135039063399170220)) (node (node (lf 47832447049751) (lf 12080783412) (lf 47832447049751) (lf 47832447049751)) (lf 9298023808193998979228) (lf 1794139) (lf 7986798679)) (node (node (lf 14832607389) (lf 116560312827956) (lf 14832607389) (lf 14832607389)) (lf 125907840344261) (lf 140202833862863) (lf 8120967233)) (node (node (lf 8560081976655523119240) (lf 139652204838996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436448837) (lf 66528037642343) (lf 3342661))) (node (node (node (lf 1679533) (lf 3441023) (lf 1679533) (lf 1679533)) (lf 101717107974297) (lf 118761685827734) (lf 140203773452463)) (node (node (lf 1253401) (lf 15033573472) (lf 1253401) (lf 1253401)) (lf 105015911309471) (lf 51133398294557) (lf 8523849851)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (lf 118211393167559) (lf 123710025212113) (lf 3293449)) (node (node (lf 16040583343) (lf 125359358771296) (lf 16040583343) (lf 16040583343)) (lf 5302214727) (lf 108807751488355205487591464) (lf 3490133))) (node (node (node (lf 270353) (lf 14630821978) (lf 270353) (lf 270353)) (lf 136902151184537) (lf 53332287332377) (lf 132507057856721)) (node (node (lf 119307817394313) (lf 12483493912) (lf 119307817394313) (lf 119307817394313)) (lf 106115691421881) (lf 139103322218709) (lf 139104060407996)) (node (node (lf 8265006124671624773776) (lf 16644522104) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 48933703852101) (lf 1603340847951945796) (lf 3490073)) (node (node (lf 7084346957107568115856) (lf 138554572243056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 62128917192777) (lf 128108474212521) (lf 3514795)))) (node (node (node (node (lf 106662426886276) (lf 3375473) (lf 106662426886276) (lf 106662426886276)) (lf 105015642742935) (lf 48933972369477) (lf 62129722662989)) (node (node (lf 99516339658901) (lf 15033491552) (lf 99516339658901) (lf 99516339658901)) (lf 103916399665325) (lf 123709622493337) (lf 2072757)) (node (node (lf 4093878293) (lf 119858042454056) (lf 4093878293) (lf 4093878293)) (lf 46734412161093) (lf 69825364451415) (lf 8523817025)) (node (node (lf 10920940896786848227336) (lf 131954818023496) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 6107537483) (lf 128108608413863) (lf 3424567))) (node (node (node (lf 7379454313395251101828) (lf 3539321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 66524279136281) (lf 47834326425623) (lf 8523751535)) (node (node (lf 118207768879251) (lf 1523857) (lf 118207768879251) (lf 118207768879251)) (lf 69823216672799) (lf 121510733373595) (lf 8121147497)) (node (node (lf 4228112411) (lf 125356405981236) (lf 4228112411) (lf 4228112411)) (lf 8412670170696942895236) (lf 122610245099679) (lf 3219847)) (node (node (lf 11879686309) (lf 126458199326806) (lf 11879686309) (lf 11879686309)) (lf 13758980293) (lf 66527500754985) (lf 3408201))) (node (node (node (lf 148439304486928) (lf 1106053) (lf 148439304486928) (lf 148439304486928)) (lf 136902151184567) (lf 53332287348821) (lf 1144046262788145326)) (node (node (lf 84628054252196339615170568) (lf 15436226662) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 140200551833775) (lf 68725718556701) (lf 8523833435)) (node (node (lf 53330676293657) (lf 136351656640566) (lf 53330676293657) (lf 53330676293657)) (lf 127007486173379) (lf 123709890961617) (lf 3260685)) (node (node (lf 1369129474381381648) (lf 138553498501216) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 14027448523) (lf 128108608659625) (lf 3424599))) (node (node (node (lf 1319057) (lf 16107217008) (lf 1319057) (lf 1319057)) (lf 9150449853405299277976) (lf 66526963769417) (lf 1085498367919587536)) (node (node (lf 7969822190145161576596) (lf 117657945423896) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115691389089) (lf 139103053717709) (lf 8523604031)) (node (node (lf 125906229469349) (lf 116561118134336) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527527676485861384) (lf 195720318328900) (lf 3211553)) (node (node (lf 1387141674337476628) (lf 139654889193596) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 114912858317001) (lf 136904835670185) (lf 3457381)))) (node (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (lf 855785096552431766) (lf 12544200349672429731908) (lf 132507057823917)) (node (node (lf 7822122132367603810436) (lf 16644104312) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100906021021) (lf 123709622395033) (lf 1135043460841767092)) (node (node (lf 10537361557) (lf 131952670539816) (lf 10537361557) (lf 10537361557)) (lf 1459221259950293061) (lf 69825364418591) (lf 8389599345)) (node (node (lf 128105521160359) (lf 117661971955796) (lf 128105521160359) (lf 128105521160359)) (lf 120410416455883) (lf 1071984270166769830) (lf 3178813))) (node (node (node (lf 1286289) (lf 3416479) (lf 1286289) (lf 1286289)) (lf 31339638497305) (lf 103367511432038939215052822) (lf 7449927759)) (node (node (lf 100615985488019) (lf 13422960712) (lf 100615985488019) (lf 100615985488019)) (lf 106115691405471) (lf 122060556427418) (lf 8121032761)) (node (node (lf 10805829787) (lf 138550545711156) (lf 10805829787) (lf 10805829787)) (lf 47834058006599) (lf 140202699579551) (lf 3482023)) (node (node (lf 15906218149) (lf 139652339056726) (lf 15906218149) (lf 15906218149)) (lf 14832771277) (lf 62129454227497) (lf 3342667))) (node (node (node (lf 1302663) (lf 11275378728) (lf 1302663) (lf 1302663)) (lf 106115288703145) (lf 53332287348809) (lf 7584161873)) (node (node (lf 84122774184073) (lf 16644186232) (lf 84122774184073) (lf 84122774184073)) (lf 9371810785588483047582) (lf 139103322218715) (lf 8389501021)) (node (node (lf 123705863954585) (lf 13423296584) (lf 123705863954585) (lf 123705863954585)) (lf 8486430125394151096454) (lf 1013431976714764496) (lf 3211535)) (node (node (lf 132503030849709) (lf 136354743648356) (lf 132503030849709) (lf 132503030849709)) (lf 13893198023) (lf 136904835915977) (lf 3359067))) (node (node (node (lf 10403094675) (lf 1105937) (lf 10403094675) (lf 10403094675)) (lf 104466222637210) (lf 123709622509781) (lf 1085498367650955440)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 106115557105825) (lf 9298167940976811344028) (lf 17114710238)) (node (node (lf 1026919682631049348) (lf 125357211287616) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 128107668906183) (lf 128108474179749) (lf 3457321)) (node (lf 103915996881045) (lf 123709085556937) (lf 9150634525732254580904) (lf 3408231)))) (node (node (node (node (lf 1630343) (lf 3539315) (lf 1630343) (lf 1630343)) (lf 31339772813353) (lf 12544200349672429617172) (lf 139104127590573)) (node (node (lf 1237015) (lf 10201735192) (lf 1237015) (lf 1237015)) (lf 139101174472877) (lf 8265118743802991411352) (lf 8121147447)) (node (node (lf 12684894365) (lf 100067638165556) (lf 12684894365) (lf 12684894365)) (lf 117111747289283) (lf 123710025195679) (lf 8389533761)) (node (node (lf 128105521225897) (lf 126458065109076) (lf 128105521225897) (lf 128105521225897)) (lf 119860593524939) (lf 62129454243941) (lf 3350935))) (node (node (node (lf 1417349) (lf 3539325) (lf 1417349) (lf 1417349)) (lf 66524816023577) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 6715326495144419672198) (lf 14362484822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 140200686117047) (lf 53332555817045) (lf 16712016057)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (lf 1468229558850879559) (lf 9371950412022486253726) (lf 3178761)) (node (node (lf 12819243183) (lf 131956025983066) (lf 12819243183) (lf 12819243183)) (lf 15906611405) (lf 66528037642313) (lf 3375445))) (node (node (node (lf 1695903) (lf 12885991488) (lf 1695903) (lf 1695903)) (lf 136901614280873) (lf 48934106505241) (lf 132507192107185)) (node (node (lf 101715631349909) (lf 17046839422) (lf 101715631349909) (lf 101715631349909)) (lf 4362592313) (lf 121510733455517) (lf 16980484317)) (node (node (lf 123708011454621) (lf 15033909344) (lf 123708011454621) (lf 123708011454621)) (lf 44535120453701) (lf 1013431976446263456) (lf 3277077)) (node (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 16040714439) (lf 132506789388489) (lf 3318163))) (node (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (lf 35738221977629) (lf 123709622509769) (lf 1007699)) (node (node (lf 120407194820755) (lf 139648178307096) (lf 120407194820755) (lf 120407194820755)) (lf 869299194305052832) (lf 1826911) (lf 140203706269886)) (node (node (lf 127005875364007) (lf 138551351017536) (lf 127005875364007) (lf 127005875364007)) (lf 128107668971721) (lf 1892455) (lf 3375413)) (node (lf 1396180759832100919) (lf 8265082710607389065360) (lf 1630370142700273738) (lf 3539303))))) (node (node (node (node (node (lf 1204359) (lf 3391851) (lf 1204359) (lf 1204359)) (lf 105015777091751) (lf 6107619411) (lf 7315693645)) (node (node (lf 86321931657363) (lf 14228185172) (lf 86321931657363) (lf 86321931657363)) (lf 106115557187757) (lf 136903762043033) (lf 2039989)) (node (node (lf 981886983952629915) (lf 109962437656616) (lf 981886983952629915) (lf 981886983952629915)) (lf 13624729795) (lf 69825498701903) (lf 8523849793)) (node (node (lf 1333122668064800809) (lf 123158724870216) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 8560262142083443769480) (lf 1612353545167495238) (lf 3522869))) (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 66524816023607) (lf 990910679573102740) (lf 1135037413527748780)) (node (node (lf 1252030385236410391) (lf 12214255633) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 1564735) (lf 104576584825608357357961290) (lf 7986798647)) (node (node (lf 8117414157133615939732) (lf 117659824472116) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 125908377215173) (lf 140202833862815) (lf 7584096321)) (node (node (lf 8560118005452542083208) (lf 119861129461846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6241755205) (lf 62129454243913) (lf 3211591))) (node (node (node (lf 918828892453732484) (lf 3473791) (lf 918828892453732484) (lf 918828892453732484)) (lf 136901614297269) (lf 999917878962077846) (lf 1144046262788341966)) (node (node (lf 13745439023113) (lf 15301640209) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866551) (lf 53332555767885) (lf 1024123)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (lf 127007486189767) (lf 123710025212065) (lf 3178765)) (node (node (lf 1071961176731410598) (lf 126458870415456) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 6375989319) (lf 132506789404901) (lf 3539285))) (node (node (node (lf 401425) (lf 15033475168) (lf 401425) (lf 401425)) (lf 136901614182553) (lf 66526426865737) (lf 132507057856689)) (node (node (lf 119309428072601) (lf 105563317338136) (lf 119309428072601) (lf 119309428072601)) (lf 106115691421873) (lf 123709890928797) (lf 2089087)) (node (node (lf 8265006124671624741008) (lf 16912957564) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 99135754527527676485877828) (lf 195720318353509) (lf 3522841)) (node (node (lf 8855234388183685070992) (lf 139654083887216) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 101553310987325458780586000) (lf 136905372803273) (lf 3375461)))) (node (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 104465954168998) (lf 48933972369429) (lf 68726792429645)) (node (node (lf 117108525703317) (lf 15301927012) (lf 117108525703317) (lf 117108525703317)) (lf 103916399665309) (lf 119311307448473) (lf 1876181)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 55531042054213) (lf 52232909938719) (lf 8523751521)) (node (node (lf 97318121824421) (lf 136352864600136) (lf 97318121824421) (lf 97318121824421)) (lf 6107553867) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (lf 35737953542185) (lf 103367511432038939215151174) (lf 69826572574823)) (node (node (lf 100615985504407) (lf 12885426193) (lf 100615985504407) (lf 100615985504407)) (lf 1432213955031851038) (lf 122610245001371) (lf 8121147481)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (lf 8412670172895966150788) (lf 140202699612367) (lf 3350935)) (node (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 14832738507) (lf 57731273269289) (lf 3457353))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 101717107875993) (lf 48934106603593) (lf 1144045712428351662)) (node (node (lf 84628054252200188107210760) (lf 16107044881) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 140200551833759) (lf 105181121531399715726917660) (lf 1007707)) (node (node (lf 87045020344130017658339344) (lf 138550679928886) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 127008023044291) (lf 123709890961569) (lf 3293453)) (node (node (lf 1369155863667154960) (lf 139653010145376) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 14027448519) (lf 136905372803303) (lf 3473751))) (node (node (node (lf 1450129) (lf 16644087928) (lf 1450129) (lf 1450129)) (lf 105016045559963) (lf 53332287234073) (lf 1085498367919587504)) (node (node (lf 7969822186296669536392) (lf 119856968712216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115691323553) (lf 139103053717661) (lf 69826438225983)) (node (node (lf 810742502202318980) (lf 117660629778496) (lf 810742502202318980) (lf 810742502202318980)) (lf 128106595147973) (lf 15906709733) (lf 3277089)) (node (lf 169328817668149) (lf 123709085573321) (lf 9150666052579048063176) (lf 3506533)))) (node (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (lf 104465886920854) (lf 12544200349672429731860) (lf 139104396091597)) (node (node (lf 7822230218758660702340) (lf 16912539772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115557138605) (lf 136904298930329) (lf 8523817079)) (node (node (lf 12684861595) (lf 136350717116456) (lf 12684861595) (lf 12684861595)) (lf 112713432342723) (lf 123710025195735) (lf 8389599329)) (node (node (lf 128104984289445) (lf 119860995244116) (lf 128104984289445) (lf 128104984289445)) (lf 120410282221763) (lf 127558852591782) (lf 3277117))) (node (node (node (lf 1417361) (lf 3441021) (lf 1417361) (lf 1417361)) (lf 66524279119913) (lf 103367511432038389123694614) (lf 8523735119)) (node (node (lf 118208171532435) (lf 14227767313) (lf 118208171532435) (lf 118208171532435)) (lf 140200686117051) (lf 120960977551514) (lf 8120901689)) (node (node (lf 10805829783) (lf 139650057355316) (lf 10805829783) (lf 10805829783)) (lf 56630687899719) (lf 8265145767599913156766) (lf 3514795)) (node (node (lf 15906349229) (lf 123159932829786) (lf 15906349229) (lf 15906349229)) (lf 15906513101) (lf 66527500738633) (lf 3178833))) (node (node (node (lf 1433735) (lf 12080685108) (lf 1433735) (lf 1433735)) (lf 106115288703129) (lf 66526963769431) (lf 111225344864161882050265136)) (node (node (lf 101715631349911) (lf 16912449553) (lf 101715631349911) (lf 101715631349911)) (lf 9371806279240076607646) (lf 123709890977949) (lf 8389500989)) (node (node (lf 123708011454623) (lf 14228602964) (lf 123708011454623) (lf 123708011454623)) (lf 8486466157489772093574) (lf 8302034753247350751392) (lf 3244303)) (node (node (lf 106114751783081) (lf 138553766936676) (lf 106114751783081) (lf 106114751783081)) (lf 14966972619) (lf 136904835915945) (lf 3440987))) (node (node (node (lf 10403111059) (lf 1187975) (lf 10403111059) (lf 10403111059)) (lf 12617998490) (lf 119311441764553) (lf 1085497268139327664)) (node (node (lf 155033153011739) (lf 131951596797976) (lf 155033153011739) (lf 155033153011739)) (lf 7121298999747529801888) (lf 9298167940976811278492) (lf 17114710206)) (node (node (lf 100617059377319) (lf 126456722931776) (lf 100617059377319) (lf 100617059377319)) (lf 128107132035269) (lf 130307497435301) (lf 3522857)) (node (lf 846777897163456660) (lf 132505178579145) (lf 9150666052578913616040) (lf 3424615)))) (node (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 31339772813337) (lf 14832836821) (lf 1135039063399366860)) (node (node (lf 30238650343447) (lf 11274616849) (lf 30238650343447) (lf 30238650343447)) (lf 139101174472861) (lf 9150593986187843240088) (lf 8523800679)) (node (node (lf 14832378013) (lf 12483723316) (lf 14832378013) (lf 14832378013)) (lf 125907840311491) (lf 123710025162959) (lf 8389402689)) (node (node (lf 128104984289417) (lf 131955623329876) (lf 128104984289417) (lf 128104984289417)) (lf 119860459299010) (lf 66527500755045) (lf 3547567))) (node (node (node (lf 1679493) (lf 3359103) (lf 1679493) (lf 1679493)) (lf 66524279021593) (lf 122609976533143) (lf 140203907735759)) (node (node (lf 7895918115861830975622) (lf 14630469649) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117039) (lf 68725987057755) (lf 16711884985)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (lf 113812943986883) (lf 1843297) (lf 3211529)) (node (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 8707854109071898132676) (lf 66528037642281) (lf 3391829))) (node (node (node (lf 1695919) (lf 13422862408) (lf 1695919) (lf 1695919)) (lf 136901614280857) (lf 66526426882073) (lf 132507192074449)) (node (node (lf 119307817394325) (lf 92369177608216) (lf 119307817394325) (lf 119307817394325)) (lf 35738356162593) (lf 139103053766861) (lf 16980484285)) (node (node (lf 123708011454617) (lf 15302344804) (lf 123708011454617) (lf 123708011454617)) (lf 48933703852103) (lf 1013430876934635680) (lf 3277079)) (node (node (lf 132503030833321) (lf 138553901154406) (lf 132503030833321) (lf 132503030833321)) (lf 16040845519) (lf 132506789388457) (lf 3408225))) (node (node (node (lf 46731190542357) (lf 12214919222) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311925) (lf 136904298930391) (lf 203417839386706)) (node (node (lf 120409073901723) (lf 98967321215016) (lf 120409073901723) (lf 120409073901723)) (lf 869299194036617376) (lf 53332690034775) (lf 140203706269886)) (node (node (lf 819750800968704134) (lf 139650862661696) (lf 819750800968704134) (lf 819750800968704134)) (lf 8560262142083443769540) (lf 13208400242012188368966) (lf 3391797)) (node (lf 11437512784544570728470) (lf 8855378520966094717072) (lf 1941613) (lf 3178857))))) (node (node (node (node (node (lf 1597575) (lf 3457387) (lf 1597575) (lf 1597575)) (lf 105015777091735) (lf 1744981) (lf 8389501005)) (node (node (lf 99516071190675) (lf 14362402902) (lf 99516071190675) (lf 99516071190675)) (lf 106115557187741) (lf 123709622493385) (lf 2072805)) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (lf 111063963566275) (lf 69825498701855) (lf 8523817073)) (node (node (lf 1333122668064743432) (lf 125357748158536) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 8560262142083443753096) (lf 131407277777095) (lf 3359031))) (node (node (node (lf 6198790635083801870468) (lf 3473785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772715033) (lf 1761367) (lf 1957999)) (node (node (lf 87421443301523) (lf 12215001142) (lf 87421443301523) (lf 87421443301523)) (lf 35738356211743) (lf 104576584825608357357961242) (lf 7986667575)) (node (node (lf 1302559) (lf 119858847760436) (lf 1302559) (lf 1302559)) (lf 7822338331541218279556) (lf 122610245099727) (lf 14167666970339222224960)) (node (node (lf 8560118009301034123400) (lf 123159664394326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7315497029) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 253969) (lf 3178881) (lf 253969) (lf 253969)) (lf 106115288719529) (lf 122060220711062) (lf 1144046262788341934)) (node (node (lf 48929945329673) (lf 15302008932) (lf 48929945329673) (lf 48929945329673)) (lf 140200551866543) (lf 68725987057749) (lf 8389615707)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127008023060679) (lf 123710025179297) (lf 3195149)) (node (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 136904835916005) (lf 3359063))) (node (node (node (lf 663569) (lf 15301910628) (lf 663569) (lf 663569)) (lf 7084382990303170461848) (lf 48933972287513) (lf 132507057660081)) (node (node (lf 6789122479188201341064) (lf 109961363914776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691421857) (lf 139103322218701) (lf 8523735135)) (node (node (lf 99517413531813) (lf 17047175294) (lf 99517413531813) (lf 99517413531813)) (lf 99135754527523827993837576) (lf 1603340847951945796) (lf 3162395)) (node (node (lf 8855301943827497287824) (lf 138555109113976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 101553901283135817486237712) (lf 136905372803241) (lf 3391845)))) (node (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 104465954168982) (lf 46734814781461) (lf 139104396091621)) (node (node (lf 117110136316053) (lf 15436144742) (lf 117110136316053) (lf 117110136316053)) (lf 139100906021045) (lf 136903762026649) (lf 1876149)) (node (node (lf 6241624093) (lf 125355600674856) (lf 6241624093) (lf 6241624093)) (lf 55531042086981) (lf 69825364451359) (lf 8523751489)) (node (node (lf 101716705222823) (lf 138551887888456) (lf 101716705222823) (lf 101716705222823)) (lf 1486237360290627659) (lf 130857454854342) (lf 3506487))) (node (node (node (lf 630801) (lf 3375485) (lf 630801) (lf 630801)) (lf 35737953542169) (lf 103367511432038939215151126) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 12886089792) (lf 118208171548823) (lf 118208171548823)) (lf 106115691405495) (lf 122060556427466) (lf 8121147449)) (node (node (lf 6375596055) (lf 131953475846196) (lf 6375596055) (lf 6375596055)) (lf 8412670172896167501956) (lf 140202699612319) (lf 3416479)) (node (node (lf 15906250925) (lf 136353804124246) (lf 15906250925) (lf 15906250925)) (lf 15906480331) (lf 66528037642341) (lf 3490121))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 136901614297257) (lf 66526426882133) (lf 1974385)) (node (node (lf 84628054252200188107194376) (lf 16107315312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7084410014100092207262) (lf 123709890978005) (lf 2072701)) (node (node (lf 87046201075363972919820304) (lf 139650191573046) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 127008023109831) (lf 123709890896033) (lf 3326221)) (node (node (lf 97318524526761) (lf 126459138850916) (lf 97318524526761) (lf 97318524526761)) (lf 14966989007) (lf 132506789404873) (lf 3490135))) (node (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 12752224443) (lf 66526963769369) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576584) (lf 123155503644696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557171377) (lf 9298167940976811344076) (lf 115457101795695841518534718)) (node (node (lf 1026915284316102788) (lf 119859653066816) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 119311039013063) (lf 15638241477) (lf 3375401)) (node (lf 1387141674337476628) (lf 132505178595529) (lf 9150666052579048063144) (lf 3539301)))) (node (node (node (node (lf 1237127) (lf 3473779) (lf 1237127) (lf 1237127)) (lf 1515577) (lf 12544182333624451366932) (lf 139104396091565)) (node (node (lf 7822230220957683957892) (lf 17046757502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115557138589) (lf 136903761928345) (lf 8121147495)) (node (node (lf 14832345243) (lf 138549740404776) (lf 14832345243) (lf 14832345243)) (lf 117111478853827) (lf 123710025195727) (lf 8389599297)) (node (node (lf 128105521160357) (lf 123159530176596) (lf 128105521160357) (lf 128105521160357)) (lf 120410416439491) (lf 130857387475110) (lf 3309885))) (node (node (node (lf 1679505) (lf 3473789) (lf 1679505) (lf 1679505)) (lf 66524279119897) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 14228267092) (lf 118209782145171) (lf 118209782145171)) (lf 106115691372719) (lf 122060489179290) (lf 13872496543862660726840)) (node (node (lf 12819112095) (lf 12483739702) (lf 12819112095) (lf 12819112095)) (lf 56630687948871) (lf 9371954918371161129118) (lf 3547567)) (node (node (lf 1062952877965025444) (lf 125358956118106) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14832738501) (lf 66527500738601) (lf 3211601))) (node (node (node (lf 1695879) (lf 12214902838) (lf 1695879) (lf 1695879)) (lf 136902151184565) (lf 53332287348761) (lf 132507192107241)) (node (node (lf 119307817394327) (lf 16912621692) (lf 119307817394327) (lf 119307817394327)) (lf 1581121) (lf 121510733455565) (lf 8389369917)) (node (node (lf 106113677893785) (lf 14362820694) (lf 106113677893785) (lf 106113677893785)) (lf 8486466157489704943750) (lf 1013431976714764448) (lf 3260687)) (node (node (lf 132503030849705) (lf 139653278580836) (lf 132503030849705) (lf 132503030849705)) (lf 16040714443) (lf 128108608430249) (lf 3490139))) (node (node (node (lf 84672462880915) (lf 10201653272) (lf 84672462880915) (lf 84672462880915)) (lf 12752216218) (lf 136903762043093) (lf 1007735)) (node (node (lf 120409073885339) (lf 136349643374616) (lf 120409073885339) (lf 120409073885339)) (lf 869299194305118384) (lf 9298154428528259072156) (lf 17114579134)) (node (node (lf 127005338443943) (lf 131954281152576) (lf 127005338443943) (lf 127005338443943)) (lf 128107668906181) (lf 15369543845) (lf 3178801)) (node (lf 1499191) (lf 132506252353741) (lf 7449976907) (lf 3457383)))) (node (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (lf 66524279136309) (lf 14832804037) (lf 1135039063399366828)) (node (node (lf 47830836387863) (lf 11275477032) (lf 47830836387863) (lf 47830836387863)) (lf 7084401006900703232156) (lf 9150562459341049888920) (lf 8523800663)) (node (node (lf 12684861589) (lf 105565196386356) (lf 12684861589) (lf 12684861589)) (lf 125908377182403) (lf 140202833862871) (lf 8121098337)) (node (node (lf 6789194545579406164104) (lf 136353669906516) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119860593516738) (lf 57731273498697) (lf 3178821))) (node (node (node (lf 1417373) (lf 3383707) (lf 1417373) (lf 1417373)) (lf 106115288719541) (lf 122060287959238) (lf 140203907735727)) (node (node (lf 7896026205551489900678) (lf 14630920282) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140200686117023) (lf 51133398294605) (lf 136904835801273)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 118210990497987) (lf 106389051217826615441096736) (lf 3227913)) (node (node (lf 12819226791) (lf 138553095848026) (lf 12819226791) (lf 12819226791)) (lf 1695823) (lf 66527500509225) (lf 3424597))) (node (node (node (lf 927837191354318982) (lf 14228168788) (lf 927837191354318982) (lf 927837191354318982)) (lf 106115288604825) (lf 53332287332425) (lf 132507192074417)) (node (node (lf 119309428007061) (lf 98966247473176) (lf 119309428007061) (lf 119309428007061)) (lf 4362592305) (lf 139103053766813) (lf 16980353213)) (node (node (lf 7084274890716363292816) (lf 15436562534) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 44535120453641) (lf 1876069) (lf 3408153)) (node (node (lf 132504104607917) (lf 139653412798566) (lf 132504104607917) (lf 132504104607917)) (lf 8781650092566125297862) (lf 136904835899593) (lf 3440993))) (node (node (node (lf 46732801155093) (lf 1523847) (lf 46732801155093) (lf 46732801155093)) (lf 68723570810909) (lf 123709622509721) (lf 2072825)) (node (node (lf 120409073868947) (lf 100066832859176) (lf 120409073868947) (lf 120409073868947)) (lf 869298094524989600) (lf 69825498701915) (lf 8523849849)) (node (node (lf 1035923583082487942) (lf 116561655005256) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7969930299079227113608) (lf 1612353545167503463) (lf 3424565)) (node (lf 1396180759429439510) (lf 8855446076609906966672) (lf 7584194661) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p2464787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x231a418c41d116e00dc0198b3908022d82398c4490d021a3c46988a316d220c441a872f0e6220843df8b6f0cf21a6420a88bb00fe11fc44d4b6f80da01ac35b82170462087c37f8b6d915e229c46d8b6b85760bf25b4c06d00d61c5c45786d90dfe09e446d8b6785f62d9615a88aa8adb01bc03685fd0c02233c33a844900de01b435c88d30fd6231c2e2868f0ada177446588a30ce2227c34b8627046a288435b4b6380fe07ba3f5c6c500da01ac301830d0ac61f9c3f487eb0e5e1cc43998821106a1f0436c84130e2e09e433c88af0d6e085c17f4b61883a22dc224806d097219fc35c868109f2235c4638b370922180c46788b30b622d7e186856316bb2a3c2094b5b96ae2d66543856496af01fc11981f08f6320b43d84b5586060eac1964b5384f20bfa575c3f715d52d461238b4f82f2069a54cc29d15312d36123820c9697056c274855696931bcc37b82bf14512c2e1a78b0a968f0eec02284e90c492c6e0aa855116352d161db832696870d345a1858f088e18ec31c80b900bd2d0e1a6858f0b2a18ec0be4b41938611f44d44b3f967e261423e8980967f120424889a6967b0edc1964b3b8c7619ca59cc06b00de22ec461847d0ab52cde01a803700de189433a4b35932216e44eb4b33966626242dc89109667167c2d08904966304d40a082fa9457137c5154b2f87ae0f2c3394b2d857a2cae31f86fa965318f41f78672964f0aec37b4b2584be2c8e0ae80ee9643124c2ad4b1f868a163a58ec47908852c6e3398b198c76291a58bc5cf0b212c562e886749627023c24580ea9623078417b4b0f8cea06f433547ad901e1eb2586c51d06861112585c6390b1d2c2654488208ad71f0c2b587350fd92c1e544841a960b1f943168739107a1bba581c7390fe216023e5c8250f952c06516842c95ff20fc3e34afd94b61f923ccc75710121e6257dc3350af92a7e1298abc8eb3094c54f472d80961cb43ac4af98fe220fc3d44af7880a13f42534af58f8a1e140f54af386020d4a578c0ff04ed20ae30880448eeb20ac0c387378e6e1dd2577ca850fc92bb630a867495d7184433a4ac98c2a2b22574c2bb1551281650287be95cf0cd42c04ae5855e083a571c1790b212b862b48adf95961dc256ec53115b719043794ad9868e163a56bc1bf00bd2b56198857c8f271e4c1404ad390661df2568c47b08812b3e28a8440959b1eac565c8330fcd2b2630b8044958f288c3b74ac590521d8e3f18762958718c42c24767905a1d9a560c4b909652afe1448270957b078417e428f851e09c255dca3d0b012ae620084168ee71ccc3b94ab78cfa1dec41f88108c37186c0224ab58c6e1bd2559c34d088d2ac64198830955f288c3bd4aad856a284a555c72f0fe52aa611f820e954f11ec552c3f90ab52a8e239851f088129e653c8772954314ac2234a9f83c20bfa54ec4cf09651e1639b8784953709840f081a695330a6c0224a9790661df40f84a9584820842549c7350f852a4620b8a8f8fd6203c3e04a8d83e22a2e3e187e30f052a2641987bc950f28d43c04a85907e20f2541c57d1503296c40f4a7f948a1ada53ec529088d29ee3d68a79901e209a53bc34714d529d641386b68f5f1cd43d743c9866e10b41e4857c94e71f2c412884294e30d1c2ca4a6f8eaa1e9e40e87a68a131a8c2028509066e10b2536c23f14c529ae23a844294d3173c533c6370ce5299623d851f0ab5290e521877c94c70a6417f4a61848a084252fc3470ba6165252ec21b03e216043bd8a5b907e1fc252cc30d0ad1295e36684030cf928a61ed8a2894ab190c1ed805e948f18e402f4a2f8c0617ea401c83f100528a60e1805e943b1b344da8a471452287413a8a29945e291c36689b5096628bc51486c9139a09b437e4a2f8d92273444588c30d9a26d451782c714521bd2529c6291389293e0c287f1107e1dba514c6c513961b244e68a4f0de2222c46186cd136a28bc137863f138e19fc51489c8949f291c36489cd0d9a26d4461888b149e2934528c3d7095d293e36486f71399293616482c700bd291e36289cb0d9a26d426e88c310ca137c022829104de1b344da88c30d92273444582b505920b1c4b8805f145e291a525c721138d292631e86f2948f1b144e586c9139a1bcc31e89c70cfe1c844e44a458fce290e4198820948323bc03f8928947f07ec2bf878d147b203c3fb4a3b80f2105251cc2c90a661bf251bc0ff096528d639987ea946702840fe4a31885e1054516ca2d0f8d28be297852d00bd28b639c87ba9457137402247538906110a3a3c7530e5700c4395874694531b144e582890e4225c2513c6290afd2896410872f0efa07b2511c83f0f0d287636489cd01fe03f4461888b10ca287402f852d095e0e5c0054a21903e287e39c87f10afd287636489cd14370b1c1374a198b5e159250bc739066a28563f8857c94270a0c1384a11868e10fa507c30d130928363808707139619fc4e44a0b8d4615f2504c397060d281e3a9804a940b1cc441a4a039022280641f881e93ff02c422149fd82f216524fdc231127127e64cd85a3133927de4fb89a708d626024fbc45508b226124fac9f3127208c448d49f3843e089448f49f193e2274c4ed859b13c127c64f889cf0b4627424f8c59d0b5e27624f6c9ed13de264c22a899693df118422789a693db267c4d7844b1391) (q (ReplayFast.packedGroup 6 0x11345dd4875916e22ec037806900a221d401b884f17d20cb40f887830e6a1f0c5dd844d1166174c1ab837e97d310042ef85c71166232c226833516032c045dd4be78d0a228c10b840108a201fc5dd87bb0f861ce439a87c70f062f74453824b115e2f9633f88d704fa07aa5f1c3090ad12f763538bdc886b0cc41bf40bf916e13ec25c8037006610d446184f9017e2e6633f88d2817f22ec225809b080201bc03580690d3228c421780790f8e02fc39c88a30f76207c03f84130e46226c18488af01e2097c10b8be6886b026c45b88bb080213ec25c806f00da01ac0348be3114610d44698699089e10bc51887c700f201fc39c889b0f76207c0788413042e0c2435b8599070e22cc2df85bb0b52227c46788cb04be19cc4578637173110d645b84b909f62f8c451809b1176100401b8033086a226c228807f17761eec39c87c7085e1a7c46d85190cfe13da21ac06b00d200cc42784350152094404b80f0886b026c45b88bb080201bc0358069009a21d401b884f114e0304353800900e203c410b81ff0f1e1cd43e7842f086a113419888b3070a177c196837e97c72f8c05f8b818d0a234a05fc09b11761004037806b00d2013443a8699089e10bc3e387390f76207c2098309170202fc078821704b22f9a5c0c3091176113c5f280090152226c5c088b3061a1a3c4634b8191761a64037806900a221d41c3837f0b320d5c5c086b697cf1adc44f85990b7e0e1c4594be580d601a40268875017a030412180f097c7026c45d80790d0a234c2278a3188021a645184be195fe207a5efc5bd119d2f76050842e97b70e144594bd98f761a9c0508bd78e721f1c2174bcb979607ba5eac30d08252f4e5e28a5897a309e40f64bcf8802104a5e6c6270af92f2e57f877a979313642574aef95de15925e3c565178b2dec3f24bc38c4e1bca5e0c24f04212efe5b282fc977b2e0c4694bbb88021052501c67d14061f9a5dcc70911b52ede1cc84ae976b0e6425b4bb38e12230a5d8c6c50db12ebe3268672975b18c42be4a058802131c20a8a050db12eae2db889e975308fc17f4ba78c061b625d2c605061e158a5d1c5cd14cd2e862ff85af0ac51d1e3a3804a973f02840ff4a15907e1a8c50a4b7580da01ac118821f16ee22ba55cc07f15711f9e34b86b6883b112420e867f0d161a1c46988a3118e2dd44578231170a232c34b859d0d6e207c41087390e5e1fc43f3859d0d2e01bc03685650bfa17fc4678b950ce12e6e318857e970b19fc4698687118e2e142cc85af119e299c5ccc70b11b5299e037806d14cd2e1634388c70d1222dc34588a30cfe234c037806d17361a5434c88db11762e14410872f0fce2e625c2c68b114619fc469806f00d61c8c5c288c30db6147c2ac4b9b84621adc410872f0fce01bc0368b998aca17f42ff88cf173619d25cac6270afd2e16118806f00da1adc38587210d2e236c46788cb0c6e19c25bac41d16ea0a244554a25944a1ada3a2c74500612dd620e8687118e1a2445b868b114619fc469844900da01ac5c282a517220bfc10b8b950e7220f45ba88210e5e1f9c5b28687118e1a2445b867f11a601bc036806b00a2013c46d86950e0e1c2446788c317322e6c465864d0c6219c437786db173b13ec2ac4b9b8b32173c52c88b2973319fc469869500de01b40358b9896eb0a9434388c70cfe234c037806d00d62dd446d86950e0e1c2435b88cf118616645ccc6750ce61b6c3138559172f13ec3774b95842e11243bd881f16ea236c34a87090d6e230c2da88b30926226c5c9c07f03e12dd6037806d0576229c34d86b70b3216742d78b7497231b245b288da970b01b403582fa883b107446188d7170a2e3e340871511a52e3615a826e97170ad417d4b85883a230c46b806f00da00dc01a8625170a234c35c86750e32233a5c4c401170f01fc20a4b8591ae10745c1c71511852e062eb823d113d2dce2da8b39861a158a41cc2a504dd107646b844900da107446986830d0a1ae4340847d0922125445b88a3166e231c45d88b31136233c301830d080216c403f87319522158a20ec41d00de01ac2ac88d70e6222ec28f8b388e631cc45b9868d116e235c2008b390e622dcc34688b70b321074037806b0ab2235c224806d0a3222fc26088391136124c45985bb0b522dd64678a6711951cc646b84490e6222dc34684730d22122c46388bb1146226c3018699046e2dbe35b8b6d90421fae39787e70ac91cc620e806f00d6156446b8731098222fc28c8b388e6313ec22487311176147c28a847b08fe236c45f88b311361a5420187eb16ea231c34788a28e631b14224806f00da100434c8b6d1136124c45987eb118e1a3c39888a30bfa18045b788cf103e19d439c85c50f8e232c5bfc33508592db634c840116ea2db445188210d1e1cbc46387e71063180c2b2441d91ae1b142248037006612e420e88b709f214f42a0883111a615b4459847b092622ec44d84010d3220e45b68b7d903e2dee39c8b79902219f25b6c06d00d61adc38b86ff042e08ac5b64b7796d6229a5bacb6f00fe2d865b088289073235c362806f00da16645b9868f114620e42fe86010cea233a5b9c59900da231c59b8b718b5e233a41ccb6900fe20e45b0ca93082915b6037806d0ada16642dd85a9119e232c339863716731bfc46d456d8d8a11242b687eb0e62) (ReplayFast.packedGroup 6 0xcb45aa8009096e040415a828905f530ae629809b08611ef63e487c7106620fc3de881f082a30ac35b4c5380d601a407480ef00f2092412a825f114e228c52e889e98a30b1410a4c0b8d46302a627c8350db12dde037806906620cd45bb4c4d8b36158a601c5a5066a1a8c60147bf904a1efa625ca8f0ac51fa641287e90ac9310e20e867f017e01bc0358033006e310a5f5c8250fd12e6638188d68adb2fac2b68b9898930d94623cacd0ac53116182839897d715b446980bf00de01ac019803717d6310e2ad868309f12fae2b688d3117600cc01b847708fa13e25b2c5a10ad115b645d856d11b62d945f54bb988ea28425c1c2af04dd1e463ce879096cb30bc26988c311762ee42b6cc2f017e15b426988c316ca308a2b6c8d7170630bc05f806f00d612e426788b70ab611ec2b688b29883230c38a88d6987f0a241374c3d80120d3405d84469877182459c4c39854a07f261bc25f05e930d603a8270976b002403a8bb4985f02fc037806b006600dc20e8c2f0ab613c2619c6370de530c651e87cc96f31b34500cb7914021ada617c689083a02fc037806b006600dc2ad84f4985b007c0c34c2b80f2085c0784c29866210b2406c80f1019309e19a83e306c9309638f88ce98471c8c4574c21803e062a60fcaf50829307651187ba96eb176c33a4a63842e2dd453188a28eab1d540254c1b9066204c52b4b6794da1a64036806b16c2228c14c8b6698330cd42184a6d847608ac11b88af114e29b44514c178c6e1bee15d86fa982b1a8c19a8c0b885a1f3440787f70af92d965b286f68f8701bc03685990f852fde39188d28fc31f8c3f04bdb801203fc5da4b7786fe22ca5b4c5ff0ac91e1e162826e8e731ce43c381fe90eb01b403582bb04960bf205fc87511ae2f6c5fb88bb017e12e460588d30e2e1c5438988af1186233c26788bf0d8e2ddc5b487390d8e101434c8b7896d3085c34c806f00da207c4178b690bfa19d42cc86b708b2180c45985db118d304e39787f2982310bc607c7c90e5f1cbc409867c8b0720f42c14c0d94b620ba41dc83b180f1e140f64bf797ee2f6e46d8c0711ae2f6c605c683017d302639b818a980f02fc028804d09b2138c29b4c0580da01ac5b54c038c5215f25e6c3311799300639288ae97ff1e1c3f881fb17fb15fc15286270de92fee0588b1c97ef00cc01b851f0a5213d443ac689017d1cce08182768a831fdc399878d03f502fe01b8033017e150428f852909e1150643a85411186236c3848b9897eb17f42b14a6f94de012a2a0c8750a822e62555c67d0afe2aac4094a1f943e1eea5f7c843175720943c5483d90861fd641287f48dc307b45438a588a83236c05f8515117e1b2c45b84030d2a2df425c88b710ea236c05f8515117e100c3658bef114613ec2a0870b115e20f4453821f17ea226c34a86e108ca22cc5d58707119e2fdc2ed88c7102319f440887390ef61f945fcc1f1082215a25fbc06f00da01a4028804f070a19cc1a3864c975701bc0348599070a0d1c21e88cb164a16ac44f46e18d2a01bc036806b0d6e166438388cf0cea1b8430782ff118e097c5d54bf58d2a11a403f8bf3882a2f9e5bd87ba907b1a5425c806f00da01ac5f38bf3113611a403f8b61082a16643dd8739107a1c1c46786750ce61b8431382fb054a1bba5f9c06b00d22fc6058824901dd2d86234807f16c21ada5f3c06b00d2085c11b8be697df1a2c43a4bed903e2fa639c881114ad298e036806b042e089453188ae97cf226c5efc0b101dd29b6036806b14d921d605f8037006613e428a84f6817f014402680bf11b614e429d854109a621d446b8bdb8dfe234a05fc037006602fc27c851909ed02fe05f841d17cd2efe3e787e30f1d2dde036806b177d28c63e4883310251cd63518401066a0c342168a2d082502fe45b88bb097201ac0348541017e21d439a88d3115e113c5bb8a3110421cbc3de8bbb00f203a444d807f0d16228a518c70b0e2e236c51888d696ef01ac0348217047603bc44d4a318d3201bc03686b70b321c8446787c38ce619d431b860f11961674463473597ce22dc45d887511a6113c34c80bf09f612e4036806b006e00cc5ed889b17d22fb428c8b7709ee1adc5ef88a300fe28c45dd80a10f86229c39a82bb0f060bec13c81ee97bf1664037806d00d60a6417f82fb04a61bc444f867317bd2fb6028804d11b614ec2698beb8dfe235a5f4c44f080201b4035881f10421ce439787c70f7a2f745dd88a700fe228c11f82fd055e22aa5f3c8b7117621d4469844f017e100427d84b900a2013401b8033118614e427c8723115e2f6c44d8b7717ce207c41087390e5e1f1c3de8bdd1776229c03f8ae911452dde036806b042e08ac5bb4be78d3201bc036806b0d6e166438f88cf0ce619d437886e105f52f6e2278699080201bc035806901de03a412f821700f2227c5dd87bb0f7a1ce439787c7104210b435b83310b3216fc5ed4875917622dc03480bf00d621d4077889b08a2100427d84b900da00dc01a80330d0a19fc45188d709f213dc03f85191776236c3dd87390f8e2f744538705115e0bfc57282a097cb0a0c16a4875817e22ec45b84fb097201ac0348033109e085c34288a317ce226c074825104c601e404b88a7115e00243538875116e01bc0348037109e1a045f2832d0f060e1c39a88b30f86))) (q (q (ReplayFast.packedGroup 6 0x264a65cc3f70ab132d61a783de8f8f321449e8363133e1a6c3be897f134633244cb8c8f1326116465a821704be23a435b881f107e1f1c65c4cb586c6267c4d18cc9132e323c4c98c85127a1a6c44288b719962684389899d03c20bdc17e82790506057449188e9043e028465a4ccb85120bdc17c81d502aa017c29186f699930d8c4cf88b70a7a1c7c38a899d134207841448cb185ee0bec12f8cb0997332e42028995198f146437b4cb997ba32a627d86f69933148c37c4c8f8a3e1bda03dc07b04fe07ba3a6c0310fb61d32632c50b17ff101421645e1897a26521b1cc85127a09845ff89930d4e19fc4d08363134617844ce81e105ee0bf413c828312461c0c4cb815d1971202e2a886748fef19b41da86728bc319fc4d08c8f06c717845ff899304c21df44bf8c85127a221437a86f70d021b041ee899906c626740f08c650fe304e417e43638dea1bdc1ee88b70cfe268444283631336190c02f852519911786130867f1342321449e8bff13261df44bf85e10baa179c4cc899b133a323c1b1c3350cfe268430486a70dea1bdc3138c050afa1fc43fb883f101e202c3e683630caa1c640e3899705fa14640ae899511d2101463a436389f60cd41f18363132e302c28c8c8697ff098445b8bff133a179c0f086c105fa11f42428ca897ff19fc4d08bff191f1c044d14bff8dee147c4cb867f0e322682526c62b13391df6642893d0efa085c130825f133e23a434d8bff190a24f43be821704c2267c12f88e9149a268c44288b7191e266c2eb8c99133a078464bc6ff0e12291e4d0899705120bec1fc8c8302aa2cec5234c8f9326323c642893d0efa085c130899f04be32644ce81e10bd21a6c4748a4d1346331c64b86b6998f22dc42f846f132e0fe433a8ca5195b1bfc4d04ca585122b24650c15b05f53266642893d0efa085c130899f04be23a452687071345323e642893d0efa085c130899f04be23a452689a30c4e18c44cd83470bae163a526c69b149a2ffe22e80a1191d293634d8885116e264c37a86f70a3e14c44cb8a4d08de190c35b899b103e20fc5ff4c97904e203c3fb862e9917266c31889a28f4320743d0477d990a24f465086a70efa23a40508c8b0d1e248c10e8681133e1174647cca50d6d1df642f8c8f132e321449e8c8b0d1e248c65086a7084e1a044cf8c97043e1adc41088330efa32640f0871f133932665e882f6991f00946478c98992f009442f89ed191e325a645cc8b03c207544ce8ccb133e221445b8cc71056268c37a86f70a4a32b2665c1e1133a17ac360867f09222684664c719132d322e6508c8b196f321449e88e905ee0a0c491821d04f2028465b4ca9993a09da645cca903c207544ce8cc5133e322c64c8c9e998f267c64fc71f132d322e662899f110a22dc6458c9e991f124c0ae80f1191e0be2662c5eb1987125c3604ca985ee0bf41418289050a05744d08997004a217c0b981a90bd632a2660c0730226025a65fc02501cd32f613c826e99772e7c4744cb991d2028410e8cb4996f1a9c65ac1ed155e07fa3a4c749006132ce05088e8991f01c464747998c4e1bf2317c6a50afd0ab6317804b0f320ab2658cc9d04e532be3048564995b0f7402f4cab867e110a654c715133d329639c881e994332844cf8ca5193d329e1fc8674994b32844cf8993110a22dc37a86f70a3e14c44cb8a4d0e3e18fc4ce4ca38a521bf2650cc911325327e41589a2993b04cc08881609937055407e8146993300940ae849301dd325e4cf8993089227b422e88e9004a2c9264ac11104e1321664b824715ca32144cf88b7110a217c64a8681193226742f381e10d820bdc06b868502360a140b08173092200a40d44c99848e2b941068c85133e22dc44281751916268c33f8c92992f091c5728135192b091c57288b7110a08340ba8c8b13460bf417c81e1133a0a24649c701134132462f584810d81323e1418287012d323629886f6990b091c106817515ca221445b8c851346322e37a86f707ba050c02f4c89827609da643c40513293216123882a99070fe4339482b8e0e1bfc4ce89a103c20a2417b461f8c2620aa30ec61d0086187a640c8b710be1c243718c6f132d20b634e882c981b30342bf4c7f82f2083263ecc7d0d421a9c4d94c7d927e1a7c4a74c7b926e1a9c4ab4c798d321a6c49f4c7793be1a7c4d54c758142116c2184c7386a20f341ed866e98e30b0c51444ed89da13ac0224c6f89ce13a40224c6d8082010c14f4c6b88962f3a634c2b9015a083a633c3b507f5319631f841d00bd28fe3528a3e8a831a942a0857c95af006456b4c638c7e318616386f498bf075c31f867297ab117c2018bd498bb0b3437b4a57861a295c2b18a35102d293602f8a4d18b714cc37b4c5398a6159262cc89300bd223e44788690015315e2b28c5595be061a629ca8703d9310e19a8c2f8b3e3012615c303073130162be8a3195fa158a3aec67d146210b22b6cc4311a630bc05f84d3118615b446587090e3e236c61988ce86770cec39587a4814b012c052875710121d72416c62d0afd1ef63da8751905a1d44025456d985e1364621856d084e134c25c80bf11a6230c4f6841d0f79298e10b8a63180a229a5bbc41316cf2a3c2b447bd918e167445b84010d3201b40358069009a00cc42780370e12236c39188af16ce226c3de8c2b16ee) (ReplayFast.packedGroup 6 0xd5a5cdc69d173533466688cd78c06275a66ac6290bf5334e09f810099a3158c4eb4ccd8c06158a662c5631011314e300860313a12b0e4ef894f0d4a160255fc05700a614e2502c6c312cd225e0a180bc911b0c5c1bf4887911a221a44ac143018116f62d985bd13a500ae034802a912723b40508940911b22344d3845d11dd224605b820e911b115423788ea911720fc22a887891131f6c25e883e910f27244d7845711ed2216494892508aa24c2441c0410201220600d80190b2d10ae21581fe90ff1684629487d8896281239ac44d0e6921ee34e8ac2801721ac005487990c221f243bc85f10f521ce42d887890df215c43b486390de21ca41fc865107d20964368824903b21c440e481b90ba206a40cc8551031205e42888169013219c40447ff90a61ffa3f1c8590fc51f6e43187da90970abc55f405f909e017a3cdc84d0f3500560068014805700340154027801a009a014c00d0051008e030802280430184010405f9096017a003c00700bd0016002805e80172244005487d910e002a43dc885001521e6440800a90ef21f40054873912a002a41fc88b00152096449800a903b225c005481b9106002a40cc87b0015205e43b800a9013223400547ff90f2002a3f1c87f00151f6e444800a8f3721cc005405580aa002a029c0530015006e00d800a803300640054015802a002a02bc0570015005e00b800a80631e6c01847798f361de23a1c7db0e85012e404804a8e9720243a5474190121d023e9c81d0ffd1cfe40e873e8eaf20943ab479d907e1f4a3b2c79d0ec91f5e3f187d68f9f1f8c3e7467d903619f240ac8190cf91d5e40a867c8e9f205c33e404b8eae012a018c74f00611d2e3a5803099831a940fd4a5d8d4a2972156c62d05591b862dc86e096bf167c5af4b43800e2d0a1e4c6a3079131ce00d8c729877169461d4b61846e2d8261ec00718792d2600d8b4898eb1a9c63a4b3780da2cda65bc265198931c600d8c7098d309246344cb18b42159252ac01b14a9073603281cc829b018c0a6414f80c6053a0e5c06503950f9603383e487d3019c1f443e780ce0f9a517c6c5145d319e0378c6695e7006c5794b4580262d1259ec01316790d5e00d835686a3006c1a8435580360d521a9c01b06a50cae009832a8057005401543fb80de0fea1ffc06f07fd0ff603783fc8123003c0484095801e0252049c00f0125025e007809683cb01b40f241e380da078a0f3c06d03cd28363868a0c82bf01ac0af416580d60592013c015004d00a600a802882c301ac0b04a29803628a205dc017017502f600b80bc82fb00640be40c1802e0302193c013064d0266007809882c701ac0b14181803206020bfc01902fd0cb6009832c8653004c194432f80260cba0b9c01102e505be008816e82e300440b8416d802205b264ec06b1939327e0078cc098570eac6154b5580262d52640c45d17b92e5e09184f91633010c15149f98e12265a3c5c02501dd0d8e1b18885116e0ac4159805f0f1627e40f08b190ba219cc1e6858e906705742ae48238ab2154c0ae849e8f170d8c157893d056a268c3508885116e0ac4159805f054a266c4fc81e11066085c130825f05d60b8c4cf88e90dfe1c244d0899707e22e5c412878b104607f405089930a3a15642ad84e9089232dc35b4b978dfe26843188709132e1a8445b885f1086320456484e90ab21b245cb4c818dfe26846408675032e06da419c9f903c2266c1b182b51346221445b82b10566017c42f8833132e0fc464f8cb1133e18c465b86ff13420a2456482ff0cea19c4371815d0bd228a41ee84d30a9a23a44bf8995087e11c44c983350a16101460548338e121c0c4194cb7916e217c2cc859d148e187c4cc4cb1850e056c17f4c9f83c2098434085e70d82291c3428495092200a40d481b302e5325e0ab82fe96370f741e78672948f19b41e8867493f30d8c15a89a3133a1c1c3808833933e19fc4d0482d804a0e12415c59b10590d8e1b1882b03c226744fc8833133d27e62d7871319a22662419c82b03c226741b1859904c219fc36086811342266438c85b1132e12444bf482b93f20d8c41589990d02267c419897f0b76267455a8cd290670d8c2cc882b13321a044cf89f9110a22dc41989a30e0e1bfc3848a47133920ce41589990d02267c4fc8885116e1bd432086430dee32c402f899d0a4a327a415c9f906c6166444288b71056267c2da85af12fe267455a8c97134520ae4fc83630b32221445b8261105620cc33f86c105fa25fc4d08cb70b62268c4ce87031636265a4fcc99b06c63334340899f13f232c4669c9a30dfe334634389a099631a044cf8885116e1bd431f863d0dee017c292899719621c5414489a0999b33344bf836313321674415899e999f016c3254ccd86c616a42cf899f19971a044cc480f827e09da403c80f100d32de321864100be04e437b4ca5804a03c2642c169035120ce4bf8599116e098434086c11332163c2d8899d03c219b433982fd0aa20f34633482b84c232446628cb713251dfe412877e900b20cc402481382220be23e3c13304e11df609f827086c7321449e88b710be1df44bf8363133e1a6c3e3882b0e0e1bfc384821704be26744d0899711d207841448ca508e20bec37186b702b6055426985450a9a20841388995020620cc36580751026110433e8cc9880a)) (q (ReplayFast.packedGroup 6 0x21ac43186370d0e223c2ce886691130afc00180010dee13ec292852f0a66050c09c886510c2399c40b867f0d0a1a0c431881910be22246fa4dd18b663742733c00f001a098c0734e579c9a395c732c2bf0ded37fe02c8dfe9cc716742bf4e578006000429785331cc93936731863f1cce398c31f82bd0c86393472b800300021b144318e6b0fc5395e42b80030002002c433888f0b36397a726c00300021bdc72b88770d061a2472688249caf000c00084030802395a726c00300023932733c0030002399c0054e6b856a30fa733c0030002399c734c68710c5399e389868110d939963ed840510c1398e02f83dd1bfa1bda730c28304dd397e3528629155539760de81e49cb7120c2204e5984be338272bc8790a521f6a72ac71300153936726800a826304c42184e5382ee07540e24e518c86017a727c175056e084a726c71310c5392e363872e9c93288c0fd4e478e2e218a722c2a903f535d63668d749c8716dc71a4e41887a156a71fc8691a960d1c32c83809c7b1bfc4314e3b8e12219271cc72310c938de15d8ab49c6b08d42b287e50fde28d45bd8785104e07c420686b69c6728f45cd4e3182ba0bf2717cb93102d388600680111c4138b61fc83869c57148c5244e29801e00340a9814101cd389e37a86f70c7e18f4712c52500bd37be6f68def02c5388e6a888789c4307840d44e1f8c7e18f402f4e1d8e2a219270dc58f0b2a18ec0be4d459a8a07c270cc7250015385e38888709c2b000c00085cd0bce223c5b287fe8fd31fa441a4e138dea14cc29882bd00bd3546007800d1aa13846380800a9c1f145425983c5159d383613e86e09b3b36740654e0b8fca158a5e5c40108a201fc5e58bdc9c131a9c5194e0781e203b409a81629adb0e0c6b683869c0b0c345bb4e038f2207fa700c3350a8137fe02d86489bfb0ad442c4dfb856a1bda6f3cde716fd37e609e84b69bef2dec4174df5889610045ee8a2d170d37ce388885a9be30f5425a4def826e1bda6f6c13902c52dfe3518b7e9bd7010401f86249bd31a8c2188de7986216026f2caf906d10b7605086a3066a16b400f8c750f9a1f443b987650f22062406682dd0401378e2f283869bc31fcc2c04ddf8f2219f26bfc40108a235fa6eec27d03d930760ff8c1d082d376e200845100fe2bd420b4dd987f20e126ebc30106ad37561fc855c9ba71fcc2bf42ad8b3632c443f87e504fa296c511857f03fe07ec09682ac9ba32f145b44dcf8272057a188c3a10621373618684031b972f142b14a1d943a256a6e4c8c3000a20fa6e3c4b3096e048c1d6804482631cac09843c5827602ea098c3c50262281a6e2c179049e06926e1c0250705370600380169b7f05740784327864e15e26dec40516f536ee238845b135d36e62fe85649b6f142c4d44db596f636ce3bd81f09b630fdc2ae4daf86020c9a6d6c1df05f536ae20184a69b5301c40484da783be19c25a5c5151695290e52181ee9b4b113c6944da38b5e243a6d0cac50191367e03f80ca9b3b1d943e84ccb8d06332a6cdc2f9037236660d681e49a2705746894a7994f20622689c2491a25365e5f384169b2b05742ab4d93845e2d8a6c8c401120d363e1b68301065136362d98b689b17155c2ae83cf07f9186e290851d1a41186630c861a9b13057412482f8817f3624035806f017e15725f8c15d08fe2fc25a5cb4b09a6361c2598155020201d45674d8980d601bc2ad4d8789a614542ab4d858bfe158a6c1c4bf0825360611a822d12f135fe03f84169afb11ec5084d7b86060eac1944d79866a0d926bbc403082530a62008c289aeb10143974d73880210b26b8c5d315b135be2408a109adb0f341ff4d699ad212ba6b5c01f06cd35a609f84b4829b0534025876c9acf05ec2cb4d658136032a6b1c11300e602426b0c5c915b1357e09c85389abb0ea41fd4d5b9146001400388189ab311544d945e1898e17826abc2491a1135560ef86749aa718c44ed4d51816203b26a7c4851a193536609882a9a97173c56c4d498a0234a26a3c62b138d35163c08a351a29350e13184850d8202c4221820f0422162c15b817e9a83008c0c34d3f880226ca69ec7e50ac934ee51a85649a7302c469a4d379a66111c2938d209a6b120c1a384429a670d3c6904d3180c201940c54d2f8c562742696c30d083534ae24083869a5310042174d2788021d5a692c08103dd348e09c82fa9a43001c00280189a3f007c1b54d1d87aa30aa68dc1b102d9103e20785689a33032c3b287fa950f2a1c0f84d1780fe2a345c34d158b722962689c0b101d52e1e2318b869a2323243a34d0f8b7e261a686c0b10881342e307866a9a1302c41074d07849625c2682cd05132e11344c24d058896114c4bf4d0384c6009a680c31f060d33fe2cc856499fb270c4d484fd136d22fe45f8007000a1f6a67dc9d70d3e26a2262c4c5061e104a67cc997132a13f44c94cf799ee08e411888fc99ef240c11a891e99eb33d41148235123533d647e821f11fd33ce365895899e333c467989b50a16269a679c4ff0a022692678c9cd136613f44e04cef939212f44de4ced8a6214cc0034ceb879e0f641c24ce999d223fc11e88e099d308ac11488dc99cf180c4a24ce5827e040a610c23d1841338e4eb85b71231338609c816099bf173c2c74cdd87b20f541834cdb8036005c2214cd987b2) (ReplayFast.packedGroup 6 0xf440af855a9d5306fc0bf4ea7838205fa752c24902ba0bd2751c09b15c93a860bf82149d3f209c51e86970afd3a6e15d86f49d3301fc40b4e4787820fa2712c8570df1385e3458e46973b05245ce4df387921d1a6f7c8951041339625c8552912b1b1439748578a46389242ac45117b90a06001800108d2113c42888791d32147c74d403d807a2154140885b00060004345868510ae218a427c4030982105201ec84f10ca00f46f98870807b0a044278e171bde003c01e8851001a225407386bd01d122560008ce5112937be01c8dee9c2f00040018e169c7303f413b4895818222540a086f699cb000c000803d10a233942428e17904a0a0442d884f1c713396672803d10a202bc006800f01d204dc099827710b137b601c800f001a11e40748ded0881339642788650502216c6728e169d2f17442c84ce58002000c74b85290a62017c01c8ce50fc60b1c13b4e9d8e4639f274bc84f10ca0a0442d87251d39215e38b8824909f00f4428828110b6000c000885710f2213c4318e9710e2147c74c871b1d3b21ac74dce1f0de539463208e509d3311fc007800d02a602bc0744e978502216c0008003109e1c144314e95843239c2427c28110b6213c746c8710e1639f633f886c9c5311fc2204e0f83860b4a427c03d10a20004001885710f211fc28f86f30dee070c33f88251c1e213c06a80af1cfa156a427c47f109e003c00680e9088a054c5144e0f807a214400080030502216c7148e1f0e42002a42bce8d0cfe000c00088630d8a0a0442d827d1c1e217c20088569d271a9c10c82a7014607f2692c27b1a4914462da8a5886671444199842c9d2308646ee4e8f8d0e391a746c28100060004412885b0e421c2c4358e4d90e22ede5db88589c1f00f442880030002101c2458e7510c6383c26787db0d8e1014140885b04fa215e42b86a71c3b086455b81ec9c1f004c0078424807b0004001828110b6215c10c8e0f104a3934432869b10b6000c00087210e161c5c4358871007a218a5dbce2b18c6017c1648e1c807b000c000803d0fb61a2442f807f08061b346da4a8d951a105201ec51909a6000c01e86f30c7a2eda745c2a304e13a2636688149cfb0f4402f4e4d80060004707882505021c8c42d4c8189fa3202707c28110b60004001867f10c6383c38e88649be70a046f94e3f80fe2bd62288af51711383e42b8e0f10c20284140885b0432000c000867f0d021a0c431886710be09f403f84511c9a2f2c0f784fb0f062a4c3b18b89019212e40a485569c1f030c001800108fa1a0c42f8e3f097219fc43184c11c1e1f6a71fc28110b60004001867f10c609f442b821900fe07bc3c18a931cfa000c000888910361c6c4358d2d8bca38fa444c4671a590a060018001050221b44448e878cfe218a742c07f1b692f6620184511712142c5ec4b5996b207c26a2c07f1a8922260008003050221b44448e838d0621da444c28110da222473ec68110cd38b623e844091130004001828110da1a1440c888910e2215c71687ef0f0a39f43ff821b03e201fc4288e570e06219273ec00300020984720ce3d1c2138b60008003050221b444488711c5a21441318e4110ba0c3468a88531c7a002c30485b10ac5395e24a8e569c83098c0018001092e384471dc5e50d8138b642b800100060a044368685103222244388e3b10d239043ff8d151036174c009800d0e061c04432886b092238b2720c003000209842ea8e211c2138ee380886b1c76214c1308e3d8bce388271dc07f043a1a842d081f10f021dec51e8a230afe1ba40fd484d82fa165a140c88910e20004001828110aa1a2c71e428190ae22244388003000238ec1408e3c8c6b18d43a84281800600043ff82811cf91e5e383800a85031bfc14043a787a6165a140c21f0d42000400188630b6e1c24383886510d60e9c35b882115962b4c3f581f1050207b21d3c68910be11a4428815d1c810a0608582d7109a0a043cb874d074e15a271dc88910e21bfc71d4e7788021cba71fc013001a0fe423d8386881f103c3974e3b90ae087c42c888910e21a84001800110c60a2473b88170e0e21ac344885f1d0638fc2698e3a9c7f01fc234800300021b8c34385fd10ce1b246da840110f22dbc009800d000600042cc85b50b3a38fc40d4e8390be01fc00180010fb61b2c2018db49d0303cc1384e7f95a62e4a3cac2810e961e5273ec68710cd39de444887104be39dc71d4e7b907207ea73cc2b1030139de42c8289001e0034000815d1b7e0be4073847f05660302720c013001e003400180010892113c23280e910f2206c1fc8e4106fd39d600080031ce71a2443b4e718e5e39be3c481fa9caf098c6df4e4d8006000423e84950922218440b885d061a376a557caaf03dd36fe007800d1b7d37f624a8dbe911337f44444c4f8eae313a444c8890de9316e17585569427028c21748899c9a222442a82bf0dee04fc50988589113000c0008e4d057e222462d88789113215c7268e571111399e29784ae9c3b149437b4889884e000c0008889104a087c34d82bf0072003c006803d1cce21440a886f70a4a14bc0a1888b01ce097c3ff8e1d10c61a1c344886709e216dc35b882115962b4c2b281ed0bfa39b613c86e29ccf000c0008889104a0afc37b845d043e1a6c001800109f6149464088650f9e20a435b871f0e2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c01c8013001a000c0008ead0e1221ac43283f90b9e1a2c1c38819090e124c42f8817080208dc03f86c91b69017e01e80030002017c288886510a62094756872310d638dc43945118a2200e202fc03900be144673e803d00060004756851110d6389c439405f807a214421380030002219442988251d5a1c8c02f886b10e609241238b270576225c37a82150c7e05fa007c003000200e4739885d1d76219c001800110a620942da88510d320c342008039050200f400782170d6e208454484170a2221cc34582491d322062288cead10d61c2c3918871176e2192007c0030002214c4128ead10d6017c432800f10b61c2c726400f80060004429882500be3aec43385b510a21a64186840100720a043458819001e205c11b807f0d6e00465848416801f000400180390d1620644328853104a3ab44358ebb10ce16d442886990502003c006815d01ce00443ff823514fe1442008c03d001a00440f0819f04160bf2288cebb10ce000c00088530a22209202fc00300021c8c384805e90a719fc01c405f90e6017c438403980060004431803910b61c5c38e886d10ca215c244849110be214c42e48578002000c431803910b61c5c436885710ba3a0c429c003000200f4431803910b61c5c4368853049e1ffc122881904a2205c42882811d76219c434c40110b301fc77548578002000c431803910b61c74432871710da1c6c4358013001a3b92429c0010006218c01c885b0e3a2194382885910e100e6000800310c621441408ebb10ce00f401c88710dfe1c04381886d10d62194341824b1c82395c42f86850ffe205c200881900fe3bac40d803b892238ea01cc03d0006000401d800b1d5a21b41258685007100ee42988651c4e00f201cc85310ca00f415d8851084e00ec01c8001041e215c15082f91b1204d405e4853807a0aec000800310c61c5438c886d10d6092c71e820d1ca2083a428c03d0006000443c885110ca214c435886910c61c5438e870310da21cc438824b0576305c70f86f490d30004001887910a221944348e9d10b521a6000800310f2214c435885110ca00f433f88250e1221c459385331c3e384a429c85110ca00f400180010e3e1c94386886d10e621c4125805e90a300f4001800110a2002c756886d0cfe218c38d87011dad214601e8003000221444398eb1000600044288873007a2a1c4298247182e003400881e1033e05d471e882510d2218c37f88711c3e3892434c00300022144439803d150e214c12381e105fa0524107809b001a38f441288691c4216645f8881705021a2c344881910be08dc35b807f1b41305e01e82b90172083a543c003000221440c18a87104a305c6968870982f000c000885110e600f428f82bb182e3a8470f86f89a5b000c000800d007a21cc5f88817047a3aec43385b705021bfc34a88630d6e1a2c3448821103239fc42f4c17800600044288873007a147c60b4a8780060004006803d10a221cc5f8881708fa34b412586850d8220641198a8690a33aec433800300022144431871710da1a0c23e8d2d10be1a1442e881904fa35443ff8dbf845a1b826a8c03d049e21862f386c090a33a346478e2b1d5d0a0601e8003000211246f6885110c220946df88791aa2092442d87170e421c8c385886310d6219443882811ce936fe001800110c2209422788771cea218c38b8ed310e521866f68851089200f4001800104a21a0c76186c10cfe217c43088630896388c432881b1b7e179442d8eab8e36002a6f6c449007a000c00080c31bda217c228846708d2118c43c881b10da21947748d2d00163aac439867f10c61c0475c4eab8006000400582d70e1e21c428f8eaa9bdb37b4341886c9bdb0004001868910c637b401e845d0e2e1bfc43c8ed79d7221ca711c449007a000c0008467089a388c4284ed39bda00f400180010d06209422e885104923b4a6f6c03d000600044328683104a222c23788511dae02c41248dec9de304ec05e4eef8cb21562776c5d115c53bae1868a911a293ba62e98013001a0d1c24083829dcf0d4c2234ee19d76004c0068ee09dcb0fe46f14ee38f3215f2770c37f07060fe42f74ea1807a016405c8ea09dbf02e410a4e518dea1bdc0a18e509dbb17a47104e41800600047204edb855e30fa02fc03d05762c9c02f8143041d017e01e82bb164e083437a81c100bd3b6656585689daf3b5c01e4ed3891636fa70ac4051da52a1e00080030d0a206442e8e57102e1a0c42f807f150e000c000868310be3aec433830d0b3238546c2800a9daf11e46a84eaf9d5e00f276acecb10413b4e285842e9da30fc43354ecf8296032242cc85910af00f416286f5041a1bdc0e088569d9b1f24765cacb14b13b263188c0a9d8f0b1437a4ec5880a13f42174ec3807a12146a84ea7866a37a2728ce511d4d017e1ee805e9d830c3475fc4c7179d352634f8d489b8b17546e24869807a1a5c34a886910e20aec63f4ebb80060004343868110c6209475d8e549d7b0f5c1cc4ebb8006000434088250d0e218c01e87170e2a1bfc439886510e2389e15d8e269d7321c475bc2bb191d3ad612480b115c93ace058847f159d3ac615788589d5f0b2c166805e9d5b00f400180010e421c1c38f887310e2219459382bb10ae149428f86f50382083410a824901793aae01e80390de61bdc0e18649059a) (ReplayFast.packedGroup 6 0x32c43f68a93006611242478485116e3b0445d4033806e014403488d7006a226c05f88c300de00cc131871d115d01be341803680db3c2c46740698d0a00da028c67f006d013e01b86031e1101360be8590806f234c5cc88db006e16642d787c3114500de4698037017e310201bc8d3017e230c6128b9911b602fc461806f00da013c0268051006e232c53386370b9e174433886f51166227c2fe846b0d121a2c45b8d5b170a22bc71b8b91114e1a6c71a4037817e230c01b84610d1222da01bc69710ea2084413881f159628f457f8a63116615ec34488b70abe15b4037806d00d200dc20e8a6d0662127419f857d065a189c1c386710bd217f46004a6d80de01a45f14a6390ea2084565868914b222da43acb9911b602fc46187e714c6308a01ac035119629b443a85990b36228e59b88ce90eb2e6446d80bf1186228c53688d70e2a234c3f787370e321c7446788af166e21d42f385e5114e227c4598227185929b64518a35104e00d446580bf118619fc469846f0b3a29b43f348a39146233c5b188d70c0633fc59b4bbd856a1bd25b1c6890abe2ef42b680bf118622dc2318bbd006a232c33f88d314da167434b86b710422b4c2b2804f009a01442fe86e30d1609e45b18d5a977b22dc45188cf11ae2ef43018b370b32179475d8562966f157c59b4bbd817e2ef2600ccb1113d29a62cd8cae914700d4465859b16d1127645d8401066202fc461804f009a014445d8357085a0c1474e4035817e230c01a88b31146234c24e85cf1849127645188d314d200d44598b9911b6030c2af80bf1186127431b8c249147228c779449d817e01bc03480370b1e2b641a0849d065a0e1a451ca69006a22cc5cc88db017e230c60088d31146227c2eb8a67184930062af806f00d200dc2e9841d1e0a0e1a451ca69116e00d445985b711461fbc3c28b5694d300d44598b9911b602fc461806f00da1a0c469871f14d2233a451cb9911b601bc0368b690aca233c2fe86370b9e19ba01ac0bf11863c3c4678c011e22234c78788cf1e1a2e6446d8875114e228c01a889f003e00d444f8c5516d100d62af806d00d200d42ea826103521a140b94f11817e230c6128f0f9732236c5d188d30c6e3c34037806d0ce6174444f823d003e3154036806f1732236c31b86710bfa1594786cb9911b616d42d888d31746233a785c0bf11861c7c38c88d31e1319fc46b4b8185762d32451c21d04562e044514b178c6e2c5a207c40f03e12e665cc88d3176702fc5d94ac783fe2b1c0c34f07880a1d72048c00901212e6605f88c30cfe2e62782c38506020cb2781c0bd1c49375e6f18dd7070935262258d489e0305cc0d44eff860a0d4a722c6a11c893bf6202850b16fd01ae19a8a0a806701ac034803301e203bc03880969df705fc1094ef990423bde30187ea9deb1d940654ef38d0a228a774c681118d28ce111807f04fa2abc5194513813e144c2174ee5848e31fa519c2a914652f5e5eb87e493fb172c4fe4ee196da1f9a76ec5c50c9902fe20e80be9daf043c0f74193842a064c1074ed395962e82761c0ff04e93aee18688b29d732f9c4274eb181be0262757c45918293a7627d84fd1d393ab63fa85849d43100460a4b398b622ce274ec4af117d3a6607f84b4971701b40358b8a855b1a941564e8d843621fa741c5631cfb2b2c3e44e7789822dda73ac72f0f1228ca72bc6c90e5d394673b88209c9b03c4077807101812f8e5f1837e9c830e146eb83869c7b07843364e2f8bfe17ea215c6a708551cee40f8a230d4e07fc05081fb025a209c3b983350ea21cec6a046778cee1602713cb9b12cd38961088ea9041d388e00480929c430a2c14680449c3f296c2be4b8988a22e22667c1c3199e0b52709c45b18292ce62ff8b389be314ac07d84b29bdb0eec09180449b8f18e428e83de9b83100c2328a009b430fe424385529b1317440bb85909aa32b746998d2d1a6f14cc7324d338c860af437a4d2d914e0014003886e9a43078433a4cdb98de25ec38589ea98df1bfc38b897c982f163c1a0801a976f37c42594b9d9136001c002881696e31a9c3ae4b47843207ea428c921125e21444924ac98c52302a55fc6f7112e08523e1c7c316e100060008dc68c37000430d4a998002370230cc0010c312a360008d32950f00046904a2b800234da02ac00100a922060008abe80a7000402940178002005a02bc00100ad0066000801890e3000466d401b8002006a436c001110113b600084ec8c3f000430f486b800231ba433c001168d21960008ac890bf000454c485d800228aa022c0010089216e091811704e50ab610d82ac90af1c7c41f48538e3e002a428c5a50c5230523edc48d01d1144608a81008503046417d405f823a058201ec3f90b9e0e0201cc42f173a0322009c4b91519003e12382af18fd003615d8003848e084a000c001000600f4007805f10e2214c4128ead0e1621ac439800d048e3b72006c001000600e402f887110a620943458819001e1c244328ead10d60fe475d8867001a223c2ce88510d3e109c14087ff046a1f9c413881f147a2bfc0098ee1066233642be85530dce138c269842d10be100c3ed40138002000c01c805f10e2214c412868b10323aec433800d111e167414082350fce2084569870910ca003c24384931c5e217a006c0391cfa214402f88710d3e)) (q (ReplayFast.packedGroup 6 0x341c31e83d113c6300401c88f9092a156c0ae897b0432387c3f28a231981387e6c68b39122e32dc4c740398802028403f8451043a38243c4878f15121d8c3e78415097200e270ac67f1c070b244b24aaf955e38226d2c67f0a46051468382c712c93526341867f13422cfc4d8840113ba1a044ea88a70dea1bdc31385230a4a14644df8d070c7e278c2cd86cd1555341e0198007000a218a67fc03309f61a0c33f89a1136210044ee868113aa083410a824f0d7a1aec1288917004e23e444b85a11c2600244c7835718830e0c1c283b106592cfe67f8c8e914f19fc4538b3f13ba1a94600c8d312992cfe45388c70cf21a0c3408c01188214c468386a519fe1bcc31e83db07ae314c21f844909022cfc6a487191339352662984c71a922d7c6c4c71913a1352649d82bb0e3a25a259fc4490d061a044cb89c3167e2d7c25c84c1095e26d2683cc01188214c44538cff0de6271431e8bf6988330044538c411a0e25d415f82bd11b5341e4538c01188233fc38e89c499ff00cc23e851f08821bcc21f8caf828228a2620cc410d4a32bc69682c7126d32be15f81410a6624e4220847d0e3a250a620c033059a0b2c05f8007000a21c454c86bd0421300645388c713561a9449f82c512ad229e45388d78dee0f7437a48a7914e235c6004c35804a06a2612c025034d30860e08a86957f02e422048d78d4a1a0c340867f0d0a1bd437b88d7135224fc4c989b1124a2afc0e08603150e050c107824f04a2242461288ea950f00cc5434abf80661a1446b89250cfe26c434189930d4a24fc34089a90dee1bd41068215049e09440a18909157e23ac2d0800516b618fc62948d78dee1bd435286830d0219fc3428c230c7e070461089d5134224cc4a689e30b3608342ff824f04a2235c48b4c218dea070431f86a50d061a043428c2118a627444ce892f129208341278251122623d4612c5a116b5308e019853319da00146968019002e0852610cc8f0dea1a940e087191286083438d8d069803229c33f89ab13ba1bd464786f7138a14cc46d863f17ef1c644ec4b6381e609da453c6f50d4e1a8c4a38b63114e1bdc5fb89d90c7e236c2928143138a083c125871d12e92fde35188a716c61a9c4a386f70e32271429288db03820834125871b12e90ab630482ac97c7169c72f4bad8466351216ec45b05b9191e10e8e088c8b1a745d644f38c8a017432344ef89de010427942dd84420b725e5c5a91d5d2ece10e8bca829b018c0a645138d3e144a199c69f06652e8e2df8c20973318ec6c44b91889e2eea5c7c69f1c292e2e34c8da4970b091c7274b6987a63bfa1e2c07507892d8e4638b1f07ba1bda59bc30906f92c7e37a88c78d461a9c463894715af0b144af4a6387060f341c348db80660014003888e918f1a9c21388c711b619043218ad71a59236e34286a7118e246c341893d0d022514453842711b6298c56bc2c918f5298e46180bf057a164449c85d50ba609f447f8dbf1275236e35388a714ce252437986a70a461c644a148c7914e0b3415d82cb058a231c56b88db0d0a298c48e4ad780660b2c16686411196001405f86bb15320842531c681118629b4531895c94db1a0c4aa4a678de617341ec858e94c7298c53385cd0e36244a531c27d045a1b8438d8a630b1e17342e9898a91b722dc32088db14cf163c531c3d90de5236e320868112e61a0c4b588a70cf216642e986f312d2148c296830d089a25c42f08b76916f00cc002800710e5229e35186a70d3222bc45388b70cfe277446980330cfe1a14499868313421a044ea820f041a31fc0bd89170dea190431b8a8713c602b42ff85b311af2d6c47c48d3858a2592467cb1f1185232e019864114aa02fc2ca48c7806605e42ea88c6916f1a6435388af11a622da463cae314aa165245bc6990d4e22bc45386a313b6279c45b868b12621a1c10688ab1b02232a45dc0751de122de0198d3305762c9c107820d0dea050c3208a86914f1a6435388af0d46109c45d89db13ce1a1c344868b13a6267c49888b7131a231c13c88cf1156229c4b182c504e2085409d8c350179233e343868b1262085c4b182c5119522de34c8217116e233c469c2c512c5233e34c86870d1624c435189db1197274c37a863713c216f45b487ef0f0a07b413c826f12c522de01986990d46276c48a88ab0bae16542c88a55059a22da463c2170d32109c18686e11bb6229c47b48c380660014003886c917700cc34c86a7115e1a8c33c86810d0619fc122824f0d7a1aec12889d513422774499891711f2009c2288b5700fe1e0c7758a93131e105c1848383116e0b341028a550b2122de01986f70dea29542c688b382860852457c94d0cfe252a455c91502f2276a453c251049a242434c8914817f00cc56b4069934227ac6a489b0806701a405f88c300662fda3e1c7650f8901a603488d3006700cc774406d8302069a034c069115622bc03687c2914708fc15d820c913f131c635489b843207b23d4c3651c3e1ea243ac7af06c91f0e5d988da8adb0b14106449d81623892215c0b10486084220ec0b104923bea034c06911ad01be004810080db0a245c540698066231c05f8b8f1185014603f821d03dd013e2158bdc806f380c3fd4035843607fa019c04f006e00d444d8b9911b602fc461805111ae01b45d18b370bce1794465889f1166) (ReplayFast.packedGroup 6 0x3cde15e85231ab53cd649484c10f52249c28a89249e6705142c8858f1e630f6405f4f2f925e18ac49a4f29866a18c46024f238d760bda741c26f1239340e20086730ce216642f285fd124211341868e8316fd3036125820c96472d8c48e4b1f87ba149431f8d5a8f53109c342867f12661a0449586830aa21ea44908b23163e3cb41ee8d5b1e4624b4681859b126a18fc4974b1f8d0a1a04341867f126615443d48921164613ec2138923163e189c1ee8d5b037a070c791892d0d46340c49a85190c7e249c4978c530d8a130438d891f1e3e0bdc13c8c0d0db13c7e35184010496098c48d88df08a22f74618857e9a0700cc24887050e02247c49785e507f238ec1318261004e375a591c0330922149409c8b23126a1c14380891f125e37542f283f91c76098c78f4b1f80661a143d489210922154433f89330d06248c58f892d1e5a14945918f29126a0cc43828701123e24bc2f283f91c76340c1c24f2d8d0a19fc4998f2d126a148c37a8d5b03760af448f871b125e17946414f2d806612443828701123e24bc2f28e3b1906098c13081d9004e33ac6ad4f298922100429289350e0a1c0448f892f1c76092c131891b11be1144793c0a11bd12c7e01984910d0a19fc49986830d023cb42e983d9068216443608b1f0a4a04e459189350e0a1c0448f892f04c637541fc8027167a378a58fc6850cfe24cc6ad80bf03721bd449a8701190624ba3d4c55109f61a0c3428923080219fc49986811256113418687a91e4e3cac4968b1f1e5a0cc4794842c9e5b1a1433f89330b1e165c2e6892f0e0224d42918525017e1bd258fc6850d3e2c7c49a4f2b861a11342008b7f1e53311c3e44f27861a113427d84010c4e3c9c60a892c9e4f0f747918d5b0a36249c2608bcf0f8228d46664f238c76190c4978f198e0224d2591c525028a04e449a87050e02247c591892e8f531544342867f12661a0449585b90b3e16c447e892d125e2e643d483dd0c6e356c49a814502721c1448f8b2384c22af23d4c6850d0224ac2d8892f0b3e24b42dc88fd173216643418923061a113427d84010cfe24cc571858f12360cc41ec86a7085a356c3e4851b1512249c26084128aa300cc342867f12661a0c491868112563c6449a87050e02247c4978f2112421ea478e892d0b9a2c8c2dc88fd1c7a09840f086c10ce612542a8802905fe06a40da817296471a14340892b0d06248c33f89331e3224d4382891f0e0224bc79089211e3a24b43d485cd0b1e0cc4186844d0d3e100462387ab0f920d9c1b28431003a0f8404d867303c223f400f88df092a098c5914f1d861a113434f8401066a167c62387c90fe62dfc373857c988f2b2c54485630da6104a3d4c6810d0a24ac34189231e422484186844d0cfe24cc34f86271e3a3c9c79183e10cc2311c49683350b3e1ea2623c6810d0a24ac34189231e422484186867f126618ec6ad860302aa0bf4131826111be23f42dc8c471a3d3c8e019869f0d0a19fc49986c31e3a1a04495868312463c84490830d089a3c8c35c84950d7a00a479481550ab20be425c8279179e1efc41a8ba69e53248479386271ab6308431d81bd034e24b459983351e493c9e3138639125a0cd42cf8f258c063012791c30d089a156c2a9815509722f3c3dd8a5b1e4a356c31c8f229e4b18ec791c92d066a167c3224f21806617941fc84911c76154c13182611e3f009c6f1838506022cf278ec6850cfe24cc34189230d0224ac0e18f1d1ab60acc48e4f1d8c4e18e41e8892d0c063c744908c43861a310a78ec4911c760bae175855a9e3710042268b5e9e2717947894f198d0a19fc49986f70de63c44497871b1e2f247c78ac2b512393c4e248837c9e23070c342863d1e1f356c164891c9e1b25844ae890112be22a415689369e1705041674f09896e12bc08b81009e0b10fc77fcecf08813bce01f84f89de32584304895c9dd301d40804ecf80661bdc65786f29d83167c2cd898a9d7700cc0028a988bc317844cb84c113693abe055809701e13a7676587aa9c070eb41cc4da59b4a12dc2578117076613e26d2c3cb07520ffa6a4cb55096e12bc08b83b709f133fe0578440980305d41064bbb80fe08bc767416582c6059408c802501d9234e33f8c011396277434089d50d0a24cc34189a1114e33fc46986f50dee0f7431f84fb1b4a341c4d88143027214bc09f8401089626fc25d86cd0e6a263c6a4867d102a1e145498b87177623e403c849703da085c0754d4984f209c44b248d38d0a19fc49986a90d0227544e588d3115e1a0c4d08d490de6070c31e8e031a0d352615284fb028a3a7468385310a5a26c44df840109761b3433e87350f2235244c74e9d98c6259272fc4010cfa1e4466048d38cfe234a70fc1431841369633f86f7191a14cc6834d499982191c10d8d49122d33fe340867f13aa27744f1859b1802272c34289330d06268445386a90c5217fc6d286f50dee13ec1ee86490382387c4d88cff0802112c4578c0b1d3a0cd472f898e9d3b19fc13c826f12c9397e5d988f9196e3a3448b4e1f8dee14a44df86cd080612ec3a78815146a2a4c70f8b8711f1369633f89e3180236944e54e4f8386192271ac5311c2b0d0c21f4da58e4a25ec15a89649a9332dc47c4c018cfe277434089d50d0a24cc34189a1114e2cfc4d88d49054a369437981c31c2a))) (q (q (ReplayFast.packedGroup 6 0x356a7a3c55112623d2449787211e8e247a7a4c0330db63cd449a855112623d2448f8723125238ac4358b1f1e9a1bcc31f8f0e9e9b14942a186f11ab63d2e0e98670963f3cd449a86f7163e1bd27a4c6df1e6a24d47a386f70dea0f7431f8d5b027e09c448e4f479e6a3c5449a4f3f8dee151417d4f358aa224c4741c6ff0e0e1c243858933125e24a448f868912463a0c0ae88df08d23d1a741c0331e823a0c4968aef042e3cd4371886b03be1a24491855112620bec7a3844908ca113c490892507f23cec2ad81c31e7d3d1e34489231e823a0c49686c915de085c79a86e309a6249c201868712561544498859d0d2a280a79ac0330d0e24ac2a889310b3a1a2449185fd10ca1b6c0ad8ee1089211946ea892095df00cc7a086c90d0e24ac2a889311d0624b42ce86951e6a13ec7a386e30bfa21940ad863105f20a9457786ee9e8f00cc43585451e73077c17f4f359e823ce43718f3509a61b2c4934f398066219436d815b0ab2199c17f4f3580663d042a889310d12248c34a86e309a621ac49381df08060bfc79c82f70a9a153c1528f3b0c4e28a421f89250a163cf2741c0331e6a3a0c0ef865b10d63d12741cf350c7618e46ad81551e723a0c49085cf07f219d436e86db05f605142ac4f398066055417f82fd0dbe217c0a28cb89d071a1c4958551126216d43448923061a119434a82170d6e20845658a890ac617f47a284b909a63a0a79ac0330d0e24ac34489230aa224c434a8f350b32173c49084651e7217f436e88650cca056c17f8b73042e29fa79cc55112621a5434489231e6a173c49084650d0e24ac1868f391e763d163718f418512247279fc51d0a42356a79dc0330db6369c4354f398066166433183f70cd2217c37184b909a6153c49382ff0806085c2098b0996121ada79ac0330d0e24ac34489230aa224c42c783311e3e17f436e88650db6056c79a89250802113c79c83e107f2248418685b51e762dca79cc58f0662154449886730ab2078427d8f3311fa10b417c85b70f9e085c41486b69e6b00cc78f886502b61b6c36e85fd0b1e0cc4343892b0d12248c2a889311a962484232830d0b6a158c3f68a350f5e209c1b286b707c2085c2ac8f3305f13c7e019866d0cd6077c1fb886b10be1b8a05ac0b500a53c662fe83e10cd5375e6eb8f11806606640134d5d87963572741c4130806249a705c6b90aa5340e1fe8552989303ec0294aa584962a92591c701125d2a960a18145041d299e35d82fc8f5305d45a645518d0a15443d48f3912523cd427d8f19125e19fc49986811256180c362868312462a944928a670c4e18dc1ee863f0de224b46ad813916461b6438e8279123e0bec0f082f911fa168478f4b238d0a1ea42a883dd1e3224bc31f8d5b0a5e249c3788b23105d299e3428aa5124a15443d48f19125e1bd40a2887500661a142a887a91e7224a434189231e6a13ec78c892f0cfe24cc340892b07b20f3c533892d0e6a340c49085e50cd606bc6f5804507720df41c08497004e078438e891e954b1a142a887a91e3224bc298853310eb356c631891c8f531a1478c892f0aa21bcc78886f68aa31a1433f8933126a3d0434287a9124a382c2a847a98f5221d470586851e3224bc2408441087e0d0c6ad81351d062a9449447a99c161a1449a867f12661a0449586030d06248c49087a9125a18c434e8c2f06620cd4492843f08fa3d023d4c6810d0a24ac341892312420c3443a8e0b126a3c64497867f1266180c2e68e8312521c143d4891f124a2c2c23e8d5b088210fc3608155015e0cc4130855b11be23f41f084670b72312279dcacd06c93a0e34289350cfe1c0c49948758d0a24d433f89331e82382c34289351e3224bc33f89330d0224ac3018683124621d431381bd038618ec496869d1d0624846178331066a2494796c47d087d3a0e01986851e3224bc70586810bca0fe424885530cea219c0da8e8290eb1a1478c892f1c1624d433f89330d0224ac301868312463d143d4892508fa10fc220833110ea24b43188c2f12420fe42a985e5006619cc33581d310cd30be1868c2e90eb0cc43428f19125e19fc49986811256180c34189230b9a2e646a5834d0b2223f4490881903720c342dc80ab1676158c46f83e10fda119c43a4e0b80661a1449a8f19125e19fc49986811e7e382c318892d0b9a16442c78f331e5a01640dc8f3b0cda19cc3fb8deb0a9201140da82fb0e0a247a79dc3d90d0a14e429b834d10322bc448e4f2d8d0a19fc79689329c171a1433f89331c163cb67a086850f523cec492851d1ab5382e79f8f3509f61a1478c892f0cfe24cc340892b0c061b14341892300b23d143828703123e24a40ec87a91e5a24944908515061a249c2018e0b125a167c5af856308ce1f9446f8a8504c6057437782a505f9382e340868512561a0c491830d1e3224bc33f89330c062e642e688fd1e6616e45918e0a9e8b1a1434e86a1125a246c2e68f4382f6164279fc6850cfe24cc79f8f418e0624a279fc3dd1e6a1a1433f89330d0224ac30186c50f523cec4928d5b0a2a070c4938b23105e1b6413c8e829e7b1cbc42086ee96471a0c34289231e6a13ec33f89330d8a1e745918daa9e6b1a1433f89330d06248c2638f349e771a143d4852112493c66342867f12663c643428f390cfe24cc38c89289e731a1459f87a91249) (ReplayFast.packedGroup 6 0x8426e3c9eb19b61c4c15c82b713ca3fac223820b1fda165a623c6950d2e2b5c4ef869913661ccc47d86790482246411e8ff1088e026c05c80b70d1e10fc4eb8ce30d221a2c22489a313d63fbc104817b1d76207466d87150e2627344f2847b1b8e26441c8801f061a3eac62382f90ebe05240664fef9fde08327f8cff115521a2c66d4ff1869e02e475d817b041a1a2c7f7c23f19b53fb631c863b1d753fa64be872113c93f46339866b035e078a56bcad71fa214cc62e4fd195ae0b3434c8fd113621bdc09f828f12ad3f4656b82cd0d321a5c4d5871712da2aa40a18c990e2626b264cc6370df109061208c7e95af1a6464c82c512ae3f4464c82cb058a2b5c28f8fe9088e3fae1a6834f000a006a7f4c69712bd3f9e08d815e9fa3326416286971fa2257a7f2c007000a21e27e8c69915ae2ba464c82cb1fae3f44379853119da37247f1c723116d3f4651486410c6e3f447eccdc9000a214a7ebcfd712d9326656b86970d32085464c8fe302f62a1c32086f49933326464789aa9f9f1c5c4ee4c9982f62a1c3208c989f0305ec546844695af3f3c56b8fd9016e1bdc29482771f021e1a7f1c9c50e2a1a2c4ee4fd98d2e3f644af4fe187220f7c1d88306852f0a5c0b04ad78d2e3f6456b4e4786ce391c1b54fdf8e2627727eec24118013f667e780b71f9a3f642cb834d002d3f667e68fcf016e082c0bd8a990a621be2562cac501953f562c8817b119d3f3e7e786991faa25b47ee82cb1fb13f7634c869713563f6e7e686f49fb33aec2918fd78e46269a7eac6990d2e26ac7e68e9a9fa706ac0f24fcf8d321a5c4d58fcd1f8a255a7e5c3cd06a131ce0f18c728e673f2c34c87330162255a7e6c6410c863aea7e5cfcf1f9a3f2c39982430d320844107817b059a006405f834b12ae3f4667684469f9f1a5c34c89ab1f96090c68482cd0596236c29880b108563f34223834900313f367e582430d2e1a640548211041e0b3405f8fcd135614c422383db0de53f367e587330d3202a41218211041e0b2c16680bf12ae2a3429884469f971ccc7e4c69512cd1cce12186970d2a1a6439989b313be342421580b102f60abc1618a8d12fa110c23f8fc78e462732399c243058a15b41078d09015a02a44d5817b150e19047e2852d0f0e0a343994fc5858a1bf27e1c59d043e1ada7e0c4010d3e1d727dfc1b903c93ef613082f705f2076c08e80449f7716fc35b4fb984922b927dbc5d11a413ed615f86f49f6718c45e54fb198c61bd431e8eba9f5f05e41084fad892610ac0588d0918d22c3405f4fab852e0a540224fa984a2093c0134fa788ee10fa7d2c6970d36251a6e7c55d1b9e154a7d1c6cd12b13e86013837e9f3f0b9c37885589f3b0a1c14280449f3717244674f9985260a440224f9787161d1a7cac2af04193e4e7c9890f0b56273a7c9c59d0b6e24426f6c9d50b6e245a019c0331bd9000601980008c3700cc30d4a9980662a6230cc0330c312a360198a8c945700cc515400580660012003c033000d33b60198cec89db00cc276461f8066187a638c03318e121ae019886a968700cc5a148678066219a432c03310c92d260198b4890bf00cc42f485d8066217252ac03314a9009e0198026805300cc0144a29806628a2022c03300893e4633f89e311f2263c4bd8917092e21827c7cf8d13aa19fc4e94f8d8d0e1a044f34f8b8aa224c434789d29f130d142c94f8780662a1c00280070036164a5efc59d0ac5136e1268bde89af00cc26d84d700893e1620284fd16fd306622c8c189f0706c40b94f81822a040a7bfc24d1a113df6019800710493166019852d0a5e31627bdc6f5184208527bcc6a514b63d4a7bbc5570ab60ecc1fe4e21806638827bac43f088e120c05d4f738066011442e8395095d3dc601980070ffd32be01982110b2a32bc2c84f6f87ae12dc53e84af1edb045c7744f6b9ed61c4c38a89c69ed7272438c89e098ab1c4c38b89768efb05143be479398aa2d9216cc21b0d4a16842b487e50fde296c51187370f0a15fc2c081fb03fe06140f681f1078e04b416c810b0ea21e4a7b4c1c102f93d9e004832d008605ca7b2c03309c213940224f6389ae12d27b0cf6113d61b1c4e04f618d861b2c4df4f5f93c61b0c4f24f5d8e4a25427adc033000a001c3f14f5999b6279a7abc9510e16258a7aac5eb0d813d4e2d6858090c309844304f51866a116c3518c03186330c42194f4f8baa1642538c5d714e13d3605b82149e8f190c37e4ee982763ba27a2c34f1b8f0fc46e34c4589660eb46224f37828a3cda7a0c6ff12653cfe2e285909e6f04f42594f3581ee09d2612c5e918493c5e115891a9e2b05742ad4f0f81fe015a58fc4030e5d21d62a889311e6a24d443a89330e2e1c4c38a891f125e24a458f82bf057a38ac6ad48759e6a24d479f88750de6070c78a892f14923c3a78acf3f1e6a24d42a889310e423c5a43acf3f1e6a24d42a88931028a21d449787210e3e247c79b892890eb3cd449a8f3f1e2a15444988f35126a3cfc0a2891f0e4624a471588749e7f3cfc79a89350aa224c437b86f507ba3d1c49487230e3e247c497863f1ab604e47a0865b1e893d067a082fa9e9317a433a4f479e6a24d42a88931163e24bc390891f1cd6247279fcf35126a154449886df1e9224bc390871f123e24a47a386f70dea3cfc29283dd037a)) (q (ReplayFast.packedGroup 6 0x33b634d801318f21a544a785330a6234b463189368d2f1a5434d8013129e3e9434b8c788d3314cc2988a868d2f1c8c4a1851f1865004e34c80130d2e33b47ff5003815209aa800c2cd0a4a1bf27ffcfff0c82190c31b8fe5135a0b3438f86f70a4a269a7ffc6f50de60b2c15d82cd1fae148c7f24ced8d2e004c7ff85310a6633b405b800505963dea676cfff0a6214cc67686f5058a0b2c7ad4ced9ffe14c4299851f0c8618dc676800b0e3e37227ffcadd1ff71bdc7fcc2c505963fd61668f5a8d2f3fd434b86991356004c7fd89c5191e2c9c16589751ff21c844ec4ffd816211fc2228c8f0de60b345144ffb9fea1a5c0098723164e25d27fcc6f714920b3446d4ff78e2a27727fac0130d2e1a644d585310a66236c165851f138a3f2438f89d89fe712ec5c34feb81623f3e12482129f9318fc37a447588ea38527dcc2cb059a001a7c4c17504253a5e2eb8c469b8f131c68b4d019f9e25d266ec9c519b71c8c4ba4c478c823e225dcc43d04292d661668a2b815a084a399c6371d2d1abe1a6801a8d5b11a423288e685c30d3c63882c10586230a082cc210b29032666e89a2812b0d342cb40138d2a1a5c4ef869913661ccc06482e10026279438f8721139a25f404a80b7020a1abc04c803f0232047c35681e505f60ae40028feb0a3a371a356c17b056e3d3204ac095012e02c469c847f02ba010409084410aba14741fe401385c2032434a869713be1a644d98733002627ac66d8715139a1ab404a80971a7209240ae8bf1023e0bfc0f0802a8d5b327c0828099023e1ab2357c2471f5d1ab64b386ab855e09c2082c0b71a01004e34a82e11346032403c86af0d5a1ccc49a867900261a5417089a3019201e435786ab0e6624d434b89df0d3226cc082891916b21b8c13c811f03de02643c08d39146a264468a868713ad041634a82e11346032434b89df0d3226cc39981790ba2041440e8c471e9a0934123809912fa046408f87230dc627342c88ff31ddd0b8651586951772273438a82e096b317f43078b5913ad3bd615c82b71fd52a460bc82470ba22a425dcc6950d2e277c34c89b3177202c4680cd3904922fc47d7802a988f084405b881c97731a5439980c90d5e1aac6b18079126a2ee44f5868d13ae335c5ac4bb99096259a570c7651aca0852446c85f0dc5032634a869713be1a644d980c9123205e44468a2b0d1227ac38a8713139a279423985d103c22d446898a7100512a466578ee494571a2466d488d8d2a1a5c4ef80c9123205e434c89b31346041440e80b700ee3d347d7813d048e25f439089e50ba22e645858004820b1a5434b89df02f21ab439989350d3226cc1a68a710b2e16544c885cb0ba2275c4f2872112fa04142238ff3000504161868679016223ec03f8a911671032635786ad0d561ccc34a89350d2e277c34c89b30306041404d80b1017202dc47d80271456082c104817b150e2a3440e80c913ae1a344d1807f111a0c1c1eb86870b1e27ac2e28ad78e262792446c67906120c6420b89910f8a007c77a40c981922b2c569856516ae07b457089a285c31a244f540c98ebe1dc40c38185003e071c4c8888d134601fc064814905c20bf44be488d977211d41e7888c94571a5434c89b3020a02dc34b89df01722b5c4f28fed1456165a570c6890daa27aa56bc6950d3226cc08280b111f61aac39989350e2627ac34489a30d0e275c559c5ff16b504160c186950d2e277c34c89b30e661aa40828ad715c225f41358723042227340bd861b15662072570c695020a2b5c47d86af0e6624d434b89df0d3226cc33c881d069a111c2218ae1042a05ec30d89cd0e3e27946238a770b9e268c58580070a56270466ec4bb1a2d311e34a89cd0e2a27ac354868909412b8634c869513661a5c4ef834d11f61abc35586a905720adc7f980070b1e337428e83d506120ddc25089911a02007c4eb8ae1030d2b5e34a869713be1a644d98ad71f72259a56bc97d0e46273423f844314570d3440e4205837619c2082c1830d2a1a5c4ef8699136601dc1028d39005628ac4be8723139a11fc7598441088603a409f8feb02b205ec08282c11e9928ae1248a2b042108160c186950d2e277c34c89b30e662b5c1028f4d027a0adc7f58dc71fe6165a102c6950e661a644d9869713be060c56b8a2b040a311c7c080f912cd311e0bd86a9027e186c0028a8d139a32741e783dd08861c7c38a89e513d6311c432866b0d12173c2504c47822e04543718c4705f528ae0bd820f15ca04f405f8a2b1f022a341ee81050c3600fc08b81150222273417f87151f7e27ac3718c478cca163a56bc6a912fa09ac391820f0422273409e817b0c363e02399c6970d2a1a6456b89b313be311c3998ff5028a3fac1608fc89feb10f47fa4fc79f8e25f2399cad70d2a1a5c34c89b30e66311c7fb81431ff23aec28e89cd0d161c544f54ff993be05ec1068597047e3fb47f44ff78d2a1a5c56b89df0d3226cc3998c471feb0854554817b12fa186c7e347338d2a1ccc56b86991366311c0a28ff5017e082c34b89df1fe6110c2c786950d3226cc28e89cd0d2e277c3548ff70e3e27927fbc5cf0d2212827fac69515ae311c7f986970b2e277a7f9c14507ba070c7f8c005000e20726e3c0b7088d311e62386950d2e2b5c4ef869913661a2c6e34fef857202fc11f82b71d76) (ReplayFast.packedGroup 6 0x30ac1eb86f285c72d541719059198941f60b881b6a0f710046055059a1261b8a662d07d05c62d5483d8cc52166416484d90cf21ba4232426c5d51099423618485990656174c2f590830d0a423484890550a2e1c04002800aa19f3314859909b16aa41ec86790dd800e145c84850db88be269a867cb550656174c2f584b501fe1aec00b8e24a197218c708881ca0b30b8c83e90b3198a2d5483d90b1061216642f285e70b9a0cac1978007008612bc293851707ba13ec33881e3055e1a1482a9059218b1c0c8678996a16733145aa907b219a426a84ecd070dfe3df284dcb55095d33165aa907b215a0c242cc82c5056a416c69688b7000e001475d8d070656202453e86031fca331435387e514b61c5c7be85e50ba6002c51388daa0fb0b8c5aa81c3037e0ac416381bb058212d4257826d0dc641f24fdc9fb129608644bc49fb93e627ea83ed0b1215a0c242cc909b20fa31bc2e985eb213941f62f285cf0bd241f284dc5990ce243142cb909b2093279485a89b313be26443f28a5b18050b8e5aa907b21620b8c82490db05a2437c859888306ee432c25783dd21ba19fc8394a0da1c228344f090e38e12271a839d07321c327944e6871f13d1437633882e50dc5436e5aa907b21b541265aa907b21ba437c8598883095e145c85b85e52091437e5aa84b4a1bb2d5486dd05b21b3220c25a50d78e2a256a441c007000a220c19650d592b6434e38c8960a08327ac82089e4a1a30cd47e050cf8e0626144e289c31e56269a866d0b72193001c0028ff11a0e1bfc41250b78a2e417a171d0b1215a2d5402c81c3037e06ec25a90b306f242dc86486710cfe0b8a865c6e305ce1572171c5970bde1a2c3718f8305c6067a864c05916aa12d403790b6a18f1b244b350c1802643044f450bb8026276c34e89e880df1b8c3458c6d022a01bc19650b7a16e42ea83ac07320e9431628a9090a1772d5425a84af2176430e83c8964a1831a7c4d750bb80b242cc1658519204a174c2f590baa17f278c4bd8725139542f63628964a17725947868550a173275c4d1899113be3cac4d94d8593aa36144f15049a0f24122819c95112ca1c744ad4ad7a0662b5c4f4870113c142de0e181bb216219c285accd113d542ce195832f0012220a858c37507620cba857c1bb03863eac1d88670a15b0db4180832aa13342ac84c89eaa15742044f2871b12f942a64eb8935129e24644ef897d19ae086c13e887ea107420c4a786a513bd429e4c789dd1362278c47c90a512992b5e37f8ad6a14b02847a84437886e0d42851c145027a30ac25850a197d615a284bcc53212e275284fc0130d42252a84ed053211a426e840909993c61c3c4bd50818e0240fa829d08518fa420428a9052a12f17fc4f1509584da1b8a849c26d096942468239048a11f27643878974a11b27ac4ef89e519a21f9452d8a26a11727ac4eb89a319ae1cc2842c6c5210942262b4895ca10f2814842c6c913d5420684090838d3a1a844a350818cf224644ef907f97c6253a80ad015134541f633885eea0f7051409e84b0a0f3259c83bc70112c141d60898100a0e7256c3868960a0e327dc4c689af08a6272282fcf5920bd41be63b89b313be2b9c4c8506d99a215a438189c2a0d724b44928c031241046607680ef0232025a834c01320c226ba833c99d080226b2832c99d125e2ae447a506392ae10044aa506180261a8c4ed5035a06a266282cc991123227ac4eb89b313be253c19a8ccd1ef21f9281dc9a9139e261c19a864498ef40ec63b89b29eb33d6482c89e69eb31bfc38489ca98df31bc7ac505f93d227ac38a89cca0bb18c44e7505b8a5a12ba82cc7031391415e66689d2a0ab275446a89dd122e253416c8932a0a72794822d04513c541464f589b10a02272a81bd0371351413e46c891913ae277c49a82ad129d41364f289ad0a02271a825c9d9066a262a63bc69d18ed41264f189eb0e1a272a823d04313ca411638189c6a0871c04820c719139940fe4f2870512ed227e44f89b2a07b2ecc47c489f939a227c4d1503b8d4631da81cc9af0a0227226acc9cd1ab227a281bc501138540d626389c2a067278c4f5870713cd40c64d1899d0e0e267a817c9af13522e844d6502d8e361c644b85029a05240ac4748457132d40ae225845111dd40a64d3899308c623aa813d0270d4e1a944d55027927e1a8c4a350259ed6278c4f3871f1395408e009894b0d4e26ba810c217043e0844696501f837e0b4a80ec13b00ea030280dc5ff1b9540664ee84c113710d9619a840106ca1ebc40a50178082010c150501588c2113c4e685151365404e0b5825303e9404640287f2a01f004c11b85a90d6d4036290851d1fe1402e1d883b70ab940260ea8fa5856e0bf25dbc1e10ba2069a537c0b1088d1cee42e829b09be134c42582af01fa0bdc17d824902c10f1e4138a3d0afe0f1c40f8a230e7607fc0fd8339025a29ba027c7c90f12013a34dcbb7185612d234ac68713d5004e009869b0d2931be63789790e0a27a26a8cbcf0826100c4d24b2187f22c8263cc40509fa11542164697804a124c078469598f21a544a78fa51aa21a5a803c713129940160b381f48d2f1a6c009869712921c8449c4fff8a3e1be2676c5cb0b211a5e34d801318f21a544a78fa50d2e24e431b8ced19322cb415f8d2d069e2c2c2cb85d102f9))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc8ad91698c7e459e0ec8670a2b714b42979110a2af001408050b78a32154c846c4cf16793d8e74d863f18423aec10a4e67840e2ad46bd8329065617cc02083b1076e3d8c82d8e670202001431f8b0583ae19c2103c56f040d0b8e315863113b1081e171841f160a455c84683010606081c17183b7065e42c42f285eb0ba642dc279915b007e19fc27c90990562001c8b2c51707bd458e3f9910aa2b7217402284d5212142de16382b5216e079c25b811704da01140db868502e1455e2b782e322ab0edc20f832c840f15bc1034d85837606da103c2e3040e44e46c2514989b240926c2c2e3076e0cbc1bb820722920c0458284b9061216648aa84d3141a0b1415a914b204627b43458d8510e94556582820715ae0ad4893511393c61c844bd50b7858e14b40034f03928a087c495420785c6081c26c8b05099e455482f4207a16e2c14171885d0522137c26983b7065e17a42e7837906ee42c48a483010606423410382b11b4e001c34583dd02e2444a103d157040a456c16980090586058c3458097040e09ac78150b785c60edc19785cf160a452418183012162455c85d85e906ee12e41848599216e352421f8c6f055e3c548ae89d313d2276c2b4916195fa2e6a8aecce922be1bfc4d0915d1361457e4d189b322bb44cc8965113836e081432f83df000d42de582914906060c048589157028a42dc8898006a2af0b1c16480070a5a18f41ef514985c6452426c84cf22ae417a846c1452119456e8ad82d302820514222515b858643a421f51598a52452c51486f2a2af0b8c8a484cf09b22c148aac2b522a345444e589e70e4625ea8a9c9b11266253432388f8a2a3453c4bc871d1391453e38a914d8e2e25c28a5c529087d4526171856f1679451e0a08eba960b15bc58251458e161c1c4bb514389aa01128a0c9a1080226c289fc519204944f637f89b3126a24644d18235225944ee37f8966a22f016c88b40b7816e005a89cc4d9099e409289bc9570142238a835d06b125d44d64c789b113ba300c4f150139f56404a899c469089e23aa898c9c913c21c944bc512f933a265c392896aa25b2c245e75127a24e448e62a9122a257255c2278954a2531c4c4ce88f520ce2d84497512792f6279c39089e2a24b267c4d7894b126200e447b512393c21c6c4bc4b0585c6107c582420583860812890d11f13961c444bd511f8e0a1c0c4b8511d89b2446e267905ea22f017416a51119a0e316400387151b91423e4e584551361423602d813d185612da582c2e306122d5485690b1167a00248888b05096e19fc2cc908d028a134c42e908f000e0b441ee8da720e5423e26981c3037619c4506508d828a134c25c86f10a5214b40038fb9017e0af42cb90270d1621d433f89ed1b0b27ec6c29053933e274c4d7840116ed36167eb86b710422b2c5448569179e2662582c2e3076e0cbc59e90b116aa0c248469117028a2c1400390b70a2e17948484b0589f642f41528599222617942f585d312ce414c83b89e31b0a2c144ee5053a0a61a7415b908ea233145482f511785c62d5459e8009222212da88acba11385444e0e181bb0ce22b5a846c009222212dc0a286f10a5a14648468006a223045c09e8100a09f413c4f24eab9d56341a6bcca371af212ba887c81d10ee21e440d8fb3111d44366d3804495070cd4541900ea2172e6c4ee454184361502884c447087e12141e251078dfe26844d889dd131e3ece2008fb2a20b259c87a89629c4f389c4af509f8026427c4f451038c96230a880c5c515ad43fe22c844f12fd43f685289a2a1f73ba425850f987a21562878ca271389433e6948956a14b264422689b2959326444f289b313be0cd42008ac885c715bc17150a3932624f44bf899b11d242944ce509d92da25a44ba8c0312ed081e074820701e133164f5869d13b91a6e02e82ce85c70b8c8518cc50d3603fc3448d79095e433c15882b50d06417c28b909d1fe1437e381883ea19f0b8c662869b01fe35e4136868901ee428c86790df05a606ec02a831b008a06dc63790990bce1a440b850e58c621bba86fc4af058e416c28c80071a0e22dc38e883ea19f0b1486750dd9fe2341c38288b6a19f1a0c6374d7998560c0c02b4cc585c61a241718cc51af21a0c56b4acd959a347a864c70712c135e617186831af142be318892c9af3428c66290c905aa01740e181bf219e43940dd851521ba19c41ba90df18fa15241f084fb217a0a9418485990be635e417f90af21e243d487bc9d313ce26344d789db1e53180c79450f58dfe2592878cc7d13d243cc8784d7998fa085c129825f21e22fbc37f9057131a23dc6dd8d7897df253449989b113ba23e4318864717de1bba879c94f043e24d2878c9b3132227a485a84591af1437e86f8596a193439486e8cc505c6428c15b868321e2145c86450f185c643946d08d7b095d43be37f8962a1db275c4f589b31322335c4ef90eb866a3012872ccc521ca0b8a874c52721cf001c0028870a1cb1a0c82f50df86da42ca86ec2e30d06331463750a380b6428a867c05d185612ba859c30106a1426e03a80bca0af1bfc82b4d798fda28d43d788270d6e26344d78d7913b5424e31889dc998b1a6c09e8cc50a5a1bc428c90591eb642360dd82bd0ce24232816d02d12ee1c744e3508d92ca40b44b0505986ea0ec41fd4cc5895e) (q (ReplayFast.packedGroup 6 0x145486090cd065631bc0ec84fb061216640cb90b10ce2189c8e9831521da441c87b51d398de081c18dcf9d04dd065e8e891c7219a0cac63781d9040e0c5c18d85f3008a3e7489f819705ed47468e38573063a44fc02251c7865614b428c800722a241648b4513f98de43347ce91949e530a148ca4e9992960aa44bc4d799342264c4bf8f29133534762328984911f10045bf4881800e078c41fc3cf07ba19c20b1c06f1af201bc0b1867f040e0c2468e8e99111e331c294883e90f324bc4e389ad133a46ec4a48df511e920fe431883f10f21c64440800a911f01bc0b1867f1a3a3a64184888e959343f4564506da0aa44fc57e906ca27f1c0c5cd89c4911f1664431881d0e021c0c005883f0bb217942e685151012206c63b888f1e5221e2440c5990bb217942e688091036223c37a8603066a1a8c3138c04875721c4440432ba27e2b5a0b1c06f1af2347474c8d69104a01540b1881d219a1c2c371828910e5058e037856f040e35e468e8e990756206425a80f700ae015400a80171ad213ec294851910f2456c37186891ef609e4144832b10ee025c4378bb302c60ddc8e34ac78436007c0508ac690af215c00551cf976621ba83fc9e520fe246289ac9d90e02277a57ccc2715f244d28e6c05500ae014c88151cb93c618ac4f551bba37626728e4cdef0d6d471e074881687571a441d54e218c0625ca1d5c06f040e0eac1db8e2087570eac1bb856f06553afe51e8644875701bc10383ab1d321a2c18485990ade0cac85691c70bca4724865914b10ee20240058863107e21e4304844b18963afa8e4ce990d16331c86551c780de1a2c10383ab1d32471c41288630e2a20fa8e3c06f040e1a2c2b790b11cc231bc86dc5190aa50eae1d58e219c4209ba037c06f0cfe436a8cec8a912ba24044af82d9126d02f68ce80bca37f05ec10650db80de1a0c8df90db00de0cac2f290c2a38b15fc4d54ac99592268a853c701214d470e4b291c192c21c6c4a8519ba336259a8dfc68100dd43ee87d8440a1b7436c33f806ea1b701bc34190da9e1b3c3448e50db840e0c242cc856f065642b41bb914b198e436c8dec95d12b625544ab840108962dda86dccc7110542fe81690be9a0b34144c090db1325285e50b89b0a377278c26389c680df15bc03751b9887e0cc432251b78e0a25428dac95b23671c744a84c2793ba26c44f189cb184e263a818d031123946c639c87baa25302b475d5113a252463a62acc55222546be28a84ae9ecf42ec4f489df123226444a789b30452116419a8f670fcd46b62008c12a35701740bf51a98cd20bf28bfd17f1b7611744c0510f800a443a8d3ca871d76084a8d2c15b1dd212ca8d1c2471122464a8d0c82720df28f4837488392ca220c4ad519d8286467281cd03913d1467e09d8446a33b04ec2584d3f9a7e268a8cdc96523331c0c4ad519783b60bea8cac1d1036d464e00b80190005460e49a823112f945ae11c8900a26712cc25a852d185544564e28afb130942de4d58bdd11e541ce4cb89a712522ae44775065a0ca26bc4cf845111ed4196899899308ba23a2818c27d12a140be19a8a15103d204e08a88129ecf209c51e8f52960b24ec5bf894695331c546834281823e0a0250bc9a7098e264a441c4c712a90de617b82fb04be3272037d183216e01bc02d8c2b1ad101be8c190b7142e081c1848599160a0de428c85170a2a431c61590c1096a1a2419590b12062220c1bb85ef0d162a6443a855d00de05747b3882112c6464489986b69ecf2b2c3978401205d220e1848599065a0cac8589031110601041bb85d71dd21a2c8bd855d00de05744b190c119ea44cc8b54379a30642dc5828a17040e166483985ed0bde0de4344832d16aa010425a8a0d02021a2427d86cf061214b4294915720d21a2c54c8f6710ea1b8c03786f504f207540e0819f042e097c83288af135e464c4cf506593da1adc4108acb151240bc832871f2229464e5d988f6a0e7464c50b9072a327460c85b8b050a5a30ac25a8689110634cc0375191843e08dc4704e11800a341c7088ff0a31f26c44d08933157223e23edc7db01da097c0b15183a2aa460a54cca9902ea083410a824d2135460e50b820723062b5a8c6c075002d460e89f86fd230612ba8c5c515087d01c60388016a3131c044a451878802372a8c2c6430de9460e1eb8c2aa30325441548936a2fb05546ea5003842a08348018016a11312bc8be84b49ccf26c44ee8b7f131d389e0298100942f399c1848599142e173c84487f31c4d45ae8b586b6a2fb04fc83a4a17942e1a241954b05895e1a245aa4a179cce0c242cc8a170b9e259c582917993a6279c4ed9171a2c23332582d0f512cd285e733917122f2145486085170a360c242cc8329076245f42e88b0518de0784338862712ca1bfc82b898d13b626bc50b87e4907b20f4377517f91d611644734b05a18243b47f88627160945f628d85f318de43348b3c63b22cd45ee0bd82149533001454c8a87042945e6733905ea2ef02dc2215175939223dc231899ea2e727cc4fd891aa2e3399c86c905f211a45ba85ad09f13d2253c85a88fb146a08ac53a516f86ee0dd42a9516d88e62b3a8b5c82121132b2c84450d99af60ca41db84ae9ccf081c73390b70d121bdc7e48b550a5e14b486c50b789b22cf2733ce6706ee0dd485b820722a2) (ReplayFast.packedGroup 6 0x81c6a484b709aa03f427983df000e426473086ba860739742b78163076e0cb4004832f06ee42c45aa806f1a9212dc26a8f79040e058c1db8e5d0ade0cb40378d490606323c83484d5008a2d5425b832f06ee42c425c83090b3203f459585ef212e449c7ce83631e2a076c17b9065042e094c82989d313ce26bc3629186a0a72c248894b2b9cb22cac003430382c60edc72e856f065a01bc6a484d516aa12dc004832f06ee42c41818f79820204cc2ad430395ae438c0b183b71cba15bc0378d4909aa011485d832f06ee42c425c8207061216642f48c6f1f3a3c540ef906505ee085c1818f79047e45748bc4afd97362bf482b4f79a176414c89e8f78a1c7058c1db8e5d0ade01bc19783771b1e10fa862cdad0089429e00989db0d4a252a845c4d3186141662a782fa9ef3268489689b09e970fc48b24e5d883e058a72cc63d0df1357e19a8f79103d303600d80170889299e0ef8f9d036d0c7e2e385d3065d01be0b183b700de0c7c440820714ce331c2b7832f0bd619fc60641cf8d46073a606c4f9217e00fc08e81231819299e0b183b700de0c7c44082071862134c26a8545213201142b7832d0d7207445334c318cfe4242440c5d90bca0cba18fc68300dd0c767ce8272839f2bec19a8c3080df0c740b1831f09a6137c42e806f09520edc103856f039e283435fc52d0a5e461400341cf8bde073c4e489e10e4a25e40ed8ce0839f334c870852d0a5e001c44081cf0d7e338642f82fb1cb20bda669c70721c51afe4ad87230ae71c7c4bb431d82c60c7c26984df10ba0c740378301076e081c2b986bf15f2074c87b868719a60ddc1974cd390be0bec17b8ce101aa110a440c29104e51afe2b98163063e134c42e83b7040e43dc42f81df05f620fc6af457382c60c7c269885d00de14b42979059000e102631f8f4a863f0c7c204806e863f0cac28c8163076e1514037851b063a081c18f8c6f11023eac349431f80de146428a84fb063e058c1db84d5008a15cc28c851b227d1026204905e863b058c26c806f063a102629791c6863b44740b14303a182457c4f4406f82c6081c0378197895209da0b1c1630606065c33f84af02c6065c00482070612166418e8409198e14a42b786bf062e220c8de4c0d85f6397437a46bfa266334c0208683065d102618e840902c6065c10390910d060c0c004856f2162426425a8cd3181a044435f855c95f3149c2958006942f0f7432546b98a2e146c003431d8812058c1818197040e0c242cc84b51ad203dc35c9091217e1bd429685290c4e3084003831d1cc246140de90970d061aec1bc85eb04c20d8c13c8d050ada2be48138ac90ac61f9451a8a5b106e2ec450b84c722292b266c489c28d770c740b885f1062a431235cc163060612d407b8d69081213ec0cb8009040e166466385170a2a001c84c86830d7217ac2ea826103aa2b2417e82f702ba09e42a88897170a429c87646b9a1323984341831d21620c242cc8171218a0c5435d89a31a7e43f449a908b0d7201fc2ae903d82ba23ea35dd099063a1a0c85884fb0d52002435c86bb0aa21574137815d04f2225c57290ed0e0226844d8903d115d43b64ce89ad12922ecc47a431d8ae60c74862cf9d232a0112204c409032e17942ec816306060024341832f0082334c25a506d83b20bea606c81319a510260cb867f02c60c0c6b490ed08123034791d12113d6273438e897c981b065c2ec91d702c60c0c6b490ed210a10242e685e509f6081c1848599181a268c4f58991139a275c4ef8cd10c06131c7958a35136620dc29386d9000e09e40ec8f22981b065c2f385d902c617948eb868521620c0c6b490ed0812173410383090b323034293800703b21aec3388c21041a41b2606c4fb0a7201740bf90c5181a41528ebc683032d43b62968c63000d10260cb867f02c6146c28b80070a2a081c0cb8cc70b9a17942ec84fb061216648ec8683081243b485c89eaa1db35e44c789a113ba475c4d84d798e0a25cc4b5896d12ea3cac4b444098a92421463b84fb03b205743388627081243b2206c44d08a2239a204d1db23ba15a43f287ed16f62a4c6bc8401081210344c0888911d547764c3899908ce23c28edd0d10ad21f9452d8b7b1af210045cd89aaa1a3261c4cc89a921a2273a8ecc5d90d0642c435c855c832f058c0cb8303095d47560f0824705e91446301895c832f058c1818009032e475425a8d690a221b8a18fc59906320c7c2e28967220f441c4ed898d133e26bc8ebc63120f54756195819702c60c0c0048207096a35a46698511238e044482f888118dd474e4cf8401135d47464bf846b132d45165ee88ee997732ec49e50cd88c2256a440c51705f60764003419782c60c041818207096a35a407b81970ade1a2485886e305220a240228315110214b437a80070c864332440c8811fd32f2c4f489e10e1e25e25e5d1451fd122065e585d111012f2e87b8599179617ca87bcfc713d225e438889c89f8f3f1c385870912e12f2e27d85170a2a001c0eb86710c4e2f2c4ed898d133e26bc83dc335089a41ea5e5cbcb1f671c2c4b4896b12da3ecc4ba50cd9f9217b418a804505221b8a440c8810c7619c40dc8596979726444ef89b31a7e2f2a0cbc163060612d407b8d69040e0cac8e3905f18de43340ec819722ce0ec42a48f9d05f5065e8e891c720be))) (q (q (ReplayFast.packedGroup 6 0x17f43718289053a3ba422389a7235a445284dcb730bf6200c3f24bf58966265c2cc85e9121a08d443986e305120a74774840f0f7220844f686b690e717f4721429f836e10d485d829f096612bc4398bf5235e2da4371828910be0a7477483f7088e208a5fac87309661a2c2cc85e907f20dec5fa855302ba055430a844908f61b8c84d828905e20b9c863820f19ea1adc41090630e5d4656200893c90e7185c14d86e2853f06dc34584350e16465443991af0dc60a7c08a8000a35f198c8e8886490e728dc8bc8f7310e5465630b86e305223d5a0dbc6ff036e2592670c3f700de0ef43388205072619320dbc6ff086a28dc0db8ef310c506de63786ff20be33842f4898f0746078421a820713aa27742cc8285237a421484981b70bfa198c8ca88230fca46bc401906e836f078447c89a1036e24cc76a900e99c31bfc10389dd134231bc82f8435217616642f9891707f20dec2a9815d089211ec47c89b1047a1f9c4108401210a1cba21ac2070e1242ec2cc843523ca137442e84df09a6185c34590f71386271449481df107e47842f48ce107f6051410291e6a3c328744cb91e11219479e0038dc8a3cb10d437f905f18de145c28d84d11a3a15140ef8d0723c72594537cf9d05620bea21ac4b9040e1c2485d859923c610d4269868b063e270c4e28997130a24a418691db11de18c476587f310422bec2be8fc3134e0cc45378942a3c7081c38490bb0b3217a421a84d30d1624344e189c5132e287449491e1846a39e688c840f95962b4c2074435a1ea081c38486ff2176166421a85f31cf2217426981dd0d1643dc18f89c3138a265c4c289290e76250c8efced51f8539e610385f30972417c63789dd13aa263c4d084d11a3a07841d18f9d061a46f401488f923b624cc3db86e7055e39e28edd00f00fe2c1e58388208dcf094c0b3819e886b081c37f8709217616642f4843510ba134c34590f7121a270c4e28997143a230449481df0e7608d45cd89430fe628f416c88270e5e102c35b44358bd2081c37f8599122e417c63789dd13aa268421a8449092623e411e86e715021f9a21ac3f913ba17a448b85991e2a009c47c823d08d21f9c4108827159628f418184350c8947667cc86e2a3af133c28a8e4788e646bc5b4843e8517077414547b783c2094c7d582f68517094c14a82f680431cf43db80211c8d06de14581b6a3a334748e3c559022212ca8dec25f232f057417f519593ba263c4d0830d17bd06de0b381b6a2f303dc259516585620acc700515f85860b047004f71948a0c0a0c5c02303152b5651e8ad49cbb00147b84bf5808a056c72e43038b320c245fa8302a2bb3bdc88c514382ba2c8289fc2890dc544f62499133826604440af511d87f211ec2a9511b899e368288cc7f31735444e04d80cca20b0cfc00d46ad8d5a23a4238897e9fdf3fbc107510187ee0112871c95308ca2552845c23904762372103c687040d41be1c485faa0b702a400b47b9888e0dcc220472d9242087c49d45719246087c49e43e99e2a23ea1b3c72d0f720d9a1d1c47108b2119447c89b113421454267857086d308d411e88de840f081c882436786ce0da41d183e8a0af24041148936a0a73e743554207840e2b5a05ec215041a092405e4fcf850a09ba513ca2713b5081e10386110c3e03dc6378f9d04e93a6674c89e894cf299c82d4f7d8a5a29227bcc98f066a26c27b3c63d0ce1081e343820715ad3bce25984af01ee0e540224ee79736276272ecd1d06f715641bd85569c0300147be4d8f800e00147f284591035347626891429a3311fc78a4c1596d2111a3bbc0071d763b9a103c5db0b32081c27d877713d2417c28a8c150d1a34fa60ac9df132226cc22c8b7f20de1f325aac2af1f9d2cae158906c8eef1ddc10384fb0bb616643469106958b113460a4777a232081a0e6c7510eee0732103c68d040d299e1cb805691030e5c003454180863bca18fd1d108c23472103d05f0bb617742cc820718de150441183f70d1e0c7a2a0cc6f040e176c2ee8599235e15c45b48447087e026c224868f10ea15044ef89a313d224644c8888111f5150653389db133e24542a0898c94cf1bfc4d089dd122e263c47c8881846a007c807807f15891b9e37f910a8a8323dc11985408ae311fc6ca456f9a3609ba2a0cb9b003e01fc68c441f83620a8a103c20718dd0c7e637831b054a0abc7b391070dce0c7c7a08930863f0c7c37f8cf513ba263c4a68e0113610c7e4ed8915131a26bc4a583350a81081e26884d5008a15c453341638c8a276a037c30300de058c1db841f063d01be03782070dee15ba35dc00701fa12da2b7c30302c60edc35d84d309b215bc19785cf14191aee35d911b02c51aee35d8163076e0c0c19785cf15ad1aee880830286ef10fc23f8c3c860701bc10386f706060ddc72e8163076e2204845437780de081c37b8e5d0ade2d540b183b7065a01bc18184b709a6137c42e8009040e0ddc08081330d7617bc87b885f232d1aee72e856f16aa058c1db832d00de0c0c25b800909be0ddc080805900b6134c42e90b10c9a369c87b437782c60c0c42e8291040e09ba181ce5d0ade01bc1038303198e3522181c3031cba058c1db856f065e0cb4004837721622d540378d49096e13547bc43039cba058c1db856f065e0c0c2f58881065a42c45aa8d8f00de) (ReplayFast.packedGroup 6 0xa2c0db820702c627a485d85990be624641ac83a30d121a2c80a83af12690e8e0b190bb040e27a40db828b21ee24644eb89df0b321a2c49a823509521adc1d1882089531a2480a43a38a2e146c7f884d3159632c42fe896716061b8a145d05f02c6259c1458163036e145c28d8ff103ae17a44c889e90a2a26cc22c90bb0b3231bc15891a10d6e085c17e82f702ba0a0c47d823712690a2e0b1896720be31bc0b18919040e17cc4f581b713ae27a44ef90bb0b3214544d98cd70516121c26786911baa24d40ae8235196223ec51a845d14e90a2e48c89d713be166480a828b126a08d453f8cb08517145c28d8ff1056239820dbc20702c6275c4ef89e9217606dc145868913460e8c4e68461095217a40f0899112ce1a2c49a8689134616641448bf50e76477c4a744a982c627a414581b70d12268c1d189cd08c21a2c49a8207217616642f9891906b20ebe11a86b7075e0fa676d8966875f24644ef8827147a23644a783c715850e8e0b1828b036e0a7c14489668517058c4b3816313d606dc10389d713d2277c85d859920be0a2c66b83a3223612bc2f9899123ae07844d984590d2224d41f48f9d10e60fdc1d7815d0ce223ec3138a8287d31a4449a8991136611644ef91bd11f62db480743a382c627ac10381b719ae417c4eb89df13d242ec2cc89a3074624d41f485e903c226442328b73146a209c35b900f042e43cc47d82af1c610e8e0b189a313d6081c0db828b19ae417c4eb89e90b320a0c1d185e903c2094c8de899109520bda1d1c163134606dc10389d713d242ec2cc85f312320dec1fc815d074623ec11e8b6e8517417c0b189eb036e081c4eb89e913be12e42688d1d099e3e740ef89a319ae0a2c49a83e90bd246f44c888fb0d5a0c348ed43e993ae27a44ef90bb0b3217cc48c83f9196208d41d18a7e8517058c4f58207036e417c2688d1d19ae133c4d181df1f3a275c4f4859907d217a414591bd132212a615786ad061a42d21f4c1b7040e058c4eb89e9217617cc48c83f907460fa410b823d207a0bfa1f4c59916dd0e8e224846907d106de0b18967036e31bc0b18291052621747b98a37103906de637829f21ed058e0db816309520e8c41290f70a2e146c70089631607134c7cc86dd07ee01bc10283bd095a09da254c3a302c606dc25488258512258a254c3a302c606dc87b896309a60a441498a371ee620921d1c163036e0e8c58184a90dc621944b180f7096a0f5466c44a990ba12a436d81df107e33644b14ce1828a348a66cd16504e12c0e0db896302c62c0c5fac6e322f22192581c1b713b6081c0b190bb13a61a241d1868b10ea267c2cc885d03be1cec4a58a25122a17a44c68afd9d964462512c6c9043639e214fc4d30dc6198c14f8864874743dc26986e310ca3cd44b1429f89a6471a0b1c207036e274c4ed859920be279c1d18515135e0a7c4c6833502c63bdc3f94873850a3e7468e8cb88747417c1d181b713ce1b0c10389d313b642ec2cc911b0c0618c44c684cf13b612bc8eb8389135e17ec8088afa8ccb0c246e543a3836e276c10389d313ce267c2cc83a3131a0c3457e43a3840e06dc1d189d2886b2f1465843a393ce0a7e301829e86072a3c658429f8bd224544ed859903f3458465841b7836e1a240db86ff040e42ec2cc905f18de27744ea829f0be6263c1d1830309f6145428b851b1362341c19a908521262bec0e78a15147a026c40f8845170a1adc37781f912990c0e1818c6f0dfe417c85d81b7040e275414f898f074616648498965131e133c4ee8f9d0506475c1fb89331362156457d815d147a23e4413900e86071bfc637905f040e42ec0db89d5053e17cc84981e1237a23e44c783a313ba16648eb89b115f628f4413900f0d2224ca14fc9dd099e16642f4911b07f2121c48b85150aba26c40ae88f9047a117435b8821103e2b2c581830306623e820dbc709040e42ec21a81b709f60a7c51290f7138627144cb868b10ea18c4332828912b5199650e86e30bfa1994439890d0bd226145b9909b0fca0e2454284b50dde0a941bc4a25853e06dc27d8435040e42ec2cc868b0a2a145c28d8bf510ea3ecc13c828910be0a7436e83f700de0ef41ca910719b217cc88781e1040a19c46108b4d19c205748c88a2499c307846d882fd04be127a66cc51507ee01bc1de839519b212b428d851709f617a47d089551b62124c88383f700de0ef41ca90bb19c209e40ec82e505de00145ce8fe5234e473a670c3f700de0ef41ca85990ce233843268eb100a93e862a3815d1f413ac66d882fd042e3ac435b8077103e026c57f90cea20f1124832815d1b613ece21a829f17ea06dc28a868b040e42ec2cc86e30cca198c432815b0aba0bfc17d8449042e1adc40f8a851f66441c2f991bd093d441e2f4849304d13ece152851b0a2e13ec15782b7218e439446d4bf5836e145414f868b09f61c2c85d859912d625b422784011f661b242f48cf714010a7e0db84fb040e1bfc85d859920be31bc4ee89d51342145428b851b1362341c227840103b242148499107181617a41fc8331122e2fd414f89650802113c14189331ee308d45004bf58dfe0ac44b2429f8b320bec17b854702ba085c01386b71ee20dfa0dbc435040e1c2485d8599036e0a7c87b89c3138a265c50e868b10ea12cc25783890c622fd44c28b692136)) (q (ReplayFast.packedGroup 6 0x41244eb51df8c8a430a8d6c8d513c627544c789b1235233320dfc1bf030146a64f1862d13d546668f088f8a2e701fc52e5125934626cc71f88faa22b1a140994de59bca15f2867c3a907f942be1868990999b1004351830d089a2bec87587f30c163332824c9a313220c348244c27939626c4225898f061a3a74613503d8e32256a81bc005224936466c88fd6958f241c49e8923158e23a27ebc5e50bce00ac131815d092a03bc2ad8e4d028246a26c8c24b0bca179c015815d092a03bc07885570152135404b47b99b222422322c9650f72259c32291989f6727144ef870313b930166828c0513ae26a451890371d41301663b830d180a180c31890eb0e06269a602c89f151e3342322c1330d06257c09985d90f7217942cc84a31f4214f463b89550c8a26c44f588d5131e2754200844d066a424c1868c050afa18143f98ccd95123ecc5e7464592a631dc4aa90bd0c8a275c4d491ad207519164aa8957061a33343f28a5b066a19144b34fb98e0a25ca7d9d207082d3e8623e8acf087e2da47b64f258c6226ca773d0af1269348e3188990946341744eb47b982661a0c09986f30c7e189c7be87b90dee17642f2859914623b9c1668fb911b63f9400286a31036202443b8335061a3c92518c5d90c4e42f42f285991462348c4af4a31a04e189c4c089b1132626a48e28603061a28c2691d02720c61d3c51e8afb12a5215e15f8005000e215a584c1ab03620bea32bc44f133917be15e82bf23d600140038e54853f113c5848b90826704cc3448657053e1a1c2f7429f92c604cc0b1829f1a4637264ad872312a1348e5968a49238e1bda32bc13302c6195c2f4896323e6280a66ec7210e46271a2b9c57312e1280e4b0871f12b5195e09986570d0e17b232ec6f323f61bda32bc96302c604cc14f87b920d20c7c501865d0cae3372501d1df240a292437b8723059a3ee46e4465782c604cc14f87b920d2197432b8fd68cbb2cb432e8a490dee0afc696465782c604cc14f87b920d2166432b8fb31a461a2c31391730fce209c51e911515f61c8c4b4465d8f72166434588751492087c35b8a8120790a7e14f90ce8267258c501865d0266475a32eca0302c6258c9008fa10cba1a342f9520b93621c544d35209929a1c544a14a0382c6258c9008fa10cba1ee42cc895f217a255c009895520c6415c2278a029f433b9c38b92048cbb3e84900816312c619748ebd0d712c93fde7fb89c48cbb133c9048fb30de618fc32e91d6a413133c59686f30cba18f48eb4fa192c648042ee85e902c61ee400990bd12ca418c5e28fa0a40f04342665205964e477c37b8f7d059a22da901c3f71f5548064b191ff92c21c4c4b24a7f9bfe29fa7efcfdf13b147f610d8930a3f72ed47274f6d895e3db425b51f98142089c0ff51f7857a0afc7004d27a0d2349c4d751f592d6247c5c988e4a3e71bcc26984af07ae393c37b51e58c5218ba34dc05b0d353dbe1ed83d7060e015a5dac3db1edd0dee03a8bb5096e0eb42594133899e2a748b7837b02664792766c6f703863b328f8d1a7015a064a8f7c137028203ba8f6ca6912c147ae15e82bf1a0d47a60ed82f4a3cb133c54e848720ea10928f0c9a113622e2449951df85961bda8ebc4b30ab2455e099811122ad3e7e1d684b695cf2b9c4ab429f8a320a7c269885f0de61bdc1fb8f9ea3a33d6c8e7c2bd1f91471e15f8f5aa07b166437b86f3057e40f28d7c63f1eb546864d0844f136145962008894a2970b147d88f7aa24b001c4044ecb858a1bda3dcc5290f723b2a85ad0b5130d443e03c81f0a20f263c57389b0a19f134c32b47b999b21ee47be86f70c7e451a85ac9cf1332223c4d4509b92be255c4a9906316fd348e42e86171a4540f6313863f11b600140038fe515f6206a7d9c05b00ba18f416786f88caf3df437986f70cae18fc371868b18da12bc79b888107313b2e2948cd91efa1bdc31f8ecb0eed3b9e7be8ee69f4325744a989550c062dca7b9c2cb0de93bfe22489ed229614a477f4ee78de61bdc31f8ecd859a341a765c529028204f425b87b918293ac60ad85589cf3097c17e4d2390ba13740ee83fb0ce1336629486f294ff0afc29786f894eb0b24412c007000a21da103c0ab002d058e2cc90bb040e058c2f785ed14ea33644f490e1179629fc34588fb104a24d411b89b308ba348c35b4d87804a097c24181189a47208456986891726268a66cca75040e058c2f685ef217633644f0870f0e1a25e44e4868912c629fc412868b051209bc1529165055e0fb48924cd98b321c1c5e58cd314fe23d4345892f0d1208dc4ce84690d6e209c51e8ee6904b134c23d882490571fcc41548258a2a2092649c515075d11be2378469132d2fd648e823711c52dbe42e81db05ed2c0e1b189549507087c4a44a7f84be0094269815d09262c941bd8d870a2e146c72690091d7529d60b18ad68fb31c044e344cd80621f642664873843e07f2412c55306e210fa254c23111bd0ebe23d843e874713441f985528517324c4ce41b7935a1c044d84163840e16640b189e913ae06dc27d828b074617a41d781e10d12405425485150a4e14ac7f889670e770a24158837904e112a64c889a313be26cc766888e875f0a2c3448163074617a44c8828b036e277c4f490bb0b3243dc80a89a309f61a2c28a918313661adc5f0888e8747) (ReplayFast.packedGroup 6 0x179492e525f93661c044d6525d89220fe4430925b804e390292ccabb02ba098c24a924b0bce00ac72680f101de02a475d809703b20adc140480b84c2202c430525792fa364c47d4b0f8bca0fe4587523d83ae48f292ac26103c22c6c29c81450fe1319e3398c670cd9494e45b91e70e3a341a502c95f2472490450289610cfe49464ad871912c928165028c770d463df429791cf1fc9281633f84fb12ae2594831895512b6220c225924d140a493c471924b181e426a927cbe7170d4936296852f23a1492e13184971c7549265c488faa48f23ec5ee894ea48b092c15d91a6a4870014003881aa48346d491fc67f12c948f62f3866ca47725ac38e8996a47309144b1523783b605a461a52358926054c2ab523386460112416c49307f220b2576c3f515d948c604084c9082948be0408414878f16841e34ac78d462b1a5f7c6c917dd476e2d4806a8fb700943ed485d89a621727eec46523b509667ee8258a0433aec8104f2b8b3e3caa896c013225943a629590e8a45b051440751e58b3e01aa2d3c5a723c93eee0098fbaa4571a8c0fd5229845e2e4a913c21d1725397e3538e5e878f1a941e34ac78b3e2b1a5f7d02717dd47c60098db48cbb1a8c32e4a258d4a28923edc48d0fb500e635380389b83004c6e0473b83aa1cea12cc25923e1471681391c4a0e740a48395021950e40823c9c5a10f252bbe3458aee9c87004c721429f80260a7a7ebcfd71575073603281cc86ef0d341bb5225856209ba896c44f225938460038e109f871a947e14ab38b662aca611c531184528ce3538a328bdf17bc62a517989be45e242cc46710b13eee2328fbaa01f11c48074fad84863eb27a9c6a51ea52eee2318bba9833004c60c4b6180262d82439c01310e5223e226888ea447149473246e783b61b9a910c6171b4d487e239918a98f3004c63c4ff388063fca804c24720111f9e2ce87e69a2711fc6894ffd8a3e3ff27c2c4531f093c4e1fc8f12a43b08d40f84a8d82f62a3235bc0130d6d088e16b822298b7145462d4cdd8a321bca2b9ccdd0ae527ee0f489faa2ff1aa48bf50818dca420221bc3d9086d403628f900c871f0e841c7521b8dca421a019c1b5006530d612f8c34a43302042648b909be716742628df2a42f292437986f70c7e3fd2907c2a50ded481e00c8017042142de85b8946a3830f4c1c25125a24a24d286ad083241e2712846c675148e0fea122c67f048932ce6598992848b1a041224fa1932e1c0c4d14f198de61bdc7be863f1829375e61081a6966f0cc459b43a5874a1332316c62d0802169432e4aaf80fe08745574d49843a345a049c09312b52ebe24a8ab984ca1b02111cda50446237a52ec5a114b90b761fc82dd0d81091612289648227113420086a302250bae24886c11bae2eba122cd49048a0bac796847d1572110262dc47d08823b3c7964ab99d9e41e2175c95d1a922ae4122813312be2554778907912ae1bcc1758627240d2aee24a82630d810bae24886c104c609840138cc71692399415e8c5b05d60e0c1f6800721192ae68e082459a922aec4aa82451e42095c13082631f4225744ab9063123a24044718953081a2162434c9ab081a26ac496891111e621a44c4424595763524099824508fa11047d083f905bb375c2ad8553023a04d40af42459a922aec4aa813305ba0914127825112ba255c831891d1202238c228885912a6124478c8bae85bb352455d8955042e04cc4ae906312a224dc16e849504ba09946eb891d120238344a942dd92a2255c4af813311c60b744a9849107f22ebc2ad8cc70de63df409b91ae85bb1144186833505ba31d448087c904b62a2455c891c9baf0fe4590855301c2378c1c2830121192ebe1fc855b0aa604740af805b00b2375c5d74abb9a9204cc3608449092211f424a802912be25544ae88e320c6254c55d89510d0a1544405885912012aee360849112a611f44ab849511c6112455d89371e3240ce38289669577167c19a8f26901707840d48f8302e60bfc0d9880a8f1b2aec3c641139826044a78cccc70de63df416582cd0201369610c821d11c935264b290d523361bcc37b8f7d0c7e471c8194c1589021ddc09e8141182a12da080c005000e3c2475e8041075a04042594afb93961f644e64365892e00946a48da5070d044e200874f146a0c342cf8afb06ca158c3138f1881271c0c4b3407380e6044c04952158b4220c2909c96911ca01fc44451738b4245ca908c30d1e19483e4e18997139a24a448689430b422892906d1eb241a13e28f5c3bb23d54836091811d05fd47ae1d98674a3bf16b44874e67a0a2399a88ac92d124624ac4928f1b12413d768f589d896df086c68b464592c23d744ad4133826619fc322485d90ba137c26e824f10be076c5b782ff05720582875c30500353c365f38412999b264469f8e048c8b19144af4c279d76001408c464582661a043224bc38e02259a32ecc1315f5191609986830c8a477c32e9115241a19145e18965026617ac7864bc3a3be19142cc84a321d623544f189d51342263c4d88c270a7a2f0c66650eb92ba483481391df0c8a16644b0860912ae25544a9830d178643aa906d1df0c8a2c9c8e1520792a6310e3518c42a40b0cfc606504b836e1c04145898b209630ba900c30d1b9547ee25984af16d244228f5c9ad133a274478d898aa093)))) (q (q (q (ReplayFast.packedGroup 6 0xdec29586850d02424492585e5004e02ec00480ff188209d421e809886f701a400084810cfe0f7c9478ea1087e11049258343067e0dec865481d8b422892000c67f06ca0f7c94780690002149c29585510d0a1a0482a90d5103a2be4158826f04f23a3240ecac310393a3638189df1232253c4eb8cd71d192b0e07f8005056209da40ec81d21be218a42ed0831232253c4eb8ac30436103c3f94541918a1d1a000c67f00d20f7c8fd8541251e217415982b10eee000440b888106924a22000c0ff00023b0a42ec68106ca0f7c34290d50cfe41549478c3100d247ec25c8af1156209dc40b80f7221213e4198834907760ecc00381d923d619c42cc8627244a09e494f9085210615f442e87f290370eec31148178036005c22343ab8756121443b87ff1036202440b8bad10310d963428069251e19fc13083df0d020d94293852b242a12042f58e3b1c220ac40ea90d115e202ea868d0d118694856130909110c207842f384850052069c0d480bf21a33e0c137436580d24a3c33f826107be43443408069251e19fc13083df090217ac70a8e3b08820d941e2827705660ac4708409980ee0a1c04c51939266253491388f8a1a347ec84881e10bce4832558c05b00b203f402986bb075a0c7242ecacb15621b6466b870324290f7e94782af07be092c0348d09041a05fc0dc8277193a0bf21efc069251e092c57280b9055e22441068d0921a230045439193072e0d2425b84af01ee217427c83b307760f7c27981e10bce19d2098c0b104a204c468452a783ae4a960ba81a6a547277494289d4a42b243490a89c2a53b19d433581bd03c54a662d68b9aa0ab26844ea898f061a4152655c0b91d7502ee43880bb19554a2688484b6a50b167c52c50e9a42625ca868c24f18024344874527d93aa263c2cf8afca1a3093c60090d0a3c3180c4954ea1887e1104750834323c111b6236897f08c6239a236c45f08da23a2932c43f08822da47335253870a0e0c1d883fea453270c4e38b39130947861e28e03896e380c2595145849e3242889d113088d4346293852b08722a1c5e0507395a648a2600c2c118013ece4ba891f144a240a7d0c219044223f27c8c21903f93a8621f8441060a399e1e284b6980b10fc5b484ae854706d41514ac1816209447124131817e0842034c6a9248201a44d38131253219fc4d68719136129fe17e82f710fb046c0b0413180d2269c4d9867f0e0626c2034c68524a629fc33f864f0d021aa49208069056a49f48e78f7d0dee4a1494188db1a0e13ec628903723ce131c39a8df52486492c94440698cfe3ecc9298a7f0cfe1a040348fa1210a31dc200887d125223044e189cd139643544a186310c0621846218449112a1d3c33e8b7b130a1e243e488070f0a1eec9258a2f20e623bc1d0821d01422f74704807b026121f6200908518ee112c73384c71d421c0c49a8cd716be2dec4c887bb24964922034c67f1f421aa4920925314fe21f433f868100d2270c4e58c05130921f6157824b041e492c949406988021aa49209253055e092c107809b14fe19fc8428681089643442a88069098e2b043818cd716be264492588fb117601fc355827910f92b0638189d680d3494c53f86a924820abc125820f013631dc33f864f0d020b5c4ea89eb00d2424c3e487cd151228f42bf91e50b42263c7c889172496478492a88bb1581434622584010b3217946f48335131e1c0c4c84ea1898e112c495894513ae1b0c2808df511e2492c8684e678896100449989d520a24a8c925898f1cce0c342cf87c920aa3a8456581e10bce189c932856294ff1a1434092530d52490461882b50dee29fc37a84fb0a5a189c610929b204e19fc84b92a508024a744e289291182270c4e389cb1286310c1568985121a225465b87c920524512952c99b116a0d8c4918999133a268448382ad12794a7684b9027056a1bd431386f709f6100494e88d3098e1c64564894910f23d7465b889512261fcc2d0862ea547253447c92a1880221543e48ad3244d3e867d089a0a53f1c0c4ef529d93b21c644ee529b849615b294ccc631efa4a0c7f252978b42457294ac9730e362752949c8bb04ed2c062008b0080e701cc13a52918c6216b47504cc38bbe330a628ca871d763144696527b98c63df493b927b116d4a3e33f8f22a51b296c317528b8d9e3c8a944c8f518c63df49418b9ca50f09f46c95285925e318c7be8d5b250714bc940c2c90ded391610c8e44a4ff241c1168e45127949f66318f7d14ea209493dc52f0ded494e33f9253217d49e616382c9206d49de16382c9116d29d61638a74a4a719fc9298f22980b167c602527581fa12cc5cb8274a4a719fc354924118c6234c7be92750a5e494a93acc630dee0b2445b871d23cd49ce17f81bb05f146268c4894c85170a2c4d15271892a3932920d24112c549be9378f7d18b247dc7e4526f8dee3df48fb526d87020524928c3e10a7d49360d481a503720602920d241249a19fc8cd524d8cfe49349288960a4d71fcc7a9524da49a0912934c67f0e3a2592932c5fd0cd948e61658fc8a43709347c44f5584c23d52502ca0512bd2ae62f38ab8940b48e450285190a2e146c27d896724d219fc4aa8957243649944b281e924ba41da934c96724cf19fc931526592a60cd42268fc0a4c725443828964a4c312446ea525da4b2) (ReplayFast.packedGroup 6 0x6de0cc899112fa275c6df8918833321a494a883517d61fd40db8a59131233940cc41b7939e28c40ccc69d0af9065e662898f13ba27ac4d09093122e23e400f84671bc9044e34285510cfe00042518113032e066427d85170a3606dc248925d051629fc7088f35244a09e47ce84d10aba05745f941b78d0a19fc0db82b11c223f947f888db1a5a490c683882524b2100420686c305470cd45b841b78d021a142a8867f036e202c92c885c836f14f41458a3914fe39f478c81b715f232f45d941998226065c00086810d0a19fc0cc84911eaa3c841d1831b05660ac41818e108333044c0cb86810d0a19fc000819900562b1c3408113032e1a1433f819920aa21a463b828b209e1b0c3164199822631dc34086850cfe000429e84a306c6202c51c909715860b8c591419780020abc1258ae5041a06640cb85170a36469a0cbc24b055e0004956819702ba124c1d182679f3a0be20ccc1b904ee0bf40ae88ba832f092c15780010d021a1413b92ad193e2aec0ae84951b223b0407841138d021a1433f8001232a044c28b851b06aa0a8c24885e507f21b0472082d30332099c070819724c106662f282d303310a8e1aa811309f61a04342867f054621a437042a386aa0004089851b0a2e465434086850cfe179c95580292096075c15182d3203e383c1fb81a323f648f2151c1d70bce1a04342867f083e0a8c6f5923c86ab00040898517232a0d5424885e507f21b047d48e4086ab000408985170a360bac27d86810cfe21a495490b90cfe1a044348d7925510bae6008bc08227465434086850cfe000417583551f660d540008681232a0bac33f90850d0a1aa42f392ab0052044c25582a5242a191a255d2ab0bce1a1433f827701fa03dc89982a320960fc4865855b1a3a1af40ee81a90366291a151c1d7083e0a8c33641139f1e263c4d889dd022626821aac0010d02465417592af10d20d541f884ab1a4612e490a92909a470fc402e84af1c160f5c7e84ce59a462622255c6810d0a19fc35492710956125467244ab9f1e263c4d889a1061a10041efc44d16ed0bae2f282ea86ab19fc340800107be43741608af104ee46541aa8ea7255a44cc45d86bd0ab6155c10a83f709560cbc18380189d4f4abc340886904a2389404d8f2513be268c4d98d3f214a3a9c4c84f258d0219fc93e90d121aa21a463b92b114b21f9452d919b0b0215fc19a8f24a56326a44e78401089a3a9a93ec9dd24fa2682957c00107be465434085e718024aac1758bc107e24abc07f91330ab2134468e832f03ba3dbc33952af896612dc68e81dd165d4ab613b88bb041d2f0675d8bc0a557179c5d74c01849e300292dc9e512fa1c6c4f551df804a099408c51958cfe4262181c3ed0aa6156c25c815d212e0c0c1b2513589223d5455d925a9e6b0fcc2a48f9d20223cd40224bf3a1be06dc5d98af911f10c0e1458c770606413c57c86c324be114403f840117e50c0e4ee89d5122e0c0c8cc41998bca066433a8aaf9bd60a8a169ce0f226a0b4a323c9a3136625f44a7893511f60e9613e8aae84f726c44d089eb11aa25ec4a6893311f24654323845104f61e245449199074a463a8cac97b055246527ebc17f04192cce4b6893911ca2bf62008854958f3f5c42ecac710d22172512c3f10a2e19cc0ef82ed1a3a1562434cb3323be261a42ed08510ba4ab451292ab15fa21a2955c9a908024aaa42ec9df1366264449a833510b94ab682e863110d14aae4d4865d139d28965128920958f264c4cd897f158e2662512c9891276261c51289049faf3f5c28d8ea09017179c4058baf00514aa64d889a113ba27ac4c7909320f5477e8ef89cea4ff25ac93f89228dc341546bc86e0a53f25d4481891f144a24e2948c9a3214a4a4294acfa10db1434638289689f67415437090d121aa3ee459987051f654a4666689d69f43180c7dc46e1934626444be89d7129e24d448c827d1f421b82865d0cb092a154a938c9b1134227544c78933122e49c447c528992d625d44b68969188625ca93acb9d1cba40dc7f29243104a356c938c40110b14856382897512da25a44b98f1d12d548060d981729de7347477951fb836618928d6c96d0e0a26c2151c2a304dd107e02c805d184209dc13781a301ee107a868d0d11299466e3828974a32b26c44d08933155e23e289ac1bb0ce5437e4d189b3129e24d45d988faa1ab1c144b550d18e0a24e2865c559226612ca825c8b71a0e3f944128ff11a5a2e745198d5aa09320947f88fe52486236c9488e5ca02307445374f199576098c0ae84951c9a3b062f8819d05f93a86131815d24e139f64ef89b31a7e42944c889e513ae2dfc73e8c3a9783093c5e080bf041d3a360ae84950aad18b60db8401212e18b44e79201131118b60db82e3212e412c4c3862d13a1375e8ca893e982b40442fd4b23a26a1c0482589d095f31c0447a4ac393be412476089d6947327744ea8ec1147129fe8c4894e947346b44ee43df81fa0b0c13b4069a52a2742000c069000214a41228dfb0cfe1a141ef92751e32456437b43df8a523c1451c8cd90dee0b1c1628a2907be305251ccdff14710f7e1eb9288800319fc000919a86f7098443081e10bce121463380291bad0d9649a8b23126502ee0ec82b714fd026692188251cba2e746ad8bad206d0006947806907be0d9433f80010902)) (q (ReplayFast.packedGroup 6 0x163a62dc6430de53006165918497e73fd437b4bdb8a5a14bc0034bc1800a001c0054bb38a5a2b6a1ffc5cd07fd2cce2978e6486a30d4410c4af982f2093c6578c7e95e324744aa8951126e28cc4714ac792c21c6c4b24aaf836e0c1410c48978baa05e41278f4f0b2a28a463f46bf966625aa0cbc0bd250602f400081970b9a318c7be83ff8c6e3e1a0cbc197017a000415a867f1bf6461466386bf0a5a479c00283a580161c646834197817a0e942968197000a0b1c5784197817a0e94296819700020ffc1d5c2c723090e960cb83a5000202f41bd83ab07ff001c8f38e19116d0eae05e8adb00010e9600080bd06f62b6c002437b858e3d1a197c3b307fd09ee320834b0b1d065e05e80010a32331c56d867f032d02f605e827b01fa051413b40bd955e000405e85cd04f62c8c10c832f0a721a041a3837b069a107c3428af107550cbe5918ac70c76076459d87f7063b15245374171876e0cba05ec27b017a19fc28d9090817b19fc8488001074a17542e3868502e21874557827b0a2e440c1588f29017a2bc48e640bd9a3a2abc000827b0a2e440c1d285c70c3a01bc004831d0b160c1405e44ad9a7e0c6a05ecaaf000209ec28b91030562145434283a50b8e174c2ea802b09f602f42a88ea11562489493882790e02437a18ec2b1060e12b41ca831c874b000413d8b23083e440c578821900362be4357834104de0004578827b155e2aec44b868509f609e414285510d0245ec0b990df21da0e943809270972f25ec154894c955f000413d9195155e19fc28d8f22955f17343428b230cfe107c5578af10c592abe2e68b23083e001c31d86c30d022abc3364b2387b20f742c74b1993ca275c2d8899095f314e43578218958f146c35c8ac3800a18b2361c1bd037216421aac9a313ca275c59c899084f70d54000827b0d86173431c83f1036e19cc33581af05b92ac64ce906714eb274447a891310b2262a51cc34f1e591b0e000835504f6017433f91951472171c30e806f081a473407f8af1096e0abc1eb86c2947300040db84af096e134407f805706960c1c2c783d114121a041974a09957612441c28f55004d191e65d89928957268c92489b285bb3474257427b80020d5416e85cd09f218b42558ef309a209ec7ce81df1412001c1598b31193509ee1aa800105ba173427c862d04f6282435d8c2b060a3c4c3234a098b9a016420f826e8c8f09ec00082dd0b9a0d5427c84ab097229d433f86850946163c10c85950c7603f434090850a7a09c42a882a5058605f463e92ab1412191c8d6870512d625cc2008be7242509ee00082dd0b9a0d5427c84ab097218b47798a750cfe1a14842853d094609e40d680330cda19d431d83f9000e1aec34080fd060a154413b8595054a0b0c0be92ab04f6191c94a88350e0a1efc874896a85bb0d5433f80011472171c30e85d50d0a13e40b891cd232a3bcc0218f29050a440c07e905305b929d63578f2c85bb13e48e685d50b8e1a140b8867f0c3a12dc25983051a3a0b746c2827294730d5433f800106061a1427c801b09560c142688d1d0d76016420f86810c3a46547948f9d1f7a05c2504c9eb129a25ec154827a940b34bc4eb44f981fe13e451b486d8b1a19ba426c84d134121760208b18909b272c22589b086ab000461885cd06aa18e40db858f096e0d2c7874355986219fc1aa80010b9a107c1598f228dc3363448446c387a6213227ccf9f17b5107e10c80bf145216421aacc3115e200042e6841f0c720d542c7441f883e2bc400085cd0c5a12ac5588219000e0d040ec863b18cd107e33f8af10002173431684ab083e0c1435d84b70c7603dc2c884f903720eec1d9866e8c5b006400d8594895712bc25980fd21d6086220fc67f000217342ca858f184203f43428b9704e510361a58a08874b09840bb81d503410e8e003881686ab0d2c00d431b9346264449a891911f621644eb43038b2a163c0e0864a85d717540bb8594820b041443642dd8c962132122cd47139908662ca8c210b1d079e02c864a836f0f5c1e9858e822716441ed8594800300040898c5b0a32331c1228dfb058e0b2433f85510d0a1a04469819924f63df413e8c51206e236c0db82192556180c43f8e5c8333044c34086850cfe000428c8245198e1bcc16282c71bf6316c16e849103320fb41eb85530ab6187425b8d1d01fe4074136913323be079c83e4069a12e01a42b2871b0fca2764946894885bb044c340867f000214643798627048a331c62d82dd07ae12bc25b84d101fe0cbc7b742dd85920b1c9218a75000e40dc00288db1a0e3f940058609188506de16482c7054a356c53a927718a2341c7f283a5173906661648197858e49dc00380051d55044e00086a90aa2044c50285150489044e00081130a2a11f479684410332065c0db8e1507463aec158831a836f14542208199180a13447ce826f055e0ac4932877702ba0f342ad41978002044c28a847d08821a040cb91950bca0b720ccc0fd028209da0cbc11300021454796833108fa1a0434285510cfe301425c819724ca4264955886920aa42148548fb9033209f494f896a833342a494a8199106a2eac93f41978002044c28a8f2d16d212dc07e847d180a135425c83310d02154433f8d4f02be46542ad908507c20fc43bb82eb058221a41378279032e06dc4b587051345) (ReplayFast.packedGroup 6 0x22dc6fd810094a347cc7158f5a8ae70e9428c84d314a23372297c3a50a321bdc2698f368a5b004c3974529874a146466e81c30ded0f4e64781c30de50e9603783a50a521bcc37b81c307a60e8c5da8f7d032e0ad41bd43a580de14b42b9800117662a641d2852f166630cc85f43a5800a001c8f383ff07492a6669991850c8642fc37985cd1e6515ce296857300de2f245ed8a98982b054473c4bdba2b630525e4c52d22a2473c8124a99a3ae490242bce511f8515ce8a8902515322ecc619926f0a5e135a296c06f0ae6215c2968001176630041ff8005000e479c0058725248a22da296c57310ae2f2459382bb0a5a3d8c2b98bc9164e14b415d86f517b619246c88eaa9793215c1bd8f7d247239f242bc52f18b915ce33f85729033348c4d645738ae620647608857165a2f2242bc8191d82215c2b98eab80de3aaa42bcbb3186634cc37b885723ed3b0640c85730a5a14bc8e8857300de20645ed8eab94064902753c8211f852f6e297852d1a662f6c700800523ce1c7c0058e758c6e230a40cc57312a2256c39189628ae701bc0cb86871dfe408c2b98e751bf614b42978d9117b640dc7008c51104a00148f38fe511b61e6c34588191be710047e18821104e207c5448a3d15fe48642818df29ceb01bc0cb837b1d4e4a0c7be8e750ded3a9e037819706f614b42978c631cfb38047f191e68ae701bc0cb8bb3250615cc6998dfb056a2f6c700800523ce2ad442945738ae61bd473ac2c724ee380439191e68ae7190c31b85731c0122060028e031e12001444083989cb71a9c73a4e558b8a163a237c46f11d211844774e47815e396a1e9c141027a0f4c53e43a3800a0e8a71cc079197d37be0098dee9c4f252410f892e9b470a949154a8f8dee2b6c15a91c6898b13145478ba499db05e46764b47844a24da54eca23168d299e2de89e1153a27422dec5bd1b4624522d8c5b113c227442da898a8b63299c2d8898c9c33263418689d2941f265c50789c29c1700247054e11a19a2552533c5af14cd383e4a98b3912b9382e19f8f74942705a402245038a06284a6f8c1971eb5370e2e38218952b356c54a8e5c9b7f31447ad4d95842e3e2467b411b85ee0bf47ce8fab036a046c1504d91857a30fa6bcc95f0b52254a6a7c4d91312351e2da89ce9a471a9c4a44c9b8bae326a53dc9c31b1a243240bca7b131216ec4ec432ba452265a037c06f0656205c28c911a99b3270c38a89d4997b1a2434191d712c5036e17d80db05ed32ee02f82fa988f05e462343d387a612da651c48d1b8507160bd81c4990b18dc2e7859298c3093401292a698b334c444e4c45804a390254ec5b7122529564fd89f5126128de8c88f1711bd0cae03786830d120cac8129127099e121c54e8aa1095e154c1f68c2b084a1a446b143d387a631123c5c25f0f15220602083951c4d1dde77b8dd284f7009c1c0406f80de1a0c13d86891102336437b81c3146e40943bb9150946f133c723488184f61a240378683102e133c25783891102316451b898d13b6279c4d78a5513c131665968dfb179128de13d88810d1237ec8ff488184f6205c26784af153a1a243419127146e0fdc1f883990de618fc440813d0ded205e3418689204a454440b827b0d12475c3448683182b37ec8a84bc98de618f473281009543122c6ca4a7b8b4616a44c54a558d8a18a43008c15180528de54e84cf21b615642459132902f1a0c937435f86620d7c88947779efa0afc3bb45f583b632122c3c1dd02ce06a227cc02b01cd13662ce85a9130d09ee34485190a5e14b4341911104f61a2428c8683239e454223cc1dd035206cc33743a794f60daa1bdc573226109ee3418689065501be346827b00de18dc66c427b84f61364341806f08f2409213dc37b0c86190413d806f0a5212cc0808df102761abc550437b99b201ba13dc06f08f20e9c294837b04f6336432084f9250619042068a55020911e6294916d153a487c03a86ae874f0e9c26c8cba874f1a0c2fa806f0a5212bc2598d7b102e316c1d386410b0e467c08043a78a5212cc65183a7027a0aec83a88c3084a0d3c23c83c5088d205e29484b3095e0dec51b80fd1102205a533c5bb130d16c62d889d28dfb278c2d789d480df01bc61986832272299a1d3c4b3095e1bf409e82cf02f20e9c4614a6780de12bc259868318b61a245d986f7027a0014533406f8a5a14bc0378f5b0d0614643448a999a664542037c06f0c6e2a64379440d881a001a54cc52f0a5a146403786830d12318c88844d79532479a037c68d18b2135c630806f1af62f2430e4c618d0631641bd8c61099e2a742578a3701fa1a24533c88114ce32f2630c68318c245243418c5906f612cc51b80fd0d121bcc3208cbc98c331641bd840d2506001a62cc6830a3214bc29683ab18b22f6c7ec427b86f643646bd827b0d75135e630837b1a9e348c31b86fd05923e1c13d84d7146e299a26bcf8709ae015c07f84b707960f4c2c9817d03ba19bc0da8ec29a4731846a38d229a9f0dec0fb8fc5058a190471c8c509a8f0dec2678a9d095e28dc07e888114ce0d42697c7131a0d348e3448cba986f054461b4cbd9c0239546834c618a5a14bc65e863718c133964e9860313cd331e2da85b7120932f6344851919771a0c8124c9f9eda0e6470180411dd1326e0bb859298c331847c34c7f860a))) (q (q (ReplayFast.packedGroup 6 0x36c02e8493092e399c73c806d186a07cc5d4433d851e059c06d80a70926125c12f80251b22399c73c83eb19a60e02147c01704be022c0ab8cbe82cf005c012825f02a2039c02c80a70926125c7338e79186a01b40f982b9186d01b612f802500d9036e0538493092e097c01280db010e00146c881d51cce069c610902507ea19bc1dc838081b7029c24984971cce029c2498497204a030612f80250b0e011412f802503c20fd46128381062a0062053c01704be00940768b2509de021c34580a70182059c06d828f01b6030400b878b02a2009412f80ed011e175c3478ec1000e3102147c36d1c820e0c92983b10b0e011206dc017004a1a2c592836d002e1e2c012825f01da021c060815100360d040038b8503aa49340d381f3017e036a0b3d205088904ce0b381db1869030665b868b002e009412f80ed010e2c94733902504be00940f083ef034e0e1419e8018814f1a2c00b8025164a029c1b68cea814f005c3c58151004a097c0768087164a01c48828025002e1e2c0a88b25088601c629a806f0a71005e3458071018204cc2f180ab0bd218740538016830314c421f40a79cc213bc09980b10d22029c06085eb02c6178c012833f051e0dfc18a8fab008a059c3738d85030113be12f808b0737055c652428fa1620c1c1d483cb073501c606085eb026602ac2f48e61004a01c400b833f06fe0a3c1f9902486e3289c4f0428f9cc2097c1478ca502ae3642147c25f011603447614071826602ac12f807101a2055c6c88315002d0966373804480e3398412f8ca501163b0c18a80708267097c09980ad051e022c068868b06e209641f683f31d760adc76142599cc20304099868b06e217ac2f48ad71e2a0aec291825886e303041b6c5eb1ccd0a3e06085eb0bd2398412f828f194904ce34880c10bd617a4730825f004a04cc726828f82ba33720b1c06f02c504ce06085e3203a17a40538e6104be009402d8059028205440a18ca50116364c1b6837106ae0c147798f1502661aec14784ee826704cc70184ee9de7050476183bd0c3a380e14c82f89b27050476185eb0bd201c418a837f07e63372653c40308022692060ce6104be03040a88ca5014e02b40128141249a07cc17c40c1814e398412f8025018232946c9815d0d0a329c75d8ceb067a0f6c00b80a90d1606040d382ed0df2417a653ce611b26029c12f802503aa069c0ba8d23194d03060538e6104be0094043808b01a201c47018383067a0cfc75d80c103aa4a92701c071062a3eac02281db1c05029e730825f004a175c76080a71d760d146c98385010e0f445718ad90181029e2eb825f004a3984053814102a2014c652834101160e141c183b11d873eac8f480449d8305dc0ea81a69d570d141f583809cf307848124e61892e124c06b8e610eb23372730ce6104be035c24984970532399c81281e11652309454f82bf017d399e2f490249cc3124c24b8e518d16417a701ce03034e0bd410581809c07017402c81d5034e02fc17a4d9384be009465283850706055c1d88d919f5640140224d2381560cfc00b4ca78302017402c8ca699bb1a2c8124cd3877219d48124ca786ae320600480c098bb0af417e4bdb892640925e4c3d107ba156a5dac1e90aa1293e1108a4f0c5d2ece31489de9667100c4e043a3888202bc1d140c98192096e05e89668193096c49a89a3049e099447d807f04c225f410b89c1080603244e6867f13d63d8413e84c11b2644943bd878321322a4c5bd86810832420c1848519068e3c4a064c9a3080624d406488fa953301bc4ac4a95880a3202387c06f213e13ec56b8a9513d2252c4f086c90c561c3438789c912f2145428b851b0d0e1a244d78e0113a6267c200872f1ba21f24420891510aa1bbc0ea88f7054a057473c4a9580de2b5c27d909f17961a1c44085150d121a2c54a89e51292274483389ad133a24bc364844f043e47c45bd872f00f201fc40f87c911ea1adc217815d0b6e16d404d89131316097c65f4a9580de2b5c34386890d161c1c4eb901521e629f62ff85af144b2db435b488199a643822c2c3310b0904a609481fa904b25b4227896a8a33268c85789d6874b38644cf410192d61c6c4ce406f874a040428c806f000220940cb867f1866470a412c101074a146403780011766316c0cb8b33110114be0d781b505f514a675d8a871529040629481010a5e3df44f045ef912a39ba297c10112c6193c08085290a5e279c89183a50a3237ea297cbb3074a14648f94529820214a4700928312c5040629783a50a3217bc5d98133104a040431e8a250df1040629781010d9e47fa412c5ef104a0402440c3a50a32001c44045ef8bde0e94294852f12a229469118f5a8a5f14a41d2851925063b2c2978c8f0de60e8c514915907ae29f423f8e668a5f0e9428c8dfb0a5204042f7852f104b3df4891452f8e2614bc9418013074a01bc46d8fe5104a31440038005116e1004227800b056a09dc07b8e611ab6087c44a88210d6e3f0c2cc85ab0b5240dc72e92430c3e078465345ef8e2e04022b9c6070e9114be36783a50a322ecc37986f70c6e17ba080c10112ca040429492831a0e3df41d285191bf6449a080c52f0a520e9428c810114a214bc1d285190dee134c66e85730c92001c8bc8865212a380a080c52f074a337428c8bb318660014003800b0e42) (ReplayFast.packedGroup 6 0x5419281190aa114de77e8e330f990c962f38a9a823302646968ff10d420724003800500363d6c34180bd117e1b2c19281191fca142c22b90371702412222bd243000e001443b8403013207a40e480150abe0c3493a8ea123ce12ec7864119864a490c00380050d0621dc7ad80bd117e100c72e81e9002a3aec340880910b22e74131848502310c967ad8ff10d0602f445f8007000a21dc04c8d2d00360054445924b23ce14dc5ce84bb17b23f942408c0c81333aec00380050132092c57287e281331a0c003800510ee2fe4192824f1d762a1c5308d5b0bbe2e7403f801b002a115c7f280990002297c44584810a6e10fa52fc007000a21dc45f84031cba07249218eeb1f3d0266003800500362a1c5c08a5f0131115e003800517f20c941278ff10bbe2e7445b8ebb150e29846ad801b002a109c6138b8108ae49d2613c4271fe2001c002887711b6000445f850b184e1a7c03f81c9000e001400d801516020cd492184579116115a613c001117e001c00288770392006c00a84bb23ce4124445c49111152fe6003800522961f8a2efc007000a094490344578e22479a192c007000a481a12ec6cd1ba107261ba868306ea11240038005002a21dc22b8fe508a22e740e48685184d07260028007002a006c224837510ee115c7f2844b23ce1134921888b001611445ce8325042e098c12e8265116e356c72e81c91b1e177c40481850ee22b2c5698bf89bb310440f84d8f86ea001c002887708ae3f9400a801b089211349218c418d023102445c5e51bb1115e22490e6870702340ac80e886eb0014003837500163804224871310c621c47f2844f1ce50dd67008449000e00141ba8877089e115a1bace010892001c002801b1d760dd42218f8886eb0e0c7008449000e00141ba887111150dd62248007000a006c00a83751f6621c46c74fb387f20dfa1bac449000e00141ba8b9d08ba115e4388fe486eb236c22b83749f532b2c5b244578892001c00280151d76138c2108d0701d2057438b88b686eb0c242248007000a1a446ad84571b1e176c1ba85e91012397411a8b650fde1e142ae815d116e07b413e87ff8d12218a22bc007000a006c22b43839c020e0c00380052486363c2328877003611c45ce84579d762c721c1ce010892001c002801b002a3aec1c283f923ce222c2308a6b10ed0c962248007000a006c00a85990706236c22b8e010b3a16a42d1832488af0e0c46d8007000a115c005859b1f3d115e2cc8449000e001400d80151d763ea49218681188229ac7d492430892001c002801b002a1664340838311b620242d087ff070a0fe48f38fe5196e115c5ce4fa98706236c2cf8f9f8d0240da561c00715850e0e0028a87000e006c2cc8594864b2f0481b924307060e1419283f910ee11848f34f89800e001400d80151b1e222c1fc85cf07093e1e23d834708893df64998713125d3dd609184f687630ec41db85589edf268c26389ea9edb36146bb89be887b10f40a182189ed312047b1c3470ba62b3621f8b230432050c22143e3861a16e423183e3159a2ce27a6cf690b293d1e51e91b89a6b34d46a580af1fd927f611b81ee8c5b27f41a681790b963d343164f3792a21c5c34589649e6b390402d8ceb1e53154c2ad815f823a057a792c3db07093c661c686330bf53c5e2488f549e1f16dc77c86b69dff22f403788d889eb00fc27a4ef3880625940cb89be9c370c0470d4e61934e10044cb4d738a1635ca69fcd3f00de321a6efcddf1cc13b0e0be8592990f321c65389929cf346044b34ce799ce2532730d137040138b666b89ea9c0726dc30189be9127224c4d24d93909e105c6c2c98f061a2752398c30d0e6133761fb929c99a70c342dc8730990f329c6434c37937e2f6e382896e976f25ec260896a97531b0c59d4b819caa18e46e14af98a4238b23e1c7c3019d29c60cb895a944f05d45c046bb88ee21c229cc0a10d4e115c762453593ae0d6428c85350a7227a2305c60b0e8914e62da90a08a6b1efc4d183590a3214d429c89cd0d76100c436c25b13811aee20984c70dcd14e643683591346275c0f48beb0a7225f440586ba90db27945f589a31672275a29ac35917d614d433f8b1910da27aa29ac9a308ce23ec22f89cd13ae14e429a897d13be173455d486d86b214644eb89e50c12159a29cc53904fa1b9e33f89ea8a730d644d189d705ae2fac29c92ab0d77246459a8a588a731dfc92b453593462fac94244ef80fe119c20b43eb929e420c0ff437382f229c2062c7e50fde288c39b878503fe061c06281f086df17844df89cb097626821b6c46d130a119c477433d9a1a084410785210a3a02fa18cc21f051f16d46e041958baa2be20b3c4a30892125c247898b133a0c3425d8d50826706dc1cc40db828601c2060cae313fa0ae451440a786820c641c04019804a097c76081e1176e30d45438151003206c417f4019804a005c0f0825f176e30d400c8151008a305417f8141023e039a00cc04100860fd40b983230c3e21b41c0401784be009400b828f01b6175c7608133008a029c0f08bb702ce2a1c0a880e7010e03041a0801882cf0fd47558639077219ba053c0a7092e1a2c5ed413381b6175c09940db8d16036a06ec19505fd036e0538493092e005c06d837306de40940f0905f15d2317c03640db814e0cf406e828f02ce)) (q (ReplayFast.packedGroup 6 0x2a1c0068d2d03e602647008577173a005c6ad821f221e001c00284452486005c6ad81571d762a1c0068d2d03e6479c04c8e01002607243cd816110121f6c6c388771be63f922bbc81f15fe20845448d2d00de22fc8f380991c02001c002801b1d76151e54a8fe514d621dc7f985299ab61a2c26b4161903e2bfc4108a891d762a1c0068d2d00de22fc0f991e70132380400380050036178c2948b9d02c22a540208fe52026356c5358ff310ed14a62bd8ebb150e00340f991e701323804003800500da07844294445903e2bfc4108ad3151201bc45f81f323ce026470081c9000e001400d8ebb1f0a3f942228b9d163a21dc25d840308260c3481b871f178207842ee86ba888b207c57f806f117e07cc8f38f851fca0d6404c8007000a030c22284a110e111160f980991c020b6634484d683e7001c00281f31fca0b640f98fe5088a490c04c8e010dda236c2d481830392001c0028547181a11fc5ce857710421adc807822b0a5221ba2bbc0070a8e07cc7f28005181a11cc43b84452486026470086ed11b616a42bb8bc103c22b2c56986bb0bba296440447978d962c7a2a3c1f31fca111492180991c021bb446d85a90aee2f040f081c9000e001400a8a870a8e40dc2ee81a7042e1adc4108ad30d7621dc23988708a8f07cc7f28515117e1b9437688db0aee2f0422292430306026470081c9000e00143cb847f08e6151c5ce8877061a100c0088d5b0a521d645f28a9e8f2f07cc8738fe48023403c03f80108ddb15dc5e08007000a006c54385d10b2915de0f98fe5000e001454d82d99fe2403416c44458132380400380050036005475d847b088a40343cb843387f217a41c241f38132380400981c9000e001475d8a8708663fc4037800d117e34b420281f3001615dc6ad821f149e28042c9c0991c02001c002801b150e16642d1859511b515de002800700160264700868b1a5d07ce2198ff100de22fc2028ebb150e003469680991c0207240038005002a07842bb85e90ba2177492188db10120cd42c98d5b04a6067c0f98b9d045631d45f087e683e7094c0ae91bd03e6039a2c9c5770ba2236c0038005013238042f49243066a16640f084331fe201bc45f84051d762a1c0068d2d0026072410f86b71042207c3978aff0d8e31d43f18863173a0a248de457783c210cc7f8806f117e101475d8a87001a34b404c8e01000e001400d8015034e068c129825f1ab62e7405086ed248615dc46d86370b251bb61fc83810cea15d4900457798322f8480744338132380400981c9000e001400a8a870aee490c46188db158616a419a81e11052069c10b8253048e097c35b8d5b1a5a2e74413881f014228f45118aff10e6282c3768432905315dc92180991c02230c46d85a915860724003800502c622fc77e87cf10521adc37f821720422bbc43148c38dca001c002801b150e165446185d10c9515de0038005003600545438ac303c20fe42f481a3070a0e0433a84870aee297a561c007000a002c54dc0990e0e3802534c1e10bd2320a52fc3b906591aee0038005002a2a1c0d3821704a6097c6ad8b931739026600380050132002c35d8ff10e023a1a35dc681000e00141108fe500de22fc20286bb11b61a8c04c800b1012293c5bd87e514d2234a527c06f0d9a22fa328c7710fe60614328857e8fa31f3c21746bb84423f943e88ff1149e1a9c56185d30d061aea527c7d11b7e3fc23e8c0990dca440a392c6f50c4e293a01bc0370afd1aee03788bf0b32490c003800510ee0264005801b1b8620242ff8a5685b337ec3f14221844234b4873847d23ce12145ce8007000a1aec43b809900161c3438c8ff110c601bc34588bf1ab6100c25d8d488443439c23e91e7000a001c04c800b1d762a1c392870d116e3fc412582018576084a08ccc510fc50266003800501321aec52f40998d0602646968fe50d4e001c002801b002a0b64921888b00e2046445b8a9b1cba08848f38b81092e2e7405087111fe201bc45f85390fa21e4490782009703001c002801b002a0b6492185e518812a6e16c92430d06297c7f28a9b196e2e7252fc2d92486179400380050036005452f4a9b800e001434188770036005416c92431116479c08c88b7013234b43888ff100de1a1445f85df1ab50b6634182d894c3303c63a42d98392001c00288770d0220241868a610b32173400088bf080639dc00380050d02202453085cd11b6179c72e8877061a0264696879b05b21a146ad4a61800e001443b868110120c3404c8d2d039237c445f84031586236c352867f1a0e1b1c2608f0c8bb328d42b44457982618ba08cc0991a5a072400380050036005408c806f07fe22fc46d86a50bb2115c7f286830cfe21dc683840309821b1c530924324223e7a530c68314bf1204620445782321a146ad806f117e02646968007000a006c00a84572486222c341924b23ce21dc5ce85df897613f46fa4457884e04643428d5b013234b41ff88db0d4a01bc45f8a87000e001400a832506b21a0c33f8d070d021b1c22b88088bb3001c0028015013234b408c83ff11b61a9403788bf039216642f292430bb23f9419a84050b0237a43fc80a10f9e2e747c28ea123cd176608c83ff11b6001c00285d91012179492180991a5a1a9403788bf039219fc35d8d0710ee1b1c20184c1242104665438007000a) (ReplayFast.packedGroup 6 0x1b8c172883e9fcb085c67a8cf711fa08dc46e8fe51232057437f891705f20a244804fa583b23e927f2c15d1fc70aec7ec82fc9f3f2c9c9118f9e9fb30aec59392230dea148c0de80049f8b2434384871f1232244c59382bb24723a6c31b863d01b63bea7dec15d1f67124c2ae41c9839223a27a6cf4d0b1d3e7e29180049f1305140384efd8fc61bda764c1ab03c53aee4b5872113393a56391896a9913148c6444a2d8dee28b437a4e8f87ba01c20f2c2f905fe06ec0f24c898a4a0012059c0b300a531c62e881790b2a16446388a0a945709345154c7192ce31c464482149d13121c23d8d3e9d0f04dc09a82149cfb26d438189c09ceb100c34189a09ce71bcc37a8c631cd305140024e5d848e2b92725c71913c9390651a8b389c67117c5bb432f865e390270bc0f51b5538064b6891f127237d44724df18a8e1f22516c3dd1bfe01c242ac929134e23bc5c48a2d10a937be56e8dc31bd30b2416380049b872b7437b91851b7f14cc0024d8f91da23846c788f29b3b26ec4a489d91b1f1a947444d8796be2d026adc2711f9e045c0224d4588a236746944d2f8d4a43c20f9c2bf057a07ca173c2e71fcd34b61a0831706f9345e1a68cd7887e147421ec443087a10fa667d17f135e23dc22d898c988323d4234899c981b11bc8328c0d089210fc28f8c4088df11bc8ba4c418d5a11246069065087e110c0a18c4118eb1a2c56b4c5188d22552623c86b0ab931062e78c2796460862606d065068e1ab635688f7133e119c4c64bf9930a13fc4c84be5828639325dfc2b300092e7602284f103b646f20c6cb9d177e0bdc0ea818d17831644089864a977f04dc88b841e973b0bfc17c818d199e16425c0c70713a12c7647d822b129d2b162238441068e128202bc707137501562e881e10341014e029805700aa001244fc519113d2b0e7ce82b305f52af60ae84930f152a6e4d1891911f62d5c49a4a9584363512535c263090a1b0252fc68119ad293e69f89b3095628b49234a0b8c7618e400248db8ab2155c1fc849e91af142c4df48c390be0be245fc34519bd1dd63ba86b6916f23ac4848981132621644d44877938616cc4864871936e16cc485486f93aa16cc48b48638a6214cc1a38c9b0009214e1218d0890531104404c0ab0d5d1ffe31b8d4a8867124c012843289b702847048bbf171d057e0af855285970b2c1668c47000905960128d0d0162136c09c81648fc714cc29881f28fb7097c55e479b8806142c56247958a163b22376c2570d811aee4c588f5196e244a34dc899113a234465b88b08b270b3400243d38d36235a0e4c30d11cd04666759252820b03cc13a40158a3e0f4a003c5ff1331001600a9037000e0014734800b800e001400d800b01321c4c7004015802a3fc400280070036002c2c98529013238040e485ff1449006e00a8ff103e639d446d401583e6236c08c8e5d013238040e48007000a006c00a86e50e0e1bfc3848bc110c6479c3458d5b046a041440485b70d6e20845658569061200f49218a591ce504160f988db000e001400d81050b8a440a33bc5b710610d9e0f881ed02161e5216cc01f06cd07ce00380050132380408c8e5d0b56072416c88630d16356c11a86b7104e28f40f98b9b1fe10b6604c8e0103e61bfc7f841f38232397404c8e010b56072475d8007000a01bc45f85290d6e20840f9840508063f9443b8aa305b114a608c8e5d0132380475d8007150e001411c8529116d07ce04c8e01002601bc45f81f31c96341a0f9cacb000e00140f988090132380408c8e5d0b56004c0e4879b0d121a2c43b8d5b046a1adc207882714b228f43f18c5109af0f1c33b428d8026151a0f9c1191cba02647008ebb000e2a1c00281f3116e14a414687ff039201bc45f80991c02046472e85ab03e622dc0028a87000e3aec29486b7051a1b3c26b8aa31fca10146f74529842e08a4100886e851b001c00288770d0e341c03788bf0806046472e80991c0216ac0e48def0d6d07ce04c8e01000e00147474119823214a46834119800e001473981f31fe2001c0028119001a22dc04c8e01000e00141468e171ab50a360f98ff100de22fc36681f31fe2003445b80991c0201bc45f828d0806004c74a45779042151e366872e851b07cc7f8828d1fca0a940068099191e39f2146c2a503e63fc40378547051a3d6a2a3c1f31fe2001c002852910c601bc45f82a50fc61b340f98ff1001a22dc04c8e01046201bc45f8405002607242a388db0e5e208435b8593156a2f022a3c1f31fe2314400380050132380400981c90d121a1c43b8857101114a600688b701321c5c700428d800a356c13b8103051a09ba0f9c0991c02003438588b6801b026470081f323ce00343848ff0801b07cc8f380991c02001c0028015150e01bc45f800d0b32164c5e081e1034e085c129825f1ab62e740b082d910ed058625d84031a2d003675d8a87001a34b40f980991c0207240b086b7043e14a20b0ca8703e6479c04c8e01000e001400d816111b6214c0f08c85088b174431b8c6682c305842229243103e2bfc4108a891d762a1c0068d2d00de22fc0f991e7013238040038005003615dc2a38b9c8aef3aec543800d1a5a01bc45f81f323ce02647008007000a005400b878b04be039c6ad8483091a01e410f8fe510ee12ec14f4161888a490c4108ad31d76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c61047e9a05a22420b3c89b153a1dea055c8910156059c81f40ab82ce279405589ad04c61a0c340899d20ce274433f88c7131611348228abb0baa244c0158dfd00f23baa0b3c891015626b403789bb080a1b1c3f488191292059c4bb8685125e09f470e41678fd202ac40c806f13761b1c36789ad080a098c3418ae30d0226744e38ac92376112c0b386c10ba648444c54167815626b457189c700de26ec3408ac90fd22064363840517ce059a3f4c06f13761b1c36786830d02267426090970fd20aec1288c691fb6083a3f4c2510d0227444bb902d092a1b042a8859904fa1fa436c4ae3892a098c55d815d0ba61754699922300563e7c7264aaf856a0be2463c4970797174c36040ab9ed202ac6f7896081571a14361813112921214497919504c619fc4f183cb122600ac10d90470d0605746fe80ef00f2026c05581f1012e1dec08f8a2318720be21e5c5d507962aec4e3489792ee279438288918cfe278a361c01313c2279434e869f0d4227644d689490d8604c6128848513fe04c4357c8910d5d04c624289ff069e34340a281308d87004c4f08685112e004c4f089e5015224bc361899d0d42252434e89d90cf2065453a489780261a044f046c380261a0c4f0464b828a107a054c0a90c962792054c01313c2229c054801313c2174c0ca818d103102a600989e10ba601bc4dd89130cfe1a0c2a8818d13c626744d688190982231c05488f516ae1ae65458b888153174c128820f015202b47e68c168c97004c4f0869d0d3e27647b489ac8b1b0994206c5d50d810f2e29e8c3086a335ec61583cb004a4702181d20102e6010c84641b78baa06da111c22311c2246c117893885bb069c0d281dd02e503ee34180bd817a03ec037867f05ba4aac79142dd817a01bc8ca40bd81f600042ea8a6b017906366b78ad8817b19fc07d80bd0002175455d901a817b00042ea8abb04ca01bc05e81e1241a495425784b317322cbc8ab8005027a1f6a07dc0010baa19fc037868501f6063413081e117320b741758f1724aa483425984af193a2cbc17e813d00090bae430880b09350b760008b99032a078413088610baa11f42408b0b241a00a40028c67064a14ac2c691090965079e03780bd0d7a327c22041b7849e37145a781ab02e5063603780bd0cfe498c12d40fb83ce002434280010baa01bc05e867f212242641308f17032a1b04014847d031a06a407d8b23086e0c0a07dc1db1a3a3c5c00485d505ba12cc0db80fb06a106367c1818c83cf01bc05e867f12ca01bc05e805300020bac7a78177187a45d435c81e70baa163c4b38301081a2abc342864b15e2055416e8df905f90b760ed82dc8c9701bc05e826115e10bae037800100a645d433f85d50c960bac0bb86c3068200a40d382612131192e00085d5155e01bc05e86b90c96016c78441e780021754037889715c6016c0f34c3d8baa1abc75e82eb0b2a05e461e51758cfe406e037909095e32bc44ab4aaf80de0e54557425b80de096a02fc2ff05ee04dc02f4b1993ca2c644eb851920350f8e4d189e5139a23ec4c889d707c624628b6c6790d4242a44a24c7f93ca275c6e88918955f2abc63f81329d7b0d342c74aaf87ae192c75e8059155d456e364897ca2b34564037867f2109456633f90e698b71bdc56d8c5b22930b2400250e78d8a439a03ac2c51d961bd41ee8dff1ef61e1c13b829300ea040a89cc6c90d9a2702898c6a5224b189c55551238fe618ba88dcbe31205444e28f86f2a223243442c89c2a21f25544718953120221644ae510591f22684882898e82bf2f241e8815e9eef04dc7bb51059266245c42c89d4a2071b344dd50f191da239c6e688f0a1d714c452450e78d9a26fa870c9c30bfe271a86fc6a5155543764ce890713362f8c49e4da5901a1d3a111c2231b4a247a61eca170c96016c61e4a178d32285a7cbc38d1f2d436e4be869f12d9164e71585932095379e19a8de689df237418684eea173273c85c8988a1b3153479c50d189ce217a866c2a51e79084e06b8212a197001405682b91df53ec67658251058a083c0a18fb0a17324b4488885911e50aa61548e70a16326dc2018998a15f3e8c3974e33861a38ca854c91b11fe24f44708859127542868508940a14b12ec90850a1936e260c485892711da2a544ca50958b723812845c8b7124941f655b81eaa0eb016c02c864ca0ab38ac82592390b25413e472891f10b225aa03bc07700a5412e7e4904999121bda81bc6f5028a1bca810c00500e218fc3795013857e0bea7ecc95f12a62d7c4aa4b339666268a6dbcdb7136d3f160e081b90cd935be24085d3068e35bc21ec3dd0879340e7bb8041023a340a05dc0590175308e10b901311ba33a4845822b12063f644868fc50e121c7c48c8913164e473c15d8c229fb33f9481090132116240c6748fe5042e0aec80a89130e26245c14c8fd905ed405691c8f9ea0273f9480a89030e2e404a80acfe5202a408648c86ff202540567f29015121a085c81082b5120140860ae82f90506240280fc1d918b9405638a90138d16245a7f2c21711fa33d467b823711ba3f944868fc50e121c7c05889191226080459391cf0d31401625382791d013fd6301890e9ab70eec0198d5a9fe72c9c6348e8f0de93fc67df820c9e733ce44354fe599ee33d47f282af12013ce614d8f389fdb) (q (ReplayFast.packedGroup 6 0x3ac40ad83dd19c20bec0e1800c9f7f07844ad91bd12b632344b38f6f10422b4c4718955126e1a2c913891c9edf438c4a9870712c21bfc384896512b63dbc35b85b50d0e25727b7c937043e415c115891d03c2238c14c91bc991b1a2c82a8937123a01bc4ac86890d0e25544ae8c8d11c63e8c7b790e3089e450c28f89569edf0574201821f078647c418c890100f2254c34bc25f0d2d3236344895520aa24dc345891d043e32326fcc8e3191b01fc037895908063e8c8f84ac785d61af47ab89668d7b254417589630a661c844b04533812614cc49b42eb812624dc33f82eb0796470c299d23919121bdc37982cd0c7a3d6a1e5c24b1f3e0aec7b981c104190bae213868320c6255433f89650aa21a04049893705d612e426089590002065435e853312a2092c552910f09220f2a552c6830002125474688c702ba145c01580f10aba433c84446bd926e1a0c4aa867f12ca13044ac8001032a12e404985cd07be094424a86c087bf17342a886830d02009c887888b09220fe493083450aa62ea409c8f5a85d7259c213868320c619fc4b285510d021a14049893707be1c1483c8951049600ec175910e87bf19fc4b28967084e1a0c83189550d02024c1ef92628a6719fc56343df92ce41dc55d859912ba492c4a9830d07bd024e6fc8f6f12c6256c49b80930a6646d459382bb0dea2a9474745338a660aec8d94533991a3efc10786bd088214cc7bd4fbf81723d6c91c90d28127024c6fc4f6fa1ae37e27afc9011522258277dc5cb01823b926fcc95b126e259434486870cfe1a2c4aa895d12c624742308df91df6240411a85b70d6e2084009867b0e5e3d3e7d1806f218d3bee4b089650cfe258c77d89671b923c2691c8e9b048e0aec593863d041e050c0064efb92ca256c33f870912c50596126848302c937e64ad89650cfe1c7c4b1467b8cf6103a5ebc01312aa193c3908707140625444b39223164e0aec75b84fb0a463dec4ab90630136113c5eb8d8c88232594345891d0cfe258c11a81830d0e16f44ae864f03ee1c1c50189671b1a2594345891d0cfe258c343868912aa1fbc51a8785104e07c435b84490822438c227919d12ae147c5084df383ee25446e2896700de256433f89650d8e1c744ad8b3f12ae31ec20286850aa240c470e4de79866174455a83d30c95371616b8d95a4c619fc7ab4cd788f6335a6c5c47f1a191f0e3e1841480d31b3c0344d7b889e37ca666d0fd199901d603780748ca3166c32840c5844e03122f7c6a50bdd2c162138b049ae71a8c6f3401188d200424fac69f1ae522066ca89f48a071a9c28140ff80a609da07cc6a91101014e07c8052810b021402940898112014a043c08700a5025e07f80528013002404b41038012040a6b7c90b0982241a661cbb712dd057e0af86f2993f24cc4d089b1129a00e447c4c79937626fc38089c0987b26fc4e584fd136130e638e896e9863464c4d047d1815223d23c7cc87137e25344d0915311f226c43c780a108a2142c3e84b9789822f623f1c15b1b1511b65cb89ea86db11b41b6899681331f8c9408098982f01e404d80ec8297272c4bd814b11f12f8605c8efa960b409c85b8b05085e2dfc05088e6961b40644cd46c385fe1b0c17c4af19ede2732564c4c7170d15560ae84930aa91f8623d8b0c8f7b2f8435b4499841a06e47cf43e787760be417b811d035e011216fc4270a7a13f416f904c8787004c2db8a00829b14f421380a913c222040a6894905763fca0a6c499091a267405489e10a7a220403789bb097613f4213906700261ef463c814d07860f9a3dec499091a02a44f0853d110201bc213906700261f3c8818814829b126424680a913c214f4440806f084e419c009814d0f76440c5bd414d8a7a02a481289e1093212344ce814d24321a2c497414d81522784009853d110201bc4dd84fd093212344ce84bb18d6109c833814d07420f9e881833b894a1d5c3ea414d8152278400984550a7a220403789bb09fa1264246899d0976109c833850306b20b5c06188cd029a1ef41f3853f0fc227844dd8c7903ee23346ce857b06751b0e0dd8fd28d7710145004499815214f421384990d1240920ccc4050157004c5be40a98cfe02ac05488a70d8502a656480ab0d0606644dd899d13c6130435d84030152305c4c54ac995e21a0c4ce80a91316117c22689c7135a2aec59f8ac895e31a0c4ce80a913162bc44d6844d0156276435181991376278c26086bb0806305e340921113a12bc65788b3f0b3202ac3418199137626744f184c1080602a44c589c708be1a0470289d0867b02c4131833c980f02c419e4af18d8616640558683033226ec4ce86bb080602a44c5868117a62742564d03f13c5225e19a84050d4a151c93546bb93c61b1c7af82df80de26ea151c405054502a605489bb01561a0c0cc4167843616840c340a985be25242a8816704c602a424b835901861aec66186c1043627442cc867f0d06278c4ce86c708061fa65e3867d0daa301a16fc16705be1c9613182bb041a1bdc37a8c6907ba308216fc67f2122059c65b82630cfe278c0ae9079055e09bc10682fd050a3efa0b3ccb712ee244c3f48949112e059c34089d1015627642d082a505be1c920b3c8910fd225244bb80a90d0a24bc13e81668fd3258444887e904a242ac2b6c56d058a2a7637b86f50a4a) (ReplayFast.packedGroup 6 0x8ac82b891d002e238a604cac712ce0c944b18bf38e12256a563caa5064a258c5638a0315b734cc56d4ac79a6618dc7da88ce954b0c944b18a6d12ca37247ab815f12cd29b64a883250e2e258a42bc9370126215c4aa86891549215e049893712ae0c944b18407089e29b44b28ae312ce2b1c42b8c69159e43225e1c2b7237d2b8e0af809294db024c5368936959f0fe45d48a0b119d2a964b28a6d864a258c37f8bf312cd215e4aa89370d32240442b8965064a258c38989611c6e44ea441c32521dd215e471832512c61a2c343891d17ea257403f85b70d6e2a5c410469982f23b941238cae864b0c944b382eb12c219fc3808964864b0c9449b885717e60c9404943df84961b02192c3250d3248fc341895510ae174c4a985c712ba0c34175896107be1c044b3806f12b2383c2018b5c8d330c9442b85d312a6175448082eb12c21a0c4aa845f089a256c4ab8411167e2f0a192c6850d06255419288e30d32255c89b81f718f60f7c48e821d23622e2234cc699064a238c341895510ae3da44a98685123a29b44808a95110529b6175896104c23f4c360847d12b51a66175867f23850c9691f82eb12c20c9455d903c864b1b3c8e182eb85d6254433f8965064a14cc81943259be60bae17588570b9a1a0c4aa83df0d0a218448e86c10d022404131824b12ba238c49b9227152a1e0c4a98a931ed22e244ab42eb8d0625541ef83250922125c240895b11c6255c8318685123a2e1c3dd8a2305d64a8410e8e0909f6140415286f712cd0c96224868312a60c94242895720c61a64441c68112b91a6633f90bd0d0625541ef830d05d61a9c786449b956a3ccc61943258cfe2594341895507be238c192868508fa24744ab906317121f143c28681221e202c9438950864b00a433f896510ae1a0c4aa895b093633cc4a88685123a1c0c4b3806f12b2100c1928681221d0c9619281770d3230ca1efc3df14d91af61988f4c87bf101c1ef853d0cfe220a2d9cc090fdd0f7e342895b080e12e442b891d07be17342e385d50ba6258401586bd20c6443c2d984951d1a05741318ae301de15745528143079e14ea35ec85707be174c2e6895b097211f433f89650982256428a8a390aa6340c1fe83a921f516ce4a8871b247d0f7e4ad84b907be255c23e8b3f0cfe259c4b284c112b22b3c8db851508fa46942ab43df87be16cc24a867f12ca13044ac806f12ce1a7c35e81f705d51af648e88e300fe254c2268401126e0874050868112ba0c3460e45b387be100448e84070cfe2594260895900de259c9338abb0d821a04130910e87bf3d3c20384b910ae124433f89650982256403789671b2e255c831869f0d7a254455d8f170d0224041ef895d1de225842d98bc68d7b19fc4b284c112b201bc35e4d97868e462a42bc68110ad33ce934895a818b03144184a518a3e2a8c7678fa690af1a0c42b8cf30125215e679893710ae294400089591b8a365c4aa84030d0a19fc48e8965221e202c83c4dc594a216ea6cbc24b0cfe00ec8614cf392be00044ac8a5112ce33cc42b88e312ce255434e84030d0a24746cacb7b0ef6489a42bc00114a2259c4aa895f10ae3652646c937180e024a528c95500022564201895f12ba22a45288551114e234c2608c8d11c6365c59f8cb712ae240417582ad12c2492c6f94d9792b61c6438e896124962542646c67f217a15446468957167e493c4ad4c8d8cfe42f42a88be797ce2e225e9c4bb02be256a528c953000225644aa867f217a257c4ae859f0806229c5e9485792b2100c4ae89670d3a33cc42b89530b3e2f4a42bc9670d3a25749258d4d12c11af66e289668b7736544b343af8806365a0afcf4f00de256434586870d1219fc48e895d12aa258c201885712a208c40af801512ae379c22783c30e4224044b083f90b75057e42b868712ba19fc4b1868912aa1a2c64486f70de629440fb82cd0d7a28a44ab83af02bd294664486f7123a2544118806f12b23d3c49b82cf063204dc4a9872112c22c846fc48578d0e257433f89630d121a2c646896110ae3e7c6448adb14a21bdc79f86f290af32344b089551e9e34cc00a895f12ae215c5138bd71201215e2278013123a215c49b4fd982ba092417e4f3f92be25742cd805b126e01bc51483d11e7e255c7ec8f1511c611747fe4fd992b210144ae85ff08923ff4471815d0926122c2ac84b91fb13ff64ac840512ba257c2cd86a504561adc85788209e7f24dc21f844908f611fc239895311c6255459c822b146a209c35b4c8d8cfe32344b14f0b83e61bda56dcc8915b629422ddc5e918bd057e28f86f3002a323c4a9895100de25647a7891d046240644b085bb1e162fcc7fe82cd1c9e057c2398f3e9e1725444b0891d0462254c2dd806f12b23d3c7858aa31e7d40664a8891d04620054647851f00de25647a7905518663c2c4af8aa30b523cfe6e089549bcf254c4ab845900de256420289511e9e2474118901917e60f4c3908961209630cc6f386370a4a240405f83c31e7e25725f9cc0119122b6c5f9501992aa254c03789591e9e257c2d48dc09fe711343f68a93179d3ace75988e29fb705e410a4a999532259a7e9c719247d186e2158d8b02ea186a14bc1e105762ba47e68a9f026a0a5a7e6c2bb048e0bda7dfc95b001a1a247df400d83c20fe42f48a690cea183c30b886510ce))) (q (q (ReplayFast.packedGroup 6 0x3d2c7018b07981e2e3a573c2af12c92b1e0158ad9045a2ed45638ae390a62fc415d905e958f2ed46728ded0026245c5638adb8d222682563c9dd13aa36148838fa90fe508b656d891712f608e41168ac695b73fd43018973047208b47c54ad995b629b456c8ff495b7245c47c8ad9846608f4563c55119c929b630188f094873eac17c82f702b6280e0ef804492b7322437c47ffa12e14cc4b245d98b9e0fbc33545338c6e2ef209dd18d0276040a27cc473069e10fa26bc1552025132678a91691911106e0ee8f488823175c0b140938a6610444a984c90d0e2574186832512c616d4345891d0d9e024c23284071152135c4b387091eae256c27c840320c625645a5847f11c62fd403f86b710422b2c5448ba5099a106a27cc32512c614cc208895309921a1c4ae830d0b6a2d9c3ff8937064a258c26b89670e0e2584384895b1eae14cc208895309921a1c4ae830d0b6a1a2c48e8465080e104c20b84b900f201fc4718c69049205746898fa51eb60fc441184fb09f217643e644f9864a135c4b38f5712c61c244ad8d1312ae0574124870712c210444a9853308ca101c5c5909b01362a4427c47ff864a258c26b89671e9e3d5c2998411080e004c0fb8b7d1edd135e299841112a61324343895d061a0c944b185b50d162474232806f15c6256410f84030d6e20845448bd308251326192896312ca475c8ff87170dfe132463d4093812624743458965064a258c389896123ae1bfc79b84c9158d024e19289630822254c04985b50b5225744af868712ca475c264c32509ae258a049c53301020c944b1841112a61194049895d0d0e259413f8a6d23ae132449b821f14861ada264c965064a258c8ff86ff202a259a049c32512c610444a9853308ca0c343ff84c901251ffe040821f0d6e20845448ad31dae106a264c4c912be0c940f48533080e157c349841112a60c34040896308ca24dc57189670ffe20845448ad3082e106c2019063021e25644fe8eb28fff0c944b1841112a614cc23286b70e0e3d5c11a8f5e899314cc2088953061a0204192896308ca101c50188e309921ffc3f98a3d1512209c20b86b71f86418c10b847f19191326299841112a60c34040832512c611944ad809309922c1c7e147ff864a258c20889530a660c3450188e30af607a4203855f0d2611943ff847f15b2256420184c316ed2b6626985151809280e040900f1fba20840878ad313f9220e23f89fe8fff10444a9832512c6004c5734533864a258c4aa868912ca44ec44187ff12be2554346895d0d22247434489650822254c1928963140647fc38b853312a23f0c911845919e6444c4ab4a038ffe257c4aa868d12ba1a244b288211596280c29991ec9407207c5118827147a2084037895911062554346895d0ffe257c19289630822254c2da8691123a1a2485e80130e5e10144ab8aa308e6147c04d843f10e60cc41528ee2910732f44aa47ff864a258c4aa868912ca1ffc4b38a6d15b6475a42bc71712a11ffe4aa868911062592296c249232d135e38b86ff12a22b6c4b344118ffe16641ac832512c622a4681868b0d0e1a2448e895d0822257c296895b0126280c708870915b23f0c2f48967104e240442b8a3d09ad1046681868712ba1a2436787ff064a258c2eb85cf120225845eb8411126d14b67a78d030d122554345891d0ffe166419289630af6058c4ac840310ae259c7ab870712c217a41fc8901046a37244ab847b0a5a208435b846911c630747de893722623cea296c32512c61a244aa84031e9e14b26e4cd030d16247419289630ffe3d3c42b89670e0e25842f48901046a1a244aa857b02c6256420185990026113c50048578d12255419287ff0af6058c4ac84030d0e2574345891d12c6004c42b8ae312ae113c6e2c72f1d4d340e3ff832512c625948eb91ff0e2e1bfc2e78c7b92a22b1e4b38d0312bd1ffe19289630ffe257c63d8967158e25948eb91ff0e2e2544681d22319e61bd4379852303e533ce31e91ae958f2b1c4ab8c7b12ce01bc4ac84050ffe257c192896300261a1c3448ae312ba255456c859d089e2de263dcac712ae1ffc4af832512c6004c7ab86ff0e0e1c244b2896112b61a2c34386891e9e24744ae895520c616742278c7b1ee2240263dc3f91a42003636e800c958f1ffc4af832512c6215c4b38bf30ffe257c42b8967064a3d5c3ff895f10ae259c192896318f62b1a657c15d0fb52b1e5638ad908f63d3c3ff895f10ae259c1928963002625742ce8caf12ca1a245a5895512b2100c39788210d6e1c1c234896111c60fe47de886b0db63552563c47b0ffe257c42b8967064a258c5638217191a2fd434590f4958f24dc23d8f4f064a258c5638c1d11c632bc4b2868b0d122d2c48e895512b2335e03f840323e132be3ff895f064a258c42b913a98f71a1c87a4c1d8492301a563c7ff12be16ec42bcac710ae302628f8f0490af2b1c71a885695b30c944b18225183a254242bc32512c6372442b8a02958f0c944b1847b1b92280c8758857a39e07cc77e47ff90ae2a943ff443d95b20d1c21e8a108fff256c192896314061c243ff8966954b0d1c66b4857864a258c4ab885703ee2a945638967181214f47a78c1d0dfe1c1c4b289610d0e1a241fc895d12aa418c2278c7b0786240263dc32512c63efc36e8fb6983b07dc1928963043e) (ReplayFast.packedGroup 6 0x380c20186d10da610ec1c887031c5a1a148f08b87064a1eec15a879d19522d8c253443b8c0600ea1e7c6a5156e0142166cc530d9e0b34673859719ca17341e78637141638b436986d50e061c141c88e210d061a1421d8abb14764784536807f043a38fc0288adb0f062a9454988890ffd0f3e36783cf1c5a2be4367859719ca0c9462985cd0bfa19ac1668ce7079e38b435091590d061a141fc8a3b032e47843ff8e0308062f0c536846718cb01fc75c4bc38d9e165c6728c53079e38b42e68abb1f410f3e62986cf0b2e33942e685fd0cd60bac62d83cf1ce52d9e6318c890de5165e2cb8c1c9627055433083f715852b9e2928b128b2f314c36785110a662b9a247c4590d750b3636782cd1c5a2d9c2cb824b1786123a574c01f0ee9123e2cb8ae918a617f42e6866b0b1e0f34247800a97fb1a7c632459797fa0b3662985fd0d9e165c15d8e21059a2f5a2cbcab518a5082e105859695d31b3c62986371c5a282c5748fa1091f1a0c301848e95d31b3c5748c528bb318e42ec4ae98c6e2ba2613c24b1e45307638b8e20981f09444634c058e3a38825fec6cf1f4238b25ebc71719c92f4e26c8d46946314ac29380048d8b19b4523864c87ff180c4e742cd8b9a300431b8c33156a19ac16683cf07fd123e629848f04960ae4634820f017222ec13b82ea891f1b145368263091d1b1601d839114761b3c67386850d8a40d46a491e08d8b2b64858403b98a617f401d85cd08761c9201dc6c518a61b3c4e7845714da1a0c51d80011c0642c4260868523c201fc01d8ce70d4a2dec3dd884f083211248ee830910c20fe40138de280771a143418c53049628c401d880b10d128c651d86cf0002380c26090b108ae29b44e7853d18a6092c01d87ff23ba0f2c7168a310f362d04342886123c208b47fa807f003e105417587c515ca1d946b24b8b8b3234847c947f980fe1f0a247c6cf18a6115c2e6848f092a0e443818e2d093718dc24d448f98a6173436044578d52314c24787f91572115a3fccb8b0ff22f4c4b947f9971628c43678e2d04a21a0c0008e031476123c4e78c5310c2492c43487ff0ff21e6c56d4bd38d9e2ed63828e2c88af1b3c1168ce5139e314c673845704c625cc7dc8e2d00de1a0c85885ef054a1c7437b8fc91912270a3fcc48f18a602c455c8e24891f273c3628495090a123c24b903515b628ec00087ff0d461fe25c5cc531f620c9222bc6cf19ca1a0c00090b1139e08b467384571c5a2e2c2248495090a125c67e8adb0ffe21a46b94b8b8d4a1b042cc88950bde1fcc5fe4457939e1b3c67386a519ca1a0c00090b10d8a314c82e8fb9249621a422b4af98e060e4256cc1970649214e0ef8f648e4b282c7688852887710ec62985fd15761a0c53687250ffe3c8401d83f90cea0bac177877c8e4b28ec629868523c201fc56d86cf06b2202c1168ff5003e0bac29981971c5a33ec7018db7098235145ec809b19ce092c572443b98a61b3c2fe8ac715b20d3c1a6885302aa2be40a0843b0ab6155c1fb872519ca1b0434181e709ee216c175472598a617f456c834f10a62b1c3928af98d9e314c5898e2d15f22d9e37f8ce496270afc64c4ad98d9e17f46298ac71e5a33943928446958f147429088528e4b314c2fe872502861474429472598a617f439286391da11c9662985fd0e4a214e505800b03b219b2392cc530d9e050464c8ae68a53110c21f80af184d0fee1d983fa8857282c33743918c06270a116c3911fea2b1c672822919ce2b642949097045a10ac6348217237e282c37f8b8b1c5914a61c88ff5158e33941148ce7045a0aec573442b8e4a0e447fa8ac719ca08a46738ad90a52214c754842a8a532b641c88ff5158e33941148ce7045a085c634909716260aec5b38fa50a5218f45c5c95b16fb180c66c4b67857605745a5c6f51d1e2c9a589c391158e2ba66728ae78dfe38b2571c4931ba92b6e30189a8958f2ed439247f99a0a321c7868815061a1f3c3fc472587223fd41168ad9212e17f48f0821b046a339c67287250b9a31a4505866b1e86163c1e680048e4b0e4456c822d212e3fd48f0823519ca086c67386831476492c3ff8d4310d200047018c870c0626a44e7844d066a1e543928e2c9477180c4cc47ff8c06261a3fcccfd21690e461168ad9212e275448b83911266086c11a8ce719ca4564925802b131e1a0c2dc89a11b0a29643f68a351526350c4d08217136245042268bcf082e01e46fe874f06de1a7c03789ea8723245c1c88ce704521a146724391a12e085c56c822d176a1ffc1c88fef015a341c7d2815d20bd1ad615b82b900090e463ff839115b208b45da8ce51bda1fe435a8fad20bd1ad684b8bb5158e1ad23fcc3910ffe2b641168bb519ca37b404d80b10ff11ad64d8909707de38b45da8ce50bfa176433589dd02c6380c202821717361fcc82f86b5151205747de8493162612e40758a3b13411fe64d890971c5a2ed43fc8ac787ba450c82f47f9a12e0fbc67285fd0bb219ac0b189dd1c062e6c3fc87cf0d6a2e3a3ffd097042e2b6411685fd05762ba4634820d10a61ffc8d58c211a0e1be480f91690a92036a1c8c22d158e0e443ff89ea87232b641169097042e2ed40158ac715c626c46348a0b15ce46fc55480050136416c1a58adb0dca100482f86c9131e339422c8013045a085c84b8a430722)) (q (ReplayFast.packedGroup 6 0x13048504a51a2b21b9459f8d3f0ead00ee4698abf19120b348ac863f09f61b9459f86831a7e229c2a88069007601bc1e5815d214643b45bd87e5105e2ce45da86d890a31b9459f86831a7e229c4698069157e189c01c86f703862144586800507a20b342a984b91eba1c6c5289288961b016c7bb4851957e070c01c863d10a200148ac82cd026e0b242ab90310972313a034cb0d157e01a4644864322b218fc3788b3f00de1b94341867f11a6229c69f909717ae37dc080c6d90202330c260871b13752c3655f80691912190c8ac863f0de22cfc01d803900de1b947aa86830cfe234c4538d3f212e2f5c3ab88350db22c3421a8d6e97af09e4137832480d3294459f8abf0c4e00e403786e50dee070c341867f1a7e0c941d582c50592234c8ac8a29000a0fb431e8bc90aa63ca408e8cb7015213dc1db837d0b3201a44ba911b12712f4e0e191469787101472d4abf864a292637a86f3058e32222d3c6f31ee632222d2d04f12d1122610d85508077292437a8a490b4a01bc4db91590d520f2c59f8ccb1f1e122437b8adb128a26a481384c1007613ec64489cf0e5e2dec8e781bd0f921fcc41789d115fa169c36c88f1121e09e48de4a519bf60c92524c5a511270ad41924851857a0afc0028c89149116962d28325157e2d9c31e92788b4b1aa47c789d10e3625ca244c06f136e42c42028a51135100e619280390b4a0b1c64486f3059200141e882c5054a11f424484950cfe1a1464f40398b4a0b141d586e508fa122469f80390fe6409c44a40398b4a0b24163800519121bcc31e83d1058a0eac1528491092a122423e8851135a267447a894900721a14835485189220eac23e85a5056a0b24163800519121bcc31e871b2139169623e84890922125422485a5064a0eac37a8abf0dee37fc644852303822f4c34286f709f6234c3728d3f160a1f2454487cf214601bc5e188511b3a363c5c484c111263d444c14bd3a5263dea5e1c6cf00de2764496899b11e62c345c487bb15fe2c1438d929b12e92ed6260898297470c343018c4b1aa12e2e16684c11e352df603f884e8b4b11f42d289ad064a2afe63190488b4b11f424484911302264c5be8abf1356125447584490b4a2e2c3428924971718044d5862900de2694260915900fe213c3dd87bf14b620d436c827912ae1e1c8e24b7d957e234a56dd185209108b6224822d1b0d2afe19283ab98b60eac64442dd8d0a093c0bc82dc94db18f42cbd1490ded0ffe24486c0859b1b3c166842f19ca0ffc2cb8a6c8fff3c9432643ff887638843678bb501860ffc3ff8c530d9e10bc67285e50876388416685fd0e3a0e441fc8491167e19d43608f111e6910be21d8c1c813f1014286809f085d298636984751c8e001251dd05b01d91e5628e84748adb148455f43ff887638843678bd7045b1b3c1168adb08760ffc62986031f7238b4175c2eb0133318c875809888af01041fb83b71b9d08b6367822d1c0610ec71086cf00de2ed2116c6cf045a339c1ff83350d46456420284571fea304c7a9445796fa0e4420286cf045a339c1ff83350d46456462992ab14c229b2116c55114760ffc19a86a3059a1b3c116824f0f2a167c22b8a6d16fa0e4407d8e03199601fc2608b01064a142c2b64795845a093c51d83ff066a109c16686cf16fa1a0c1c88001190e380c3ca83250adb15b47164b7d8876301251dc44d0d0628ea116c2cd06b221a4367822d07fe0cd435185810fe62b4c21d8ddd1c412a7e78b880a8113022407646d38a6236fa368c1e10a2117be7b28da08a230fe47a443ff859a0ffa21dc2cd18a61b3c368843b19ca1bfc5be8e2d00de380c54f822d1f2614440ef81d9191217bc3ff86d314da2be46e08a3a95f33d9455046d38bde1ffc367843b19ca14440e382cd153e3e4c1168ff508e21adc4138773174517be367843b19ca1bfc7168b7d18a614440ec8c8903be0b3454f8f930bde47840378e030da60fe48a18a6d15f2154c7b28a3b16c7100c5b04af99d12121c5b145118d9e10ec67282cd153e3e4c2f791e10dfe38b45be86d318a617f455b8af91912002c0aa85110ab619d42f98e891642121c5368b6396c228ea288c6cf087633945be85fd18a60b3437f8e2d153e2be455b800b057e256c5898510891f004c2474af9a2d218fc1fc85f30cd92a7e367843b19ca1bfc7168b7d18a617f40f08a9f22d22cb41fb854914de144254fc5fd18a61b3c21d8ce516fa1bfc71681e1156e01bc70180130da20b340058155057e305417e8a6d042e2a7c1fc87ff08e22f4c35b88210e5e10146478ada953f1b3c62981e1087633945be85fd0dfe38b455b800b02aa0afc17e8217191201bc70180130da20b345c5855b0cea11242f486b70ffe20846e0872f147610142398ada8bdf1b3c21d8ce50dfe38b45be8c530bfa17bc7fa81e1153e0af415f800b156f0fc47b34a9f83c22a7c3db815507ee45a47b3800a8bdf1b3c21d8ce50dfe38b45be8c530bde405467345ef8d9e10ec67286ff1c5a2df43688603059a273c0c18f930d9e08b40378e03002617bc56d84050e5e1e363c487f3104207fc2c084290d6d17be3c6872f0bde1fcc152862f0c4e3ffa3c6c51f00de42c45518473013610fc0ff83310f1910ee34182cd0876165e3018456887710ec5364221a39e43ac69b8220887728ec36782cd0002) (ReplayFast.packedGroup 6 0x2bf44d444ad9ec2065c843431b8fa226744dd8949172e26b2171c3f306460e1a116c855132d040634182e312321a1449a822d020227344d1800116664a3c33f89eb2122492c47d82331b8d0b8e080928f045a3da411682e312321a1449a8101139a23ec119867f0d0627ac4d18d3f1b8d0b8e925819c845b08b408089190d0619fc34089eb13ae2cd428c889f0f8228d452f8566845b0b8c3408407020219fc57889eb139a264422f822d1232275c59a85191e46411c53585cd00020c6a116c6831346264447d89190d02275c5d6822c86372ccc5bb41018d0618ac4f2867f13d604044c8891913460c6c2e686810d0a275c59a8551095a29643f78785153604c455d894f1d2225f2256c9190c562794373831b0aa21a044eb85cd0d82085c0808685134619fc4f58991095a2aec706897c8637268c33f89eb0202277c00089c109820c6c2f88991123216b466689a286371a140008b330cfe3d844ef86e70202246434089d70a320c6c5b287e50dda094460346eda1062dea373c101092a11f43428681095918ae327819c8a6b05545614101820217940ce41018c56277c24881010dda2aec1ef8535126918ae0ce85eb8ba6124406c83f924961a045048027159e0d041c3915522f914d647d8027129e24640ce868311161a044d1833122e6275a22bc03923290c0613782c305820012080c67f01b20402070c491070e0e14180853481b317941fc862b01b2010c1dc929c81b318ac34184570922179436083f901b249842a980e102a60564675888b000a0c04587861f06590366315868309221794360845704a20fe433f80390d02455470d83010002222c7b08f7501b20384221855b0bd601745e48fd08c571a0c22b84910bca1b041fc867f1e26378c070855d0ab60f64340862b0e622ea4002851b0dcd1cc62f283f909221b0422b8de301c2157431586810d0619fc00086e789ee00fc6f5929c8bd7420c27d8c870a7601643be8fd112ce189c2f5462b80860eec94e45eb9cf23cf222bc3f90bca1244013888b070e0c0422b85358d021a0c196419d8cfe1a0c8488685033a20d45f58535132217ac2f8c68113ad17ae4f28d8d12323c5c84c4535926a1a0429a419d833a0b8e34189a2833b29340ce86e684af119c398422d8d0a24d20cec9e522b2180412b86d90d02101c55f8ad91666095c4f289d7033a2aec47d822d1322146459c846716b908b655d88fb1e2e124448c86ed0be106762038abf15b22ccc4e0827904ae27948ac82e313be06742f5822d049641fa116cabf04ae09e42038ad913822ccc0ce85eb0d9e08b447d85eb123227944eb86850be32acc49a422d82ba0bfc17c81e50376010c01f84f71d1a3ef4806814507da14ea0cec9e505c6277c4eb86010a7a101c2f889910a3209845c58c3b16be08b43f68467152623ec20c815d237a01e40ce80f085c7275c20385d50ba62644015851916721fb45498cfc84af101c436424595621b3c586825705c6281401c89b3048a1a9c8ac86831a7e18ac78b868118fd18ae69f868116310916502803904ae18ac1718245129e22441258abb0d061a14360868109221a642564bb38d9e2c32558c2e3140a00e437342418596090253ac67f137d293633f9040940b18ac17182450c4e19fc82084378dea0f8e79986f284af1a0c12b862b149a10dc1318f690d0209841718627197a0f8a12bc62b149a10dc131824b1ed2098412b868105c600e43418a05132223ec4d1894f126a2a5448c4437848a1b0431586271ae209142c78ebd05c611f421b867f0de64102526d195007219fc85f473180fe1cc2448c67f05c6496c01c90be8c570b8c3158bb311a6327c315c2e313ca189c33f8ce685c718ac448862b01520b8c37282450d0629343428f2f2102411c53a824b0d021b040ca847d09222ac253ac6e50d9e29d463c819712c129d64a486e5208e42043e8840309822f6492f8f6908fa1a043608261015229d2163c2c70649171e4da89c3128610142ff86a7178d091633f8c8d19e6189c1228cbd239509163138cf3197a32642e38ca90b322814122862b137620c451a87c119f61304341899c99f7262c3e88683149a100c18684670825091664c85c719e632a42ea802b13ca246412289c11322281467d87ed15261a0c4d18b330a32130467ec4130832119c03c88fb04c637f267dcd8d13c933ce08090be9933326417189e5007242fc17189e50c4e32f2654c6270ba60b8c65489e519cf00e485f8cbd977a0c92654c5d31933326464fc2e30c52277c01c871914a532664ee862913c521b6260886c991b1a0c56c42458e32091263dd1a913b9314e046842488ef11dc23e8c5298b71ad48df800498a72b642f04c4f8d9218ac7174c1d8bae2d3a609c51d0009301600985ab16f12ed615d824902ba3f6417c81ad1fe12cfe2df823d0d6d2c3655f912695d308f42388ae8957f1b3c84c8039205916960f486e521b61a8449c8195120604c433c8f690d061692528c33512d10b1e37986f5058e1b4a453c45d0d6d0f2e1e5892890a332242cb43cb8e46247a080c039213101a6103844080770a9413940398d021a140348abf007200ec31b86430c822b6c6448b0d000900ee0348b3f157e01bc341867f11a6229c42884fb19121bc431f81bd22b20b345eb8a51106a1b6408083cb00760bf413182612146)))) (q (q (q (ReplayFast.packedGroup 6 0x3ce47f6855886eb35a4456815d06ea2334214c7071fc623621bacd69115a023c44e8759202a0a64527418987e63ef2047cd9d11a2062411a88a106ea22e4047844f1591023e6ce88d1011e365c1ba88b91b3a23440c4823d113208e44568217011e004c0238049005a00bc6988d1100c2019c0ae8acf1162124c38386ff119a235479c8dd486eb36744688189047a226411488a5042e34c40c1849c8313023c6ce88d1113e0dd46ce88d1008e0124016802f1a6234442d581830d0e1a242a08c59116a1dc43b98acb15a6209c2b48dd90d6d023e04788d51b3a23440c4823506eb1a2c4504189811e235434488b5031223046ce88d108c2011c024802d005e34c468885ab00ca018453c86b68313023c46a862b119a236434488b5008e0124016802f1a6234446ce88d10b56060c030868b20aa1a1c4508cf50a8231643b887750f262b4c6ec408f8c56233446c8047009200b40178d311a22367446885ab0e2e1c5445688c1011e228411a83750d6e11d40c4889886eb023c4508d9d11a21c544608717115a18ac46688d9008e0124016802f1a6234442d588270ee62c2480a88a483133674468808f114208d438a88c10e2e22b446c8047009200b40178d311a2216ac009818904922294584876f14b6288c45481ff056a323c45c84290b0106262248d9d11a21c544608717115a057431588cd11b2060c80f8c8922863c54458802b07e211640778375015e22e2047cd9d11a21c544608717115a18ac46688d9008e0124016802f1a6234442d5806500c24054452822903121dcc41386b708ea226412a808e88eb2344238845d08d222c445c88b507f22a8c28f847514ca2cb409a8374811f3674468818311b218ac4668717115a1c544609015114a08a40238049005a00bc6988d110b56019403081890ee6209c35b844902ba407c6449143116200ac04780f08c573674468862b0d16011c024802d005e34c46888d9d11a216ac450823515bd018e0308063116a100c25d84630ff136766c38d9d1b6f2d744664d9d808e0124016802f1a6234440c1806100c62cd445686810aa21a0c2a088b50002168445e840309823674458924b113208cc03f8c590f861dc42248ad31c76489c12588a49b3b011c024802d005e34c468885a103060d64186885914b2381401588990fda117c1318a931182106403c8dfc96130194030821b03112b7e6b78ade82db2c240b64d978e1223026c7c8cd1adf1c4c6b2c68711a9351e37f88d89a6335bc4688d311a8e2352698cd65114235bc46882351b1e1664024802f005a011c34386890a822b7c69888b5119a1dc42e78acb14b222c26c7c235009200bc01680470d0e1a242a088b50b6e34c43b887731596209c52c8d7111621124227843d11712b7e0248047005e00b42a08d3115be36326b7cd6f1b0f19fc46a4d6f9aca228459a88ad03062d7446685cd1ade085c10d82330d82229444c84951c6e230438188d89adf2d744668d8711821c0c6b788d89b0f17340308063157617ac3418899116222d403f8467019e1d7c544884f1152065c45e4b358e3a1c1459a4d659aca1a144684d718b6e1ada6b7c533115135a638b8d48811f1194238808e9acb351c6a4c68b11a9351e37f87130e2e1c5446c88cd115a23045a9c63718752bc6270832108492b2634888b494bf204c09d4a4f91b2227e37f88d48ddb0a64315c71311a9023e45a808f1131096e12a9196833b273423089a28203076c02240c984b6032424886830339032634081010dda1a0c28c89a304b619fc4f5862b13ca4aac34280c918e223ec49a880b08fa253c10e897d136609f46ed46ed8d06096c37689b308fa06760ce80c981920402376c68300022ccc4e089d713be26442cf85191346113433f8e7713d5096e0ce810104b62184947425b8d064a3c44f867f15e212b44f5849711f6120469f89a308922734342893515921eec376893502020654527825b19e11bb657f810104c234fc4d98c770002270437689671d463b1244fc6811a8e1214080928f04c2067433f81e113d612b4578889f0f7e20d452f83030db2038c5a94d478cfe00a4947868113d627340808e4b060709840f085e70d0a0c0c0d44d3788f6365a68ec6d10066344e2438dd49a0f122c23f91d2959f16b45674d038c6217ea67ec0e701d6124c0154cfb82ba465c673c3f1148e19cc58d80331ddd33360f482351fca087c4a18939195e464265ec1e11fb132a69118004993f048c87c4c99a03e3222005cb2d0c7a3bbc0aa800a98ff26f438b896e98771bd437982bd1911301e573872496ef177471e4b65937a1c544da4b23936a1c644dd40c98bce0324360464b9646192a5aec7190e022cd646c803911812c662e88e3c959f0cd43188de4957f08d410f8237113a229444c81e105763f62559c1d902ba465c17e803304092ac6021803f09ed2a6e0fa816f8d1e05ba526c24d1175286623488fa82c701bc0b1868113d23f1c03781630d02134c637416380de1a1c3408ad700de1a0434389eb02c6293434086871431293668e81df0c2619b433a87251626259a50cc06f20bd28160808919046a27a2448c94f045224620b1c5c502c5222e4108acb143121b66b48071095d1cc6058821502f61cc400247d1a37e44a4107473188fe15b2373c6b51d4917c60d8811f0089159e6db88f1128a) (ReplayFast.packedGroup 6 0x1a4400b82550d362ac445a8ad703ca29941f98faa810f1a2c043828323ad021e1dd825502de07d4456825502de07d40e883bb0906034422180d3010e0c541bf83a9060d05be0e88043002e05ba075c151015e03aa460d0eb113d074634586a90776417c12a88c10da60af44628157008a074417b48c58da60af412a82f89183120c7238e0b00d103460fa80d1088522f61dd848304aa0cfc043c087040e03aa456c33f010d204e04d873887771a2c1dd410380de09541418aad056a22f440982f702a2077c081808715350f1e1418b8c87770eec45688c504aa0f1c0ae88c123fe22f61418aae878f1a4400b83590d524094464868f078e3fdc31b85cf086d0f1e01688bd19b216dc4138a3d00260f1c2c048c9802e095434788c8917b22f448b48c9919223042de91a10e26195e32b89ac8b7b1aa435b85bd122635c44e848c98d5227b466c86b71ae237b445ec71512190eee1dd86a91ca11c3e4dd84c113390eee34586a915ae024c12a88c90d161c3c1f9815d0926156c7de83bb09c212e4456828305f20acc00283dd0cd616644668079117a0a7c4d086ff134522f64d986ff13611c3e2498fab0d221c3c0ae825511a20fe46ea88bd09ee022c46648d18d522b5a387c6a90e1e450c63a48cd81d6407413a470f84aa1aa428b851b000a1c3c464c49302ba0fe45598dd4918b0954345894d118a4822456c8ad045223243459208919322b4114868b129a095446248c182ba2302462c15d0dfe1c4c4a78949118332648a148bd892605746ea8f1515660be445a8c89222e051429d469b82ba09542ab869b1f7a14741f980051f5649ca45cc51f0aad22d61fc8f15156622c628e8521000922b600b8c229153057457148a587f229a450581551a3a2286670855a913f2cb4002489d98d2282c7ea48998bae0d1c24185288edf40545da474784920aec68445318a623962399c2831bf6489436946ed8a3a362a34dc521246918ae15e852e8a83173c5d444f3927a113c49f442d885a0ffe54b87c8844b43fc4c08465132505de2f48e3c82d719fc4de408f98ce0f3433940678e020c6a031c8d713610186236878e809300e43678dfb0dee1bcc5868047859218f4810402f8e8e00b603088d11b0e011c024802d005e018c688806111a2023c44e8b3516ba22b4466806711821c0c46c8eff0d0a1a0411084bd1142150445c86831e1213cc45a88a51e5637d434d406780c22344047889d166a22b45ae88cd10c211240f085e704c2011c024802d005e018c6888039175e3c5c1ff847d11b222644588029116a000445c8c77035222f478e83350982142c4628b0102d601fc450406380c22344047889d0d0a018c03388d5166a2d7445688cd0d022a7a033c0610cfe2342031c06300c2234446087031b0d018e46c806111a2023c44e85d50cfe10dc46a86371b6d01860308063119a1c1c390871f11b222b446088a9056a2a72031c02f008e012401680630a82019c45687230e2e230446a8aa302ed019e454802f008e012401680630a82019c46c86ff113e23540bbc62b1161019e03082b50dee1bd413b83dd027e3082031cd8f0e66293c047889d00c607843b785dd00c2236411288c902ee18dc57380670ce50896047889d00c61dbc46c8a791162119434388d51dfe100c11280130b524722031c8ad0e2e3592030c06311621bb445a8061118a29343b7c76f1181293637688b5157a236403188b100c223146b78a4d11992af603188b10dda22d403088c5149f1bfc6b246ed8dda23343898a4e8ddb2af446086890dd92afe1f88b1b0aa52af638a8a4f8d122352376c8d50dfe293a315c6ed00c31194030406787e20012032c4e11b61018e047889d00ca232444f806311b2230474b8067162e2332033c721115a34cc6544065802601940248047005e00b4033889f11b23bfc03188c1154623343908d6f0b4622b42a08c3b0c4e18ac00a88b9080a1b342ff8da50ca918ae31588d89547227c5274a798bd20fe462f8c8914d21b440f0863d000a055426b80330ab1018e44f8eff044a023c44e87230e3e1c5445688cd11aa1a2c344879300c62282527c8d9149b22a4428cb6718c618f4428479383c21e4a451c02504be057455e8e4d0286050457c81db1829227e047889d0e121c2c37f8707118222b446a88cd001b003436847f98c2a217a3c9c25f18491dd62608bce8ee70834526821480c7018c44c476f8e2a3592399c68d11691bb634488b48c5732246fd88a889e713f42808efe874f147470a4061844a0184033830d0b6a0e9c35b44298b6a1ada1bac1790e6508961ba88ad044a1c8c4604375844a23041ba871f11990dd611288c1011e22740f08375114208dc10f8899114a1c2446c8b270576473c37a8c150da63a3a1bac22511821a2c38a88d4844b085c047889d06ea229410f822b044a228444c88ad02ba10a40f08caf04b63eac14c88d51a8e12761fb901f057e3224002855907763d9a214c8cd0e2635221bac217011e22741ba8899046e08ec45088ad093a233427984290c5513ce466808f113a13cc0bc88a30c571c1c46c44f3919a023c44e84f311b20aec37684991f9913ce37284f2893b40543458a4e88eb177457544298576289c4ad4375842e0dd44508231115a0574047889d085223340f08caf232e2afc35a88d907e21bfc46a885f0c2a)) (q (ReplayFast.packedGroup 6 0x4ea023c6f7008e1bca024c111009233c456c86830221012608884fb00920c920dfc6f70de618f40f941118d9e13ec54d91510222417a047c1e10ba2023c2c741b1857e3052088c6cf1bf6475a085c9690e162642076c45912a5020e07686a910e222143c18455110e030c4fb835913de27b4344908f01061a344e140838cee1fbc3c285b7046a07c40f6810b01061d6c3a0874b0046183462b40ed8d521e0c22a888713da27dc224890d036203b41908045011a044407cc68922a103b63c18455089227dc35489ed121a03b44438025036210940468045037e03e481241bf8bd20fd41c3411184be0e6a03bc0e9022201da0d8c78308aa243407c908f143a010c22489f70d5227b434689c3110e009400981bf136a1014217831703620cbc4e38d6d0b5e1992197c025068a00648a641b18d1a10bc02189c3004a1aa44e2832f03ba453c82f825f186a2ca40d881f305ed0cbe4e2859d143a004c3328d6c862f243400985990bd2175c4e389c514a61dda0dfc04301da1aa444389f713da1124208868d037e21b41cc8c2b060a328a0dfc02514c633ac1a884ae81f31aa434489ec81db1aa444389ed01da097c34486a922a103b6354888713ee00944f68449140e03b4276804506420ecc733838681db108c22489f70d5227b44438871110a1e0c22a81db037e03b418b8411136a13d42028a1d053603e4197894281f30a6c0ed8fcd01f10cbe4e28013043e19f43c88da305ed0c5e012832f00ba022403640ed938e076c02180250026175c3468c1d1ada270c4a183090842087c076809b03fe3b4c3c441bf88461aa444389f7004a11242f481bf068a00620dfc78308aa108c4fb86a9110e17a491b89c3004a1e4c16b844913da21c44428013138a1674344908f0b020c2418b84210ad21ccc07687e5128606fc66688128b0327144e18ca3066216043f98acb07221592211c6a9110e27dc012844913da281c2118e06940f023408e8ca490e31aa434889ec868b0d141f783848f071aa44f6868924151cce1268a3a811300941268a63062e416c04446ab834a06ac0d345e799d6036c038813901dd17562e786370a823f4229aca7501c605ac01c8b2283cb00e45568dfb0e6607945de40e382d600e44da867f137e30e434089b70cfe26fc0b580e310621f9452d832514da14cc5de880f1372189c317894081c71a040718871137605ac48589b70b32168424d89b888ef19c41f883f70a6a0012231c24b15ca0abc52f86aa82d705ac2a842dd8e0a03220b5c16b137e03245ed8681136e05ac4df82dd136a118c4dd847710621fbc3c287e514b603242ea8b9b13711756071890b0d0617344ca8abb16ae23b223bc0e312161a044db85b90b42260c2f589b888c705ac57189be85bb281c06440e38cfe0b7434180e30f060dba16ec4631372175434180e306de00e406489bf132a1a0434292ab124e23b42f384770922269401482dd10162504519896e8bcf1a0c071836f007203242f389be88c71a0c071836f007203244df87011376118c4d284770bcf21845ed44638d06038c1b78039019226fc23189831e2e2f6a231c683132a038c1b78039019226fc3408f1d136d099634589be81c7038c341899481c72cb434089b708c623b465b8983061a29944da845f0cfe26fc13281e9162e03245ae896f1646179c55c830303c229ac0718d5105fa0bfc3df82b504f2405c41a90bd0db217f48464b5d94ca26d433f871d137d2c5e53289b5140f19fc5034a658cfe118c47692ab0f05118e2318b2c8f0700e463c44638f06119c2318983136a00e478b867f186e03223c1c1e901861a0433f89bf14ca1e0c13c8325162e00e478b880b18f12c5e1308b17056a0be464e82708f0719fc4df807f0d0226dc3c1821d128245645ae88350f7e2e2444489a5228a260a5aec681174e26da3c1c67f137e2994130807f0d0226dc2038c1f03de321c3c18a93111232444c14a6592de1c14064803914c92cd6199875094db0c946318a6d0de5203e16286f507ba203c8a54b2d8d0a249a0b5c6a902d52c5e73e89be961b0ad44b147a39f4a00123cfc7510f3d00c601887a2961305147984ae38e02032227ac04309e90b7e16f89ac95bf082403b4acf9ae62772564c85112c92af65858a0b1e860012092c08d02492abe4b9872313852a8e38489c2953f23c422e89a8953b18141b348d98d3a236410747458c0e1d1254dc9c9135e40e427e806f13792a5e67a891523fa252a545c0f50e961da2532cc391369293e1928279020929362028c10940f1c0c4df48d9854a15fa46bca8b244d235648388e9132625fc2d6833508b63c9a41ec405178d15fe41e857e91a3244c3808916805b00b47cb460b805a182a1b3c02d06cd0b6601682d8919b00b46bd4573805a15ca052c02d0149133601684cc8c6b00b431a42ad805a0ab2464c02d140d1d5601687548ea300b43a8404b805a012a3a5c02d0e951d36016874c806300b40184749805a1d22395c02d0e551d160168744918b1c0c06448bda556492c06c48b5866a113458048ad8b5a01aa34dccc71a1e243a1ddc83113aa26846c28568875319c410281e284f7124c13d41e5827e3a3a0e8c9c519b6276a0b7c5e906f9034620183c2810f0eec043815d01a222f464940d18776021c35480d081a7057424188b51ba90346345815d0906) (ReplayFast.packedGroup 6 0x11c0f585e509021b3c61386c083d7120471a92391ff21b4c37b41958bca120421e89c50aa2492c4b8819512860944360419584fa28743528e1c808f038c2f28a1d080e269c0248e61032a00044e285e10d4607ac4e686850aa2011c24b924b0d8225c4128827d1c3a250a023c4071cc208b4023894283d7269c0ca89c50d46101c00085e10aa207ac2038e61134e28745f388ee83d7038c36781ea832b269c07185e50d9e0654815924b09363c8a0cac0e30bca065424d89cc832b447c203824f0bc214d47308049134e038c9258685148208b442789430f7638dc57f80c913ea06545c7424f880e2b620cac09b0662492c4778bdd1286092c66f820f0572282a071c68101c6269c2038d050d9e283c0ca832b0fda2a4c5e7917506dd065607189a7032a032434f89c30722101c5078e611a0a261450e824f017a24342dc8dca849f101c7308a1d0bc23c320cac9c301c6269c2038d05130a01bc29a85e117162e8c4e285990935038e0718195090a1a044e1824f0d0a21845358929121a350c2e689430442271440e80c8849f1a041c88195143a101c1958a35106e1f644e6806f0bc21b644498bd681c7154420382eb049e2b64071424f832a0bac2018681049d0bae477807f080e0db40ca8a1d05d60c0c03785350bc2213c3dd87c50f3a1e14192833d056a37ec4a184fb200a014219ecbbd04963b2c7ca8ae507ba387a181cae3138d0bae2038403058d093e01488ef130a0c0c88841958d02101c0ca89c725160bac03785e1130a270c127841113890bae20882eb13890b1e56c8534849f269c0248734832b1c6c4b8418d8d4a4842098d0f111d1036e277890480c7100c12b40618cfe00de06d89eb0d0604c401b80630d0a093c0c688bd0bd63da40ca8c7d191a01820c6c18d049f036c01b868300c61a144998131095a26844f5924b11f23da403f89b122821a7c1278917046636d2127c13100c600dc7b480db02d641444e589b1249623e4341868512662684340819501f625341b78df482d73c5c2f54063826200dc2f2868313421a044ea89dd00c622f41fc849111f2154403f816b10c20f7c5048917129a0cc452e416b80c600dc09885510d0a12442f286c1117a1a0c4d080db000205ac2018cc5095a27ac4bd80d9049e2534236878f0e5e1e247c8809b088213ec8498f3c80c7108c34189a10002036c1b7816b080633140988037095a27ac03181eba4964482031c9cb1342493c47c403781b6424434189a101b600dc09882c702d6100c24089e3095a1a044ea90991ed23d543428cc513ba245c4998063129a0cf447c807f0466194456981eb12ca09e4231406389121cbc32840378d062b6406d813119e600dc78b9090806f33cc06d89eb00c605ac4d889e30d0612b44d08681122e1a14437893306a223e4228807f04660e6c4ee8c7b006e253412588d901360ffc5c740378466028401b439b8d0604c406d8685126626841a888f900fe245c4d8914108a227ac031869f046610b41988cf30ba6424424883df1e990d46679868301b6278c34089eb13621a7c8a084ad13aa0d446a689dc86a3098c46381318d06268406d8c8d02d6100c340839b02621a1488241318d06268434080db191a05ac4ea898f0736245c2dc813113ba27ac849879b13622b041a8413187361a0c4d080db191a05ac20183510d021a1488283af026226c21d7c98f0d062684226835104a21a044ea839b122e16e401580db191a05ac2018d8513d638141dd836f0fca1fb424a8aff15262e3c60b841687371a0434189a101b636144c789d513d60e6c66289dd2126167c76c8dd2873706541a8c39b06a2036c242868322821a044ea898f075e245c2dc89eb129a1a84256842e875f1a0406d83af005210dc7918303212110de1d7839b08921a0434189a11b0a11f421b80bd137d10de47c894d1362028434180db13d62e3c3e48a890d0a463a1d7c39b092a121434184490d0226846c286832282036c4f5894d0d42036c34184ad13421a0407d836f1e190e6e1a8839b075e163448b43af81b627ac4a686a10d021a0c4c784ad13aa16e41d7842f93aa2f141dd43af8d063bcc4d0439b929a1a0c4d080db000205ac201868113d61a844c784ad16f61f9495143518846253447c898f0d06268434089d5152a245c05e8681131e1a0c4d0894d11f201fc06d846713d61a846c284ad075e05aa197c405160d00de4f586a113ba31ec01b42c79a6e00020c6c0db1e45052e2cd912281b70cbc1638039139601bc29a8e7501b6245c65b86850d0623e4499836f13422e1c3dd8aff11a606540c6839a81b7036c4694047864a00e4407804681b70d444a6868503060b1c01c806f0d063da41b78c0f23322a243ee814b04963a6c15d86411d9a036c107414b807201bc1638f69187a1a0c426836f0296272a1a8c32f058e0d444ee842f118e10dc131863719e510be1638f69136200e40378c3d0d0626841b789cb11f237d4211c6851265052e679814b24a21752197c2c70ba6234a163c2c7065e126c46942c78072272c4c782c71362114c0378535080a30f419785990b9a2b3a163c32f058e18f431f80050da61bdc16483248823173424d43f59b320be21cdc94d0a7226c2197c9e3131e00e44e5806f0d060dbc4d0845f0d020cba1a8c57b11a50cbe4ea8f6d062f39043e04111822a))) (q (q (ReplayFast.packedGroup 6 0x1a0416680a912d225cc05e89030b72036c00089750a6a1a746e640db8152011c01c80c90e0a1a0405e8685123e25cc0338969059a240c2dc86cf080e12b42d28325032e038a05ec047007203243828067015225a43408973061a420416686cf080e02f434292ab1986247c2b590e881531a041668047007203243808067080e036c07080bd0d0a202c054892f0e1e00a418d81b71eb90386023811f092a036c34080670a7a101c2a8817101c210046eb87b9130203ec5a040e1808e047c24a80670d0a1a0420380390192036c0708551059a1b3c256908b02621f5441a86d904f20c940cb85350a1604146d540e1880e03820b8c40702e20b1a098c7bf080e04c4845417189460654192413186062e24478411f81b61a0416680470072032438080670d9e101c256868506ca093c29a84c1026231dc4349115023e0cf2098c24f0a6a130406d8ca70d9e011c01c80c900ce1c04340868506ca0b3420384ad0b9a154455d83df116e142c09887d5106a36ac52786d88263329c3e583030acd03ee54a88ea81b71a04023803901921c0403384070d9e11f434280db000203ec28a832b06ca10fc2e6834d03ce1b0206dc5510a6a100c02380670d0a11f434082cd0072032438086cf080e12b4098817106ca173455d83df22da098c8548b7b0fca1eec3bd80db244e09f2131c403080e098a19ec403080e0984131d1dd11e201fc5bd87bb1b2509862018bc682e3098420641318a6a1a1423e813104c2202c36080a911ea262c4e8859900c504c629a84030d0a101c01c84ad019221a41b2811f21721a74201840702622dec03f87e50f76364c8ee8cb101b5047e24a80010056098c6fe815d01de0cf40a18171023e304a1b2c92f015223d44c589d1175a23421a8c04319b90cf607885570ab62ac40909100860f054c05680ee82e3125455d815d04c603bc0b8830723de050c17e86691e290c1e131815d0f463a820b8c49502ba098c077805b07e23a8478a855d07aa0f640b8830720b5081e00283f10a3a346208fc1d9232e047c00482068657147451c430397d61efc3bf80db16ae09f668a88e684970c3409cc5b90ac5038e6e6853481c3130416340678d02019c19240d98bca0fe445e8f171e42038c013851d0a4203846954067808e00e406484070d9e065c06c81390d0a092c13e819500cd09f601c836484971b3c20380470072036409c9081019104e60cb8491117a0fe434280e30272154c2ad8f29156244cc08e81371d1504e624888bd0bca1b041258685032e00e429d877d027221747ba926084970fe402d8f2916363c4467540e38bca0fe40b58f2114120f6489a40d9880e065c29a80470922038c45e83f90bca0e9c06c8f551e42009c2908de301c3038400283b9161d03660238f690072036484184910bca1b0410b88bd0d9e101c3428403095a03243828b7b0ef647d206cc4910bca1b048a2824b01b1038e02384911ec6011c01c80c92102011c2a88407032e14d420186cf007212b406480e3032b092c1578463041e0a1c09d827681c729fc84187010152365447a40998a8e1fca023c6850d0202640ca806f0a6a011c071827d1b121b1c20184c70e320cac4c5427d84fa0c0c04c86cf09023d54679427d8aa2026413e819500de14d42018047098e1c644a480a912262dbc47a40e381c6011c5fb827d008e1a9438c894881330264181422198c643ac36985968133065407180470e3a0c9404c822112e90cae22f92108607011c38c8681067a09f40719027032a01bc29a86c70806011c26380a906560c0c4d4896d16f6492c3dd8bd513010c0e195833d01521a0413e80e3204e01240ca806f0a6a1b1c2018047098e112c2a8830306a237c47c243518d8e100c2639211139d0c0e81383031312492c4ba4303889601bc29a840306a2492c4b9830312710d4603785350806261c49d844b06050cf60ca806f0a6a1b1c0248403067a09f41a8891b124a2bf43e480e3204e1cba1a8c19500de14d419e804704fa131c363840301c6409c927433d91d6038c13e84072052409c024819500de14d43638047098e01bc29a840311c2237c397875716f61f243ea87bb0a061294918802c86072dc43978b7b1e1a0cdc3e487bb061e140c918802e81c709f402384c706060d44024868501c61a14181840706a2012413e81950d9e0cf443c853306490d460ca8def06490c0e1a88195008e2ad41814351832a011c1a885cd06050d463258c3306050cf638c804686071c64054427d808e0cac181819504fa1c644bb432b8e3a011a181c195064a203c76542eb8b7238ca128c92100fe239a0f5ca7315f90656462804681c71c7470040478d02011a018c10900620c4a023c40701c606542e980010a6a100c4e189c5008e1b3c57d8599138e182450e81ea832b011c4e389c30c12287420386cf032a00044e28afb0a6a166c20181eb83d6250c3528bc683d7011c4e3871b04fa25c20cac047138e038c20381950a6a178420181eb0902125c12889430e3625c4821827d867a0c92128c0490d0a21520f5c047138e07ac38d83df12e107ae20381950bc207ac4d385350806011c4e38a1d1286094443b85c684a301240718685196e21520f5cf6901c506562038a70808f038c02384810bca28742038551087a00044e285350806065447781eb12861a946ca41eb81c6) (ReplayFast.packedGroup 6 0x1b4429a89bd04ca249c1d7882115a611f4228811f06dd11f60dd89bf0a6a26f4164898307f2124c264836e88a3265429a89bd121608d45c988ec875f06ec4df8535137a099449382c913061b44485823507f21bfc35b89c10892047c264899508d223b2176c5ab08a106ee0dd8535137a099449382c913061b44485823507f2015c25c84e310d6265414d81df0cea16642ed85cf136e26e417686b708d2113c47689a502ba450c23e82fa85db09944938535137a08d402b862700262084413867b147a2d8431788ed0a5a2502164c535137a0b244db85b5075e26fc24882ed12161224271899514b229147dd448985920ebc0dd89be85db0b241d789bf136e12244dc81bb04ca249c29a89bd0972138c176899511da0c347ee449184ca249c29a89bd043e08d411b8941121623b465e815d05da1ad47f684668913015c13289270a6a26f45058489043e08d411b8941121623b415c8cbc8913015c31b913905920ebc4df89b704ca249c24481bb83761b8a244c535137a16d400984e3132a1194242c6b70903103c4104467997222321d7c535137a26dc2da836f00ae18dc1d789b88593015c29a89bd059216642df85a9121626e40f08a0b0cea2c4c4ac42c988ce0b2223ac1e108e911f60e188b088cf015c29a89bd075e11464dc863706dd0ebe1d780570a6a26f422886b70dfe11644e089a50a3e18f4785445180ae189c29a8e9f13790f7e1fc85db0cd5015e1ef8451137e015c29a89bd12b21bfc4e08a1b12b50f7e1ef89bb08ce0fdc7ce895888cf0f7c4dd84670bfa00cc23e89b70c3e0a1c4ac447d87be26ec22889bf075e015c29a89bd08fa242c65781e114d223b4339898308e21664512447d88a226fc1d780570a6a26f42db86ff13823ffc4d287eb10421adc224845d0aba11b60ae88ec88cf0f7c4dd8451137e015c29a89bd0ce207644ad836e88a3114434389b688a3015c1ef89bb08aa06ec23384510a92199c17d446783760f7c4dd80570a6a26f479d86e30bfa21940ad82f905f6157410b81e10892242c231cd710b6e2db222ac45510be139c1fb86150ab20bcc3384455885e11444328667194111461fb8f1f111a19a482c442f9e761b8c758886487bf14d44de8c3b06db1c1c4e042e9959636344db410190be230c17b815b020106ee144895880af14d44de8265124e06ec1ef821f046a08dc4df8941121623b415d86b513820ba402b42ed89c613a443584e705362e72174c1e107e219c43fc80da837714d44de842f13820db421789c103760a9429a89bd00260ba422889bb0ce219cc79d860f0c2a21942cc9139136e217c0ad8eb10aba13ec22482ed0d6e242c40f85d1150a43944dc4451885e11444e042e9885e27041748959087b0ac45df42e98a6a26f41f88056837710bc4e082e90376114c1f8843d00090ba6174845318762702229c9bb08a314d438389bc887b0acc4ac42ed8a6a26f42db86ff137e3cec371855d0bfa11245b68d7085d30ba40dd8c89116227040f0890b05da14d44de843d136e1bfc4df8f3b0d121574643844922720f0a21ec9c10a6a26f4343836d8dfe26fa174c2ed05d214d44de855b0ab243644df842f06dd09961b689bb0a6a26f413286ff086f27044288958885f0ad44ac442d83c2094c17b44238252053a20bcd33244630ec208c64100090db61b68264881b22c470a43af875e0f7c10b8535137a1c4c37f8c7f1376270480a8941045608a4476890b02ba32bc0f0875907ff12747d543e389720ef21efc3df124d022624685e901110f7e1d78535137a08dc476821f128208d4485823112de057429a89bd0dfe40247cf89c087ab07848cb43af8a6a2d92153c2a711910e6e7d680868723292403a86f70c8632221b7c6ff13810db629a871313790d9634a806f05931a1c4df41ff936e01bc4eb41638d1a268c0ff82c902c617246b083470b2a07045188447078a12ca19ec7c915122b4c5c486d700a10b264a788fb1366028449a807f019227a451b909f0e7236ca0ffc9350d1a268c47d807f019227a44a78a37213e270459982c903fe2e7c4d941ff8b921a344d180c913d201fc1648d61068e16540e081ff01360cf425d89cd201a3e1a19ec07f08d2235c20a42c9944636ca111c68f0dca1a342e4864b067a232c0a0836d1a7e0b2415f8637054a0d9432280392046088c49b8f4f1bbd0db61a3844686cb172419e88cb057e04dc0a086370c9601bc340802506f61a342e4923509260b8c07481210d0e13da19ec5c907c50cae15b82fa8637078417b87591c7a04dc50541998d9a0662181c6830d5224f400088ae85bb2c3407cc0f9058f43dc1bd915112c6088416382a5058a1a2c03789bd0d9a408c4a5899f0806295473842c792c60dec87b82210dea1bdc9168e8e84fb0d1c64242639836267a12cc3f107ee1edc7d58759026e056c05f825883cf11ec0f3424f88fe057445c424382ba090c14182af05f1079e1a385cf1a2e45da033c06700c106de0ec865b12b505c615a895e82630af415f800505ca00cc7b3411f87f2121c8b48c890bde156c0ef8155156e0012044c08918c20012082c38b097e129207dc25f192d038e11f83f707e21ad452140e187f23cec6ea40db83c246f205ec0010d0625aa054c683008d019e01c82dc808f00e406490d500031b3c20380470072032425680670e0a)) (q (ReplayFast.packedGroup 6 0xb1e00082c681f3000407c42638002098a33ec00114a919ee0008a968cd30004533466580022a6a32dc001158919660008d0683a300040e8465580023fa2328c00111b516c600085b08c8f0004667464580023032321c0010d5911be000846e86e300041b843a580020e9231fc0011c310dee000837a8c1b000467245f38002457a2f6c0011a4d17ae00091f68bcb000485345e180023a622e9c001224d173600090f68b8f000441145a58002427a2cdc00113f5165e0008ad68b1b000485d4581800243022b7c00120bd15ae0008a0c8ad3000483245678002400a2a8c00122a1152600090228a730004834453580023562296c00120c1140e0008f5889eb000481244ef800241c2276c0011155135e0008f6a898f000463744bf80023602135c00104d512b60008914894300044e4449f800225e2134c00104d1125e000894a892b00044f0449180021a4a244c00113cd11f6000898c88db00044d74457800227b2229c001093d114600084a0887700044cf440b800224c21fac00111ed0ebe00089da86df00042f643258002274a181c0010be50ab600089f085470c245ef428b810605ac009920b1fee482466c84051b89091622e88f8843717a462241e5800226bc151898c832f0004037800b135e101454d816b13ce33bc252413b8002258c02bc13b058a085402b817b00020b147658ab51912409202bc00100ae0b1410a817f1cba065c893405780b20174162806f00ae3dea0cbc00110a239748a8413b858a09dc037813a832b15e4347856e82d7439c0379084829700044ad902481b300045649150819318fc0024089804a17a4126806f07f2124c64483070ab6154c1c3811d076e022427b40c58586254205ec001135e36ec5ee40a98dc226a2033c3f505f9017e02f86e280c30dbc1ad400180020c92023c6f31ee61b4a01cc3351e0d00de037800a8003011c33f8037000200e43418992807319fc01b8001015200e43418906807319fc01b8001018a00e4341899a807315440ca8303043600e433f8037000201840628047204e45643418197190e002c39788970f1225fc9258646807300e433f803700c20324823406180ce0182054c0670152018605e806081531a0c21d403980c202a400080390d060d8a01cc6830072018400080c501520654181804722b2065c643899b11aa437434080d88073018400080c5015200e40ca8047204e45643418abb032e321c645899b0b322aaa06ec0dd0d85032602380c5056a28b2033c2d700ce19fc01b80010d0648ea023c67f006e00040238681018a1a0c4cd8907133216840a5867f006e08840648001018a1a0c8ae899a82971a0c0a584570816052e33f80470d0203140ca8303006e0004341899d0516266c483899903ca0ab449140478d060ebc1b1814b008e01820a5c3af06c625ac3408999018a266c0ca8303132e05ac122899d000e166c3f5814a82d708840b5443b875e0d8a205c67f081510de25d924e881700dc000912e87cb26b440c883d13a1031634180c5075f0004030416b8e220322062c061075e06540b58f6912fe0d8c483840b0b9a29ac474830307ca1a14491867f006e03243508ccb0b720312205c16b07ca03244ce870100c10f9615a8dc282d7065c0059159032a0c0c4c986a707ca102c0b5924b19f240a46598a4c88170654181836313261a9c0cb8c87120e45644ce8dd119950f964bf81950606264c3538197190e0d8c48391590d0226642dc8bc70876018209dc13b022a1e1a0cac6830cfe00dc00083af032e06521d7d23b00ce25aa1d0c32512c50b8606489e881bf02c46868447069a0b84684821501be2b7c0298a8c85d30d0c002400b8a6a26f400589b505d21c8c4b7438f83c2174458d436f9a661b4a1b6c81f144621cc04d844686b734cc54742e986b614d44de800b136a0ba44df895906ca1c244e0436585120ad437b86f50efa3a3a1adc00b136a14d44de87090e3e26ec13289c085d314d40058b6484cb09948e786d284cb39944604201847e08320e5c0131cc506ee15d820102862d2a005c535137a002c4b78721037506f61fc847b1e5106ee29a89bd001625bc4dd870b086d04461fc85d480af0c040888276801714d44de800b13760db40dd800b1376015c3138535137a14f437286f10a3e32244d286431372168c13281bd11da117435b8821104e207c5658a15066e072c1378958839714d44de82d70e2626fc1b28289136e3e8c6c681ca837b015c0dd8c890c8626e400589bb0a6a26f42d181bd0de21b94313815d1fb20bf44a0825f121618bc38987f306ca0ba2132c057037632240de86f104ca249c29a89bd042e08dc23682fc837709944938535137a06ec4e0835b043e2c9c4a0435b837627041d7805703762704005836f0a6a26f44dd8713137e1a1c4db8b27128226e42d1862700260d6c3f98a3d15961cbc4138ba10d6e102c344899486b714d44de85a30c5d072e2ff85a3146a20344038ba119aa0e3c1d087b30f621de43da81cb0caa0d6c1f243af9bf63d3a1b7c1bb082e2702176c2490fa106ee229800b80ae06ec164800b137d0b2632c865b0c2a219442f84e902b60bec2ac81c3028a0f74002400b80ae06ec32d8535137a1bfc4e0863f0c7a3224002800b0066135a0ddc0570a6a26f416489830da2242c0dd89bf05da06ec4df82c91306) (ReplayFast.packedGroup 6 0x2c440228447087a0f341ed92208a0310042ca417d8a5a037c2af860d0c5614ec2fe82e109420e841d7858d000205f428285070a021b2439787f30b2b1d543d3887b1736167c19c417d82121b242508f3d054a03e43458289227e102c13884b909be1374927804507ea077c17b8379049212b4095c81d092d042636484a109fe100c25d8f3d0eae0a9407c87d5051203d67408daa81bf157c306862b0a5a14ec06f817d0f5205f425084bb08060b8427f83a1080e1b2407a87bb0f3a2dec6d585a501e6212c16340f58976100c17084ff0d92181438c841508fa04ac2d287570faa36ac084874b0ed203d2095cd3907ea01fc345840a81eb100c36487570faa210c2528dab0bee03d409586ee82fb128425d840305c213fc36485810eae1f542fc84a481bf0e842af862b080e14b417086c90a76183425085fd01be11b433284570b0210043ae8b7b06621eec163855f0d1644fc20584b918d62e2431f83f50b9e337c2ec87790b2a18ec00c817c81bf157c30683a10c5614b429d868b0f6a0a943d180df187e178206fc0df016245ec3c747a38bfa1a2c20583f50f66127c3d185e08f671a2c20582890f6611f41fd8bad09591ed62af853b0c5618341d084070bfa1ed416347a38f6e1e3c3d190730ebd1ede5cc82c102f609ac10647b588161ea4144913f09721ecc23e83fb095a345484a8bad0fca19e41fa8a231d6a125c33d81fa8f67352c2ec8a0b087a1ec607e827087f70a2458c8fb70dc618e41fd47a9880e1284237845f1a6a11f23d1c40709420fd432d809b17751e3e295852700090bae0d284ad05d634e423e471184660fd2315c55f0ac218322cdc40b0b3612fc77684ac8a5b157c306852d0ac31a2421d452d8abe14ec2b0852d08da160e11083a08ac30b7437a452d8abe14ec31b852d0b06157c29d86370a5a128401b84bb08961014366862b0ac23c32315c637075e14b43f98b948b0735d401b428d88060a3229dc4950bfe0c92003c0071339082e105844689f3180424a43cb8d0648e43694333946e32bc33d42bd8c563222062c67b057a075406242d1a0123e7a062c2171c6228da052c63d0df5006e009891f00de031433e8cf7046e25d447283cb09f2006c4b68d8b0162126427d851f0a2a1c4444086cd12fa25a415286310b52160c377401b80de19f467b891f046e23941e58217014a25a4249801b0112131a097c59d12e5029603783cb0a7601bc33e89f3123e08dc0628975079633dc47284f912fa1e3c22c85a90f461f345bf8c19066604bc052426d89a600141f8855902b2219437184b3041e09b416847a39d7e25f23c7c401080a25ac01b8689098d14ee428895089f30cc4441843314a225b224cc8b11b150e4611f84988637174418d41058d9a04121b2c26506c90b16162839089ef147427c44a3894614ea278c4a309ed12d625184f0873b128c1ce439f89460e7a005c4b5001512be257800a896712cc00547879892002a04bc09700150e5e1cb800a89bf137c00540f781ee002a07ec0fd00150e561ca800a89bb1374005452b8a56002a28dc51b0015145e28b800a8a2b145400544d589aa002a269c4d300151346268800a899f133c00545278a4e002a1c9c39300151e0e1a68f4c8d430ad413b40358d4200d21afc01311990d761ae835e8777157c1dd431b84a60c6a246c48d114508b6730822c8eff0aec5a546a38d4622d23bcc5cf11391dde02087e28eb709248654105880604121bec231199909ee13d837c8e8316fc5744297a02a0a5a00cc5d700311ce615b87a884470b2c111436590a20d92176c6b505d90e464288390868b173c1a242418bae090234cc5d70d311cd62388b3e8e6708fc7f743e780660f9a396c1c1142d1c7631c88be8597175c165471b8d9a3c622e4c2531b21029e2e480a68707122c1c1471989762f52060c5cb01811c462f48c608e1f010c80841a5849a06921d3c47b074d1bf654f83248217042c23e44f389e6125a37bcc4109291bce7be840a8de3209424f46e199b20c9236cce1107411b5e68083ae8d871bf424446c197ea0e82359d1a109111ab690484968d57475c1d046a99fee0eba353d1ff07411a967ef83ae8d3f1cb423e46959e060c922b8c57108751a4e82b83a08d0b438c1d045a7a1e60b822c9d18305c112c66f6848888f3338c17042e7826e0b9a208cfe509590f2e062806f0cfa31545e5807502bd03160378cf70cfa03140b28bcb0b4e300420840c58cfa33dc48f823711ca05e4062416594163bb2037ccf70cfa0f2c118806f02ca25d20d2c0b11f5d03160628a2a82cb17341ba837a80df0f2c1188971002619f40b2896908d617341bd923900de002c34186d309f625b4366803882e712c4005416599ee05942f4837a82cb05941e582310cfa17341bd863d1d8e25420b2ccf70cfa05cc0ba83cb046208dc472816512da11e4543417382e61a1c2a84173879608c411b88e5042e33dc01281a50d5605ca25bc4b7001511e667b867d042e08c411b88e508f225d40bc8b590b9911e600985cd00de002c3598405206e1b34892401b8b2617342f48c61004a0c1c1fc882d00360f6c1ec866b1a1611e42f3c8670aa5164e2f48c61004a164c0b285e70d073b2c90b4681923e1c5c34040898bd23184044468192661224118897a8cff02c490d40018002354a16ec00105b9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44fc24482af08ee001431c83d107ba291c1d7817f0aa616642ed8215089211f404d8537003e11b406684730ebe10ec5448b7c809f1414347804e80a3134426a8a03058d013e0c5809d0742013c2828687091213e401b82e10c6a125c2fe853b00a2134426a8f9d008a077c16385990b8a17741d7863f147d0b1e5238675087a4162028c4970816013c01b82e1031602741d085050d0e122431a84f90d92165421d85fd0a5a0a941df860107ea01443c08a3d0c0e0b1c39283af079e1004236851509660f1443d8331088d181e07e851b0965180601b82e10d9205742b98601000a146c3d8855907ee3e72300c8a908fa05740ec8a6f07ee36c457591670cb211fc2cc83af0cba11b22b9c3f10a2e15621dfc04f006e0b8424b852d05560a94205818b013a0e842828687091213e42fe827904fe1d143a883bf0ae6057459587b1000915ce2b980050f6a055413482f88ae700dc0ec82f704d22e64283452d8bfa02741d0818b0a0a013c343848909f214ec24b840b006e16942ca843b0daa14b229dc40b092e19ec10e85dd03c20fd4523843d195d14b601b82e10d9214b402883f502ba39c4200865908da14542ab45058316013c1d0809d0bfa1834269913e8317013c01b85a5092e02742fe849f0bc2062c205867d0a0a183426986e304f2226c296ce490ef51416027803705c23e3419dc705093d062e027868b006e131a027c04f0912062c182c6870a75062e0c5849f0742013c24485950876100c3668497013a214434582e10b4a102c39787891c89062e1d0804f0912165421d84030d9a125c04e85fd05121a1c34586e30a76102c43584e706ca1cb40ef82e116f61dec0c5815d0a59062e397878916560bec561800508ee0a94514883f0c4e3cf4182850b08d9053e14486e310d6077c78f8675148e2c4c2a7809996560012027c5950876100c04e85fd059a13e43d082e10b4a0cec25687a30132013c0ad81550e4a0ebc2a387f3173621ec2d6833108fa0fe433a827b03be48ca027c5950876100c3d085a50d9a1cbc04e853d0f661e8c16b86070e561dac27c84970b2a0e8421d8403059a1e8417085a5067612b43a280990bfa18d40278725024e053c15986cf0ebe1dc43e4818b08fa14142368783158e15cc1fa8643044e007c066809b00a7014c0a345738566346423f83f70aae216c27845058806113459a418b8f46027427c8595074210ec20182cd0f420b842d2833b095a1ecc04c85fd0c6a013c2bd85730fa61cfc301860106b20fe428285c10cea071c0c5843b0982125c7c58aa517b211b2027c49708060b842d284ad01320ebc3dc85471f3a1fcc5958b9b10f616b423e850507be19341ee8bc92286112423d83f508da142c027409981320b1a3dcc3f7075e12b420186cd0cea19ac0ec9075000a0f741ed83b104f611f42d690de8f6f0fe45ba47b3859a0cec3d085a50b2a10ec30184030d9a1a3c7c5867b04fe020483e463589f2027416685fd0c4e00042e287250cda19ac09381df07ee18d402281070e891e8e3d087a286770cec23684f9059a17743d086cf074202743d98b991616001426387b58bba07840aa8aeb15851ece27c82cd0bba1e841d0809d0bfa1e8c0f086d115d61b147ce8b2b0c76056c50947a38d9e131a19dc4f9059a1e842d282e10b2a10ec3668497013a142c19d87a30f4f1a3c20547a38a161304201870517b23cf424f83f5054a32ba19dc7a10b4a165421d84c108061b342fb833a8f4313e43b4c3a110a202723aacb8908151d4e2248cff0c851d2e7d583f71a310c162238305087d0e6610e83f4860b11fc04d83f5043a07f208ac515095e12cc08a8ee915a2111c1828b69069e0e62396c5a504ca1522357c43d074118fe15282fb05ee0574134463b81b617740f08b7700521b140e081a28c573e741d045ed8b8a301a2cac68d037f1a24306409d837e027427c8f8e89df17941319122808f2c9c15d80470e5a3faa1d6c28907410c4e03a83a08063128421d84bb08060ebc33285ed0a72115c31587d516f600e46d587bb06b200c420a41bf813a0eb41708595037d00e6332847d08da13bc01c41bf81f200dc192868d0876100c2508f8f097a181c7c583af0d9a06fc13284fb08da14e422b862b0eba2dec19a87bb062648c43d085728c5714e422b8f0c8b2b0eb4170809d064a3e3c27c85c509350eb6372809d0b2a0c92099c4b709660eb409945f98f062d0c2958abc8b2b1a1c2b740c182f22f02001c5cb0b0216940608179157a02e4001457f8f1e12ca296d22707e9141e2ee86c50cda070c13745058d1e19ea280c5a50b0209245fd8ef50d5d05f626f817c858f16642e280de82fb137402240df97360eba04ec55f0c1a0e843158407013a0a9461f82c6813b18ac0be840108da17f42af860d0a5a0b841d080df0b1a0004084853b013a125c2808289227e3ad442582af09be137464e90c48a0318ac20382c6813b18ac0be852d05c2037c000858d075e0e84364855f0a76183425085fd03ee027428286ef10862eac2bf81fb0b32168425682030d1619f2101c1e10e761b1204ec40108da0e8428086c90942141c37788430fea2eac2bf820310f6167c04d809d066211f43a983f48a0307dc200846d0bfa042436485010ff628f43c88845040607ec377809b042e03e434584fb051244fc33d84df09ba) (ReplayFast.packedGroup 6 0x19ac33881dd060505b66c590550b1a10ec2698403064a12e40de847d0c864842083c43b09a6100c43583250972079c23e83a51b16041c1fa8643000a282c20981d30f8219c433687ad07c216642e88d1f0959041e05c81e708fa10ec25c8d8b0ada111c3a983f50a960cc420987c10f5a03d425681dd162903d62dc8d6a819f1a1c027809f1ff6131a052c09f009e027427180a4819b171455e40a5877e131a04fc09d013e10ec05284e30d1a1832052c09f0876080404e8aa10a75027e100809d009e033404f80a50ab20fc435a82f9049214ea052c09d013e057429d409f819a080404e804f013e4154269886b0d9a100c0ef80a502aa05742a783f5085e282c2c682b705ee085c11f8e850815029604e809f10d6077c02780cd056e0bea04fc4b9019a101c100809d009e17f40b5860d0912027c14c85c50bda1c9435a82e102aa475417d82f903be092411f812307ea102c052846d0a162e243dd83a10f3a03d2052c1550b8a079c5a18b4502da15e204fc60d02d60334100809d009e17f404f847d014a405406781070cea1b142a7832a820f163420381e103be00ac0918bf107ea190c08340cf8b1a0b8420385dd00562fc41fa8643019e077c09181078f4e100c244816b18c9033e2ee84ad08fa00ac5f883f5003e101c3218599075e1e9c03f823307420abc17d81490a9a033c7a38760814b0ebc25c846d089a041c05285990bba12b40c586270cbe22b43f98a89050a0ade15783a0850b3f6417b83f5047e1d520c5c6fb1b4e0b8429b812389a21354022410787ee0fc42a786b523aa0bec25681df0cc216b402286fb09aa14dc17040a5875e11b420086750cd6078431384ad0b5a197204fc3af0c1a101c100809d009e17f41fc85db07be450c33a81d9024611b429c8569013e0efc326409fa2860fd431385fd0da20fe4244816b097202941ed82e104f61514184810709aa2f3c3a2850b0f761d9c57f879d013e385a091c5db07f219d40ec86d12286009c1ef901508f61ffa066c4070402027402785fd019a062c868860d056e048c1fc85db08f619d4179855a8247048c14283a08247101c09182e700562fc432183f5075e12b423e85ad202a0b84000858d21a2122402284d10d1e102c03f8a1f109d0b9e6c582470bba1b4423a80290bea011215bc09d21a21834100804f0bfa079c14c86b50c5a17145a18b450af21a3c68d418b809e03342038201013a17f417383cf0316079c55e82b902aa02e4316855915522d0c1fb816d064d062e1e780cd0402027402785fd202a0adc0c58d8b048e0784172c6d100524a9c36242b7856e0b94362418b879e013c066809d0bfa062c335866d07e207641778be10009062e04e804f019a0f5c0e0818b07410f5e066804f083a14ea1e7c2e7019a027402785dd0bb600ac5f8853a85cf0eb430640cd880e080404e85fd019a0fc428283cf0b8e1564306914305ce0bcc42f8aed08aa45bc1eb83bc8a0b17f404e8201019a013c05282e108da048c14c83af0002151428290d10c1915161f88a470cd607840ef83db095a011426883b70a1609ec23e85ad20f514162cc85db08fa1e6c268862a853302741f885fd0c723cec33585c50c19033614c843b019a0e82270c15514150336100809d1f3a0a142708af901990a66027820105320efe76583a085330efc20582990d1e18321e7c5590b8e0bcc5ba43bf85c211b413c8201009e02741d08f9d0512183424484750c6a12b41df83f5019a01fc11984b915e90efe1fb82ed02ba2c841d7855908fa16b43cd84d08403027402785fd040218341d686e310d615142a18f3b03be0f7435a82fa84031a1c027813b013a013c24483bf0b32176c2e283af0bba00ac28282b703b23f64100868d0c85080604e8489077e16642ed85c5075e17740158505009e0adc0ec8fd90bfa08042ca83ce8403013c24483bf0b32176c2e283af0bba12b401585050c02027428a847d056e07647ec83f5003e080420582330a7612e4346843b00fe100c20a8ae10f891806170863508fa027402782b703b23f6402c805d09f611b4251907b0876133c29d450588fa13ec04e804f0bfa322445882e108da18d483d843b0a0a00141f8851707ba369c29b8f65089220cc32345058a3614dc224864704920c1a1dfc04f0bfa027429686b509120efc282800503b23f6433a85958a8614ee06683a08a5b0fc41ee866a8a0b0ebc02d80590a4a146c290907505c211b45bb83df095a11f42d685370eb6191a1dfc7250c9604fc178c27707410b1e1f88eb0819b027402785fd055e44fc30680cd04de44fc02b82af1f3a0fdc13b80fd058e22ec28a818b095e0f3c1c98004858f0fdc107821505de0bc41e783bf0ab103362fe913f0912013c02b82e10c6a183404e82c7227e015c0668efb0bba078439c86c4819b3e741fb913f0d1e102c24483f5095a08cc066818b079e22c42ac85530292112423d847308fa10ec00f807f080613043e143cf83b20704338418b9f3a0fdc1578f95042a0bc46d884390ab103367ce83f7227e015c17083f508da101428580cd03b2459c57583af0b32176c0c540cd8d1e102c1fa84ad04663e741fb913f00ae0b8424483cf0ab205240aa82f301990f3e7ce82af077e0bbc5728fd70286171439243bf87ee2bac338883f1db90b1e5c1804e8317384c23e40cd895a)) (q (ReplayFast.packedGroup 6 0x43408d40c983c238f452380c88327125c0c986e50cf6062c4a4867d03c2125c48d8a37042e066c4a1837d02ba04c48cb419b8e12125a0c5c0090d0e062a06ec517095d031623f8d168013125c0628e2700121c1c2d34009892e031406e867d092e002451b821702ba043417c40c5801219ec33e821703c203144a782f7021b0ad449b40c5892e28dc10b80090cfa19ec0f09197003b1c244a14009892e246c51b867b0cfa007400489490ba2251c086894306fa057406285a70262064e37f894c8263217c14e828910ca43441fb9117040a39a423340c5946e19f40ae80c5191207cc1f881310ab1043633e810d0355002624b864f01ba19f400e80090c9e064c1b7401d892e0074713819b200d007634a80090d3e125c2da8a370cfa19ec10b81e1034e050c42f829b07c20fdc7808943003a11ac3448571061a3a741b541a78cf619f40f08497123628dc0d5894306fa05740d341ab929a1c5424b41a799ce10f449b419b821a19f20c9c4970e0e105c4a7419181de2f942ab418ba00e125a086c289126d002624b8a370012250c08687090b4d01b63c985e903c207040368639003105ee2f481e100ba0fbc215806c821b125c51b867b004a19f410b810d03c217a43c981b1165206a461087f7017e38f408d860f2401043624b8a37092e002406ec10d1285002633d867d092e037410b817b00120fcc08090071c4d037651b817b001219ec33e8493042e062c06e85a6831728dc33e80c519123c5206ec49302ba0bf40ed8c472311002624982170cf6009433e815d01e22c940a08e4d031606441bf80090a3a22c405f81d5201603720c8c67b0cfa085c1f983ed000a075405f80dd834e067c2f880dc8013124c0128555070a0dfc09084210bc6002459e418b8cf6009424982170cfa057459281411a4639320bdca370cf619f4199914308662c243c9414383c2348407dc61510ca217c07d400b81ee002a086c8750e3e2a0a072c79f0621033e0f482350821027621e8270812b100c257404fa37e013a021c04309f20c14244404f9956083a021c04f013e010c34383a100ae131a021c043075e025404f804f013a17f4306832520aa1b8c1708001019e0174344843b01ca145c1ee851d0a5a04d423685990f3611f2072c3f100ba016c82a82e10ab2154c7f380d701ca1bb4249826d08da11f42cf879a819f183434580430bfa027404f860d012a1b8c067804f20aa1934086813587f219c433581ad0bd2078a086c043009e02743069055019e193400285fd012a1b8c04f817b021a04d41fb8c6d0cd60b0c0cd8191041904362fe809d0086183404a86e3009e4154067864d028619c2067c043009e0274306905505c200042fe80950dc60c941d7809f037e03540bd81d702ea17f406a847d021a10ec02c86e303160e847cc82930be60fdc0c980cf041a13ec126907b1b9e10e4236418b828619d20bdc30306a204d206ac3f9040a05ec2888671038203520bdc3f9040a075c0dc80d587f21a2c10a820d04d603547d9410d8b42167c256847d03ae1442021c09f021a183402185c50bfa0274027818b14163bb47a1800507e23b243374043821a18342e2809f009e17f42bc868d03a603340d5804302f5074e027818b813a074c800818a83a718dc0c5c2e1021a062a0d5c5c5141639547a188cf1b5d05ee2e28a0b1dda39547a188cf21660d2c639416d800a282c6b3410d8ac202542fe809d0dc6027c027810d0806100423685150966362c899855907ee3e6408a410d812a17f4371810d05220e82086c5fd012a0274371810d02870fdc09acf99074104362fe8095013a013c08686710cea282c2c48e870ab20514459410d8bfa027404f80950dc60294027810d03ae001409a814502863f6a09ac559026a04dc7ed410d8bfa027404f80950dc602940279055095a4a740f185c50b9e197c02c820502f60c9423e8605019e04345dc8d66821b1b3c29e846d089a128c84a8eeb021a1332067c5590aa63f9c0728212814b01741f886390ce219ac0d685d103c5025604f804f013a17f425c80a507e21da417086c9050a138c269886b09ce13a421d8403019e18e40e985d90ce20c941d2847d03ba06b40d584ad012a11b42c0844d1e19025621d840300ba22c465a834f073a0254376844707ea388c104885903ea102a067c09d050a134c271843b0ed20b8405284b9013e013c1d7858d053205b4285846d019e11f426984e30876100c36784b91f1e1bb42cf86431c0905b6201816c85331da4170858d013a0a1426984e30876100c25c84fb02d90a163b4828483a7017402d86390b8a3e6c72a8ced0cde0d2c0f181ab0af21a345a241bd8a16223a067c05b0fc202c40de40a5813e02742fe80a50a86033c2718f65098e102464440cf813a02942a184fb097217f421d80cf0a2a147c458852108060b84142886b03a619c4505858d02d90a1604f84c6819f013c04e9055013a027c24f80a509f6033c21d846d080212e4170858102d9033e01b84d3019e0b82052c0a505c20efc0274201808600fc27840a5814a1a1c0c5c489013e0cea067c70509110296052843b019e11b420084b9009e0274306905509a60b842c0850b02db1b343ab87d5094e129407985f71e7a0a9417840cf814a027c027809d0bfa033c306905509a6041c366886b02da15b483a854b08f6) (ReplayFast.packedGroup 6 0x1b240c883af0ba2282c0d98841100a17ec1c4813d82a2078433a908d0fb60ecc0a2813d02e506ce37782a51829064600480370b4e1b240d3867d0336189c23e80d7026219942508549032211b20cdc1a708fa035c09886650942002401b85a70a9211b4086803f0cf619f43648b19075e00040c8c3351d5a210c38186ef0912084c1528c3e8263069c33e810d042e19ec0d683d502ba002401b8caf026218ac26890170ae610f2004c67b0cfa04340f081a7007e06b410b8009091206fc0c8815d07aa32bc42f849d026106460d380d70d9a15240d981a70cfa19ec01f810d0012122401cc3fb074100260d383a10cfa19ec0d6803f021a035c2a486c70322078410b8009075e174401c8caf19f610f201cc6cf0add00260d3800901ae152436383a10cfa19ec0d6803f021a06442d3821700721b4438184a0807311b4202872f0f92142c23e803903ca06f40ae83d5089210ec0328f9c832307840d880c90bd217441d78039156e17ac65740d78cfa043413282170cfa19ec0d6803f021a064406b821303360fec2b7419b8ba207846578e3d19f6282c5e985211c51035e0d380d7074104260988cae81af069c1d785a70002043433e809f0b4a064423e867b03c200fc0d682170336122414486891f1e082417f82f70ae230bc21e81090662149c21f80d7088d066e2d3867b0cfa04340f0803f035a1b3c281815d195e11fc21e82b103272f2423b41918cf619f4086803f037e06b2086c1a7035a19ec33e8217043e04340c982e104da048427a415782a2066a090c037004a05742498ca502ae0644726812109e214941f98f1482af124c0ae8ca502ae093a136c1a703260b8410f81ad0cf619f410b826d02ba123453081d518b909b608684f48327069c08684890e0212520abc1210325043633e803f04da217c371868904da19f433d81ad007e087c11a81a7042e15ac42f8235006e12d40ab810d05f1064e24180251d5e064a136c1a70cfa19ec0d6803f043e08d4012821704da12e427583b3076e15c414285d711323b041c08eab08da1524332845706620014580815100f232fc0a083ad05f10a1613681a70cfa19ec0d6803f043e08d424a81a7075e1794275857109ba19f431483a11cd604242d3426d834e19f401f824d875a1b8a11ac20921a23ef41f9885e843f069c10f867d075a19f433d81ad007e087c104856b043e19f47358212843f069c23e84950cfa12242cb803709ae084c15a821d082e323c3f985e51aea11b210ec2b5082e323c1d78c0308d9084e0d383a0818b11fc0f4406988fe22c40628068841b394c002417b8ba2291a00cc01900b605ea104d1bd0dc6076c43541e991620e8a0dfc06d02ed063626986e283171c24494403f8012062c01f41499e8224d201fc67d0cf606b40a48217007e08240c681bf0875063601f81ad0292083410484a10cfa19ec07d8489006e12f40f4821703c206a423e800902d61a5422f8403031a3c3416e83af0a9214c4222420d8cfa19ec0d6814901f615bc104c1e90cfa19ec0d6814901f612240b58217007e07840ae8caf232e010401981f50ae20824224865908fe152410682a1087a3c342608572841b06b433e867b007e052407d8dea841307848cb80330082057407d8db10c4907d60ae848b00ca18920f4c2170cf606b401f81490cfa07840d48309074a07a40ae919709160104032803318a601120f4c03f042e19ec0d681490cfa07840d481bf0749078e414852883831744585841e81f7078407d41bf83c206a40df80fb0add06fe01b868905ba05ac08d82f7202e09942998549036700e41d741a9804a17a478081b3035106b60048a370732102a0a4c1bf0b4a169c01f81490b62069c34a85fd0cf619f430e86c90ad601040ae81ad091619641d28dca837f00fc30e8689037e152401b803f029216c40d3847d0d2a17f452b8570837f00dc01f81490b62069c23e86950bfa19f40df857100c2179452b41bf8d1218720a4c1a7007e19f40e080370c3a052403085e5055a158420382630fe60dc20a4c1c1006e1b340d3803f0c3a085c33e867b037e128424a86950bfa11b42a48665080a1d5c3a78b7b0e5e1f7c51a87bb0f92078c0a486890ae2115c25d853f0ca615920f1c0370ac2074e20284bb089634a420a809b1c71070633d803f0cfa15ac0dfc4930373057430e80410c420ed462341ad90d6311c3bb83b5008906ae30f8157050e0be20d3c18b001100fe004803f0317087c43a403f8316102c01f867d0cf6002410e861f042e0fd4357815703c20bd414383a08317062c2cb803f034e1abc33e41a78cfa0024205821d07ea18640ab829d042e0be20cdc0af0327120c3c5418b8d0e19f401f85eb0cf6085c0c581e10c22046a0c5c67d007e17ac004840b043a0fd433d821709ea057417e83e703aa001464492350ab20ed41fe403f801219ec33e818b007e21d410f821d07ea1a1c27a852302ba01040c9810d0df1064e29183d110361562020c1db036a46f201fc18b007e18642cb403f8316010401f86870c45062e004867b0cfa085c0f085dd0c1e18440c581930336102c250821d19f60fd20cdc67b0cfa07840048217146e087c67d89288327169c29e85028317085c43a821f0236043615a83a0801319f433d8217092e28dc004818b129207842ee8193129e06c4064860f0c22))) (q (q (ReplayFast.packedGroup 6 0x157406a88650dba325213ac6df04dd093620184c3245d068e11289991336264c4bf859d0a6d04560b380230caa1a2434584d304ea145417384b3223a362c1c48b69049a190c0149133088e15cc2ac80b9000a0fdc1478f4f022a1b8c2fe92010cc6199c0d18f9312be1adc41088051a050a3e269813123b109d608586550d16059c011868902e60894385897312ea006c4b689690c62167481787e683af0c0c1a8417389a604c43718f9907ee0dac1b8851701aa0012035c925125a3b9c035892082cf1954011810b0d1602943658167015a1c2c4b9817303ce0a3c4b441738d1602b420186890de205b41e1890282db3bb40b682c3141505b60bc877304ed02b610b824d19ee3ebc056816482cf1a24385896a82a717440bc8edf15790296345868909a60dac5058eed02621b8c1488f99014a0fdc1a8816d0752162c8568567072a0ef2098c8650dba09d2011c68700460b840a980010742008c1d782e10d92195408385e10d1210ec2d2816708da0df4201817302623cf20b3c023092e0b84192868908761a2c205881d095a1b242f085a5080205cc79e850b05a5054e01183a100460b8436484970d1210ec24f85a50d1600240b3846d02a6100c15441678d921004154410b8e162542011c0230b7500be2328428804700bc2d286550d121a1c3458009021625f44d189d7129e24d41bb837d13be100c366859d0a8e2dec18c877110421f943bd89911f862e9469283f908f60e9c234872b11f61cf40f4802302ce24642f480250866075c1c3833f15da0cb21bbc10b0caa1a1c4eb868b126a253c34489a3005e054c3668319066e2642085c6550d160024343802f0b4a1a241bb837d0d9621d4385896b12e624e44ba8403063218c42ce881d0e5e042c48187f3104215f435b833108d210cc472437d89a6145417384b3223a2da4193844708fe0f121bbc6550d161a1c017868902a61b2c43a870b12d625cc49c831902160cde2e78aa482a7134c28a836b09660ddc04b402f8d0e16ec0a986890d1621d4004833712fa268c4eb8d3f1366253c4ef844f0b3a1f9c4108827103e2b2c5698a3d14462bfc5d28d2507923a4c01743378caa1a2c004887502a60cdc2d286890e1625ac4b986f1127225d440e837d05a6240a0a9c5bb066e19542e783f90b4a1a24345887500121c745d4800506d60dbc1be89a313ae34fc36691f1078601fc48c88fb092600942198153070e0d048aa855c86fb1c2c365896b12e625b4201850b102a1d741e187cf0662240c21986be85a719542f483f909a60dac16983710a2e00140eb8aed1f3209ba1b8c5530ab244f4259436f889215a40a9855b0aba1b7c3be436b89a6181a19bc53d0d121b3c3458009044a1694085836b12fa268c4eb85191a7e26cc49a85b5225a1adc4108acb15a61cbc5d28d25066d0dae00485a50e1625ac8ad897312da10042da8a00866f1b3426643339efe0b0424c432ba2d6254213ac0f704e90c9e28a843e861f23243a8872b0c160c3c6264311868e326c4588d7c861b13ec614401188060042182c51b00090bd6201830f1b0503062e58ced0c5a070c06042f3900a098c66a838905cf145426984ae85972abc07c4293956a0a4c1658ff907de175215bc82112ba1f9c4af429d95b6057c6f4864114910a6e61986370526174456e86d310c6075c6334299949625c2149cab518660f4c7c4428588da15243ae4271938616d44c2424f8d9a093a136c4950e1a12820d1c1750345093e2da848e849b006c11d84a8846308c400d423988e6302210fc6cd091d084e4c885b513ad08262ce89d683cb13f427f89b283bb16d44c840dd872e03720dec97d047224620d9cb4712a106b600091e5075d069e0ae848b00c9068624382831f3a358c578419b8c0634f2098c4fb2239041e1d0813109a6138c21d840309ce1b243728f990d16041c2d28009092e1cbc3c48e7a82f716645e3410790d6185c34384e71f320ebc26984e30876100c25c819b034212b427681dd0ba205ec33a85f30a86041c3b98270834311f4192843b01ae42542368643033f1bb42f98730833717641804131826221ac30b83f9083612b434e84d309c610ec20186c900862dec3f2868719620c92098c69d09a6138c21d804308fa0644095c59f14ad02561d78043025604c423e80950972134c271843b0c86100c5af81918d0e0c9204ac68708fa0c942cf86c90c621a7402181730d1210ec1d28dcd1886158c23687e50a2a200c837809482e711f4192859f0d921a740218dcb0d120e92098c3af02560fd416b86cf0a7a193c36486310d3a00341fc84ad02620934307886505920c940ad8eb101c2168468984fb089211ec21d846d0802302c19b872f0e521f2442385130ea104c61d783f90d921a7402184d309c621ac21d81df0c2e100c33a86870b322f1c192412b8d9218c4095847d11520fe4435819103be185c2cc867482571b240b9885f01b612b4344843b02ba18c42d681910dc604c4307866707e20c9434586e70256102a0c8c689087605742698f390806092486f849682631564098855c82e71854273824c826313ec23f907b08d9043638682e081af010c23e832508760e947f9824a807f067c0d085e90051002633d867d021a00fc0d681bf0336189c0d380d70262199400480370b4e152433d867d021a078401f81ad013e) (ReplayFast.packedGroup 6 0x1c1c0c4c449002a267437b8465037208d44c5416d8e0e1bda07cc0f9015605b4344868b0e0e00243348449002627444ce892f0d9211944c58347064e100c408416d81561a24383865682b3042c3974115802a0a240ae84d3031a06247de862107da10f4297410f8892005411281350ad103e605587070d12195c4ce86f708ca22644c540ab8d0e02aa05fca05046e043c47d40ab8156056405f40ab97021c1c05f80ab0d120054009899d0d9203e415689d90d1624bc0b68237019e23d4087c15d2012126207cc99d0a7a1b3c345892f021e045420185151b1635f447a85b1131601fc35b882115962a245698ba5111203e44fe410f846e033c0d288f481f3043c26640bf817e275c4f285ff0b5e1a2c00480f8817f1c1c05f82ad0d12004c4ce89d113b21b243458009125e05b624087e6817f1c1c0558689002600544ce89d10d921a2c004892f017e100c28a8d7d0b62121205fc0bf13a104d60dc8234815702ac09a815987d2005209ac0ab0e0e04d208ac115133904d600a8edb12c104564978015017f1b2405f80130b622802085c403199102ae055868b00121c1c53e89d681f3222c35b40ab81561a2c0048689002a27944ce89d120ce24bc05fc6c90786244c8f8807900fe23d40ae869681571a2c00486890b621adc4108acb06aa004c344868b001216c435b88210e0e27948338e56802b1a1c00a401b9a7e151a00ac015003603e2037c5e504c5006e00a801b0d1202ac037815908ad01be00d8037002a1a2c03780bf026a20841468114817f00541658115003602ac345801500de21d401b837b079618dc1ba8ec70d9a0a4c34d810b0d6d02ae00d8689002a02ac22b816d06f502ae00d80370d9a006c01b868b002a02fc08a840300de02ac09ac135059502fe00a801b0d1202fc22b811508c20a640b6c2210db102fe00d80370d9a006c01b816d022a100c345801500de004c1bd8ab50c6e088414d90eb206e02fc13e869b1401045600a8689022905b600d80370d9a0054344801b0dca34fc345806f00260dec55a82a51ce224e43918942802b006c00a816d00361a2c43a8015092e002401b86890876100c192849f00861b340eb8449031e0ebc2f2826302562dec3a7878908fa1f943bd88071962349438d84ad18120ebc22486890876127c345887508da15a4749830f092a06f41fc821a83af006c01b80150d9a010c3458875092e0024344843b08060c9424f81d7075e17941318b7b0e9e1e243dd8807049a0bd438d872b054e07ea0ebc015031f006c1d583a0802b006c00a82c502bd005600a84490036302400a818f0d1244aa0dece2b0035063e224801b0d12214460486f11d76113c39089ac802b063c345801b10ea08c400980370d1206f428f8c8f22260054152862703ae3d3c1e982cf1c9e04dc0f784030e5e208435b8aa71a9d07be009893d1332266c2ce8fc3104e2b540e841d7803606f464782a52226147c0c7868b10ea08c400980370d1208846f482ad07b61adc4108c1b03a30db449e41bd831e1a2c00d88750462004c01b86e50d1234fc0de88511e9e1cbc15b41bd8462004c1568b78831f0a7400d4173862e1c620b6c2c50741059e2d9856482b30f2c1bd41538d9a2bda09ac7e703a1045674a8996822724f4230894282170294410401b80361732052c013081d01764108023943a103a00dc01b0742006c17080a500020ebc2c6810b00861a2421d80230caa1b3c7c7805d04ea11f43218167185d017632a802300360b840528113021611240838689087611b42b4844d08fa0fe42a9855d06de0564251886500ba0f7409a86e2822700040838043022a0e82052c10b003619543448023014a0e84021843b0d9e1a2c7c7840b022611b4226847d07f2173c38e8ba906de0012052c6550046054c34380a48217006c08583a082a7006c1d0410b80360b8432a810700861a2421d849f00461b3c3458f8f0816042c2c683af000204540a9827508fa167c0318c2f07ea059e198888282a710ec201868b08161b3c7c786c9020e010c236850b188611f40a986e304f23e6439787c90fe621045c786ef01360a9416d820f042a2e6c43f8599095a063c576415388da142c36486dd04c6210441c86ee822b0ebc3678f8f0d0e1a2421d817302620a3c1b5847d0dc60fdc0eb8c4308da14541998fe70ab1042e00d86550d16102c34386cf1f1e0b84364810700861a2421d8023014a044c2c0816d02161b8c7cc83510b320982089c4030af6079c23e819f07ea216403184ad09da16640a981130be5042e36e8687014a1a2c20586cf1f1e1b2408380430d1210ec236816d095a12fc08587c917fa0cc413085990b1e18e4180410b95962b4c125856508fa16640f883f90e3a01fc5d4800507ea1df491a40d59cda07ba00dc68700361a244d180230caa042c224844f08ca26cc4c880d512cd042e00d89670036275c08589df0b3a1a244d180130d16164c3f388211596306c32a89d70d12268c011817314b22642085c01b12ce1954011801b0d12268c0858c71123206f44eb80d10149042e22784651366079c4c840d18d9a034200dc687021604540b380230caa1a24345870b12d625cc4ba801b05220aa4224846501aa25a2154c59d08061b2c0098a00852316744b584030d96004c3788a0084eb11ec06ac56d07f20e9c00282c104ea)) (q (ReplayFast.packedGroup 6 0x111c6348f7f145200141e686708047353c18f80090d6e208438480091386008c4944063803a008400a80a901f6018c01cc157037d0086008801d0152050c2378021017617f401c82e1126a275c47d89df046e167477040398152050c00e8011004202ec4328617007205f4049801501ee1cec2bf40bb802a07842f48aed10be05dc36286e320ea070c65d4039802200e44fc86cb0022100c384892911de290411b91f080df16744a38d9511e500e60548011028600e2010c01d0152050c01082e1126a275c4c889a30a3223ec4ef8d4f201e3f7411b807f104212e406a40218022114400e80a9004201bc00a8247026a02ec3c78441087e2da425784b709be3ba2037c01d0022005407c878f0e76024a031c32508fa0e9404f83af0b3e45842b1402180220074054801500c6008409a8bf280c70c94205847d0876027c1fa83af0b3e018a010cb031a9e11bc00486b70f2e2082008c0a900421a240084021802a057407d825f08fe3ce46d8888c802302a400a800d003a050c321802100de24d44eb89a311f6277c6a78011046e01fc3f384d3104203565658ad31b7203520a1c265002901be03782e0804302a400a800d003a07840a18247037a04f401084d305ce12cc5b484470e7204d477482c70009008600a801d01522c0c00a8095001a14f420186cb1a9e190c3978b7b0f5620843f287bb0d6e00844e788f11256403c4c340218c9e060c0108a591241008632182f5049a08dc39588e7039200820a1c01d0152005400680951a9e190c1be80090d961adc4108b1f1605025604a8014802324d44c889a30a3223ec00889de827b055415c82fc803b1a240e880a90ba200540f0801d11320d1c576885f027a282c3398c9b07de001209ecb3119c2196a01cc40b05c210ec25083f50d9601d200ec0151606074401c8015015207842e880ab0012018400e80fb02860fec58c8d5d1e9e189c505813d182a0a940c0893513ae264418c894e83033d3c4ae84030e5e3cf4410802f17f1007600a81e10ba202ac030845103aa007449a89d71322253c3668318803b2a8c0c586cb001200742018319030100e600a80a903a2102c0eb80fb0071075e00a806105c202a436481e10ba202ac250843b08a20fd403a81d58ba22e64566878f069a196c1e2813283a3005405481e10ba22e64585800502aa024c0ddc0150512062621e82fa830309448f840ab848e06940148b4e81531a2c343801b0ac202ac00d8043064a02a403782e1081612540c08373034a11f42d883f51672018c0c441818156006c054806f05c21b240218325092a060423e85b1167237340c4c7e505ce200c1c48c4e830311ec44c83471afa0c44221851d078a2f4c178410f9db60e82055c01b0d120ebc054806f05c21b240218325092a0bcc415406f802a00dc03086871d6e323c11c83af064a010c0048497054a17ac21d806f02561e2423e81fd01361f82054c01b002a15ac73583a080eb100c21b401b8d16001e34380ab000e006c03a815f002a02ac00d800700ea0aec37a8dff164e043c43a8e8f008e1a244b080cf08de062200dc0150156001c59382bb0dea0f746998005027e1a844b080ab10ea043c0678015082e01840418188800f02ac43a810f019e19a400a8037000e105c00d89d11292244c4ec86cd015226b420283c30d12195a054cc8f22260a943138a3e803700540558007082e043c01b86e500260604344801b1a7e1b345bd90dd0fca113c05441818156001c00a8417191e08e428f911300362d2472784490301001e0558875021e033c01b800713a2244c4e381990d1226720ccc46101a1001e003868903dd06262de882115961c7c53d4007815621d408780cf002a00dc03080830312438434480070e3e274406889128313033c04185bd0cd2062436683e48313208456581990151043e00a80ab021e05345138f9e829b005459382bb0dea0f7408c8dff0c923a3c33f81d5201221f47e64119802a091c593806102f206ea087c0ab006e004c004810f02320ab436681d10d1226740c4814c83a302ac01b810f0012046415686cd0026271c344899d08c205362018a00823302ac08789490012005401b8013082e01841ad89c701060b7c4d684050d9a1cbc3ae8a4d10420cc405086b711ea16642d88025029a0462087c0ab0d12075c0f7801b08923024087401b815607bc1568009006e1b9400986b71042006c410801510ea00dc0098c8f0a3e0a9415a8b4903a23d3c58f41ef8e3e0ab405580370026250c4cb89c5143a100c39787f31a5d075e00480ab002a105c03080370e3e020c00989c3134e28742d786ba815702ac2b5418f846e367a0b6c6b5009d055e058816d02ae2e14174416d890627fa09acedb002904564ae895516e6254a07cc43f08822da41e284b681571a1c07c80ab08921a244d1846911f611944c881011232113c4d98015073624d44eb89e50bfe390c36681151e9d040609a801481f31a1c07c80150d1204040c7816d02ba09245f880b100561f8435a8fd91b363faa0b6c0ab0d1205b20c7c0ab002a3b6c89541018156112408781bd0202362c3214101837a0054123818f0aa6139c0808e150d6906f600a87391161063e00a824707da0fcc0c741b986d210420c7c6b5020103e607c8689031e1a2c38389d112922764489899d103a24ba0c7c0ab0d12) (ReplayFast.packedGroup 6 0x2c2c2cc840f1cdd001e3438689000e020c035803700220024005801505ae1b3c02e807513ae24d423c8d3f13461adc262809d90422b4c1b3407580160044003808300e9001e003806b006e004404e819d08de0c7c0898d3500161c244e1890d1252265c40e89c4813b01ac01b80110012002c00a82d70d9e02744eb8935123211e44d18d7110422b2c5698ba506cd0276005801100eb1c2402e406f987e005202ec0091386243449489971ae216dc02e406b800e0044004800b002a01d4041810b00d60d947a7801d1a660d6c55a8637057e01c41ec8ec30b322802035c06f00d501d60358007028601be008800900161c244eb89190332268a035c0110012002c4e1890d143a24a44cb8063880616dc40880d0804b16b429b401d9f262802008c1350125003e10886b50a4e3e02006c71d0b9e0d1c10c85f90a561e1c099400b802a004400585490b0214e420b811880171a1c0078011002a002c00e800d004a1a2c004806308da26cc1b28689082e3d3c69f807480c700940078015003a003400580110012018c202806b06ca1a2420b8f4f00de01d611280a480df0c9404f847d087604ac1d7406b80120b844eb824f1321018e007801d001600dc02f8966804b003c00a801d001a002c054905513be0b844eb89910b3a009400889b3080a003c05489df066a151c6f040258d1202aa00ec00b002a003c008801d0d16009423689b3134e26a449f8925006e0d943448f4f132601d418c88eb013a2602012c00f003a0094202801500220024031808300d60d947a7806f014a0d6c55a838f1f1102966a78a0080df003c00e8025002a01ac1b28f4f10ea1a2400880630106002420281e10bd22bb4594885f014a02ec0378d3306b63384002406f8e5e208403740bb938626644a285df11e101be35b87e700de266a052c015013b03ec0df406b8022018c041801d0012003c0058025080a00544eb89cd03ca1b3440a872f0f9e208492386b701f606fc0ee4063801e002c00a82e100ab0d941d04025803a002c00a800f03c200dc34581ff05c227344a78689126a268c4b3873b00d60d7c04e89de803b002c00a800f03c2004412380251366002c008800f002a0784123802505c2275c05489df0b3a00744e681e50a6a1a2c00780631e9e101405489df05c200540f089350e5e29343ae882101360cd435b8b85132208dc2f488fb01f61b12012c0150d060aec3f8877e803b003c0318a990017003c00880150dca0074012800b001a0154323868b0012024c344836308a6017c05d810b014a26a415489aa817700540f085d11732053c03586db157d029628580090c8e353c3de8b0480bf005414481310319015602a80148017003c345800b002a078400880930e76017c4d5806b013b18e438e808e80d7005414481bb087a1f1c002405f8d92007400a868901260d8c2008709004a003c3458929001200740088083002a1cbc8f8882114821adc07d825f00be09c2005c00b0d9600740088083004a002405d88210d120562005c57b003a004404180250dca0054007868b0d12002405d8821104e28f40498363001616642f4903b00d61b24052400b802a0a240f0820310ca1b6c00580f7165e027205dc7e71545017e00a81e10bd22bb40df885f00bd009600780630152257c318800f0022018c4ab8689003a003c0548011002a009400680ab0346353c031879b12a502ae00a81e1048e04f4006801109a61ce400283f10a2e171a054ca9100290096007802500c700541238289055e2c42012cbf3003b1b9400a800f002211b419286c90d1210ec2008025003a003434583a5081620545498d7f07ea01560ae810901b500760088055075e003c00a83a10d16007407d801907f50156008846d0876003c00a809f0dca15ec3188c43012a11f42f483a104061a2c07d801c804b1a2421d800f002a0c940f08183048e00941d784ed00aa1a2c0b282b91f060bda012c015048e00442368401001e1b2404f81e10af618c4621809508fa19942f48aed10be4334588400f8d0e006c00a810f0036003c156802505c21a2401cc01b092e00dc24a83af0c5213ba012c6890dca15ac00d801108da010c1928495001e0ebc314843b188611f403180110d160076205800900390086365832e801f006c00a8021001e0e82010c02100721a242eb801b00221994250846d002a10ec22b840104da0b8401b868b10ea12ec3668285249e1cbc40a8f0d06620fd43e487dd15260c2412f802524da074a01cc01b00421284192849508fa043401b81730ac1008600d8015021e008401c80638926040201cc01b002a105c170801108da16c402186c90d12008e192843b074a461a010c01b0d16002400a841705c2102c0088689003b1b2423683f5087601fc2008db48023004401180210b1a179400e814c8043008c0108011002a018406085a48047004400a81e10e5a050c2c685d106e602aa010c0210ad6004400a814d00c21792010c01100260c9433c8015003a01842d283730d12069434580430b6211f421d83f504ae102a00ec0150b1a3adc2f240118d161a1c3448011003a02a40a1801503c2008407d80390046273417089d71322268c18f8d4f00c602c475a8b851e9e02ec20190a480c70b840048ed50d6d008e00a8b0300220054054802101f600e4031801d00463ad45f940bb8f1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1344f5809d1522253402085b50d62263c05a8143003226c426788f9029302840104041800e165c263856f009a05242fe8b6d0d6e05344c7847111f201040fa414d800e013405a8019048a26c20a4c00703c217440a6409d800e24cc26385970ade013448b84b1013a118c2248133131e116423881588267173c1fc813302923d940da81af0ce6282c0aa88a0813b001c48b85fd0c0a05244c7809d0d6e1cd4224845902b323e44d8815d034e13dc0f481d923c5027616b809c82af001c5644151916210fa0a7c5531542155c1a683f702b60ca46d48424816b174424383f91a5a02d4188414d9c7a19d45058b1312c903160ae8b2b018905262e7813307f235547b240b594ee02d450541439a261384534413b82b6011a09ac24902ba122c7d28573060e0012099c5cf090e22a48be802714160d1464181d9000904c61fc85cf0cd504ae20b8bb28233002c5bd41138e262742087cc9f0c910436003813a821303ec068c5330741006634c80d10031003e007802902f2059415c8a2a820f001c2a8408f8c6e023a080c0070dc103f613280fb800e15ba07cc007098d03de0f08a69048e04f401f8175081a3082070c0d10da1035615786d114d207841238b4d07ce04f455f8c2081a3078412f81a8810309fc2658081183d03061f881f2817708844b240b184f201aa055c15d1f4a1262054c06f1041025642883a080eb002c2008fc1166e3c32037c00b0e5d019e31b85cf09260fe42a086730cd632240d785e680c7001c65640618a2a110202fc00712c901764ea86ff13ad015628a8d7c809b001c2484047850e062201cc0070291007637f893480370784123813d02c900462608010802b03f413b400f83c217445a8400d800e27ac4eb8f0f1231002e0b580078d161a1c0038013001e0fd4005800d000e00542c685e5008e14e2005c0070026003c1fa800d0016005400d841700c234cc2a4824905761dfc0a88066803700342b580070b4a004c00783f50b02002c00a8bf11a7200aa007c0070026158400380130816002c2568325001a19a40218b5a801b1a2c003801b003a0054009800d0a021a1c21d800f0649006e003858d028614e2007c015000e1cb400682490026006c2508679003a160417580b10976355c634800e803b001c00a8e370e590036367800700260fd47c780070026158400380130816002c25682330036128433c816110b200dc23e858d001a160200dc0070026102c00a872d001612b433c90550b1a160434481e7087600ac23e8bf107ea21640c840078d0e1a2c344800680231ae45c940078022006c192843b001619a400a8007003a0b8420b83130071007600d8495001612b46c687e51006001c3648c4f07120074200840305ce11b200ec00b1ba212b2008c011064a0074003805f07410076021843b08061b34026801d05c1013600584ad000e005420b8435075d007636684030086002c00a8007012a041c1d08289227e0b24432815b165604d40bd804c8023001c008805f01250046003800b002a004443a80cf00ba015448c89070286105c3668403003a242202ec00b002221d40678007002a26644eb86cd0806050c20b89a9003b113c00e4055802221d400580cf000e0054366806313460d940af4011802a001c00586e50d9601740fb80090022243c47e890708060c6448283f900de23740ae88a90926015486884e910d63cec43281df1792193410282fa802301740fb80090d960054003800b00222664201895d051202a40ae8b2b00ea26a4227801d00aa1a6c6e089868153001c00a828903ee24ac004800b04d223c4912846900fe007403583f10e3a18e44c3842f003e13ec28e89a901423512035c43d000a055417c405589260152008c05d03ee00243658015000e00440ae806b05122cac43a8075021616dc00a82d70d9e2f1c5bd86050ef60d9a03ac01502ba11fc06288b107e22f24217406b80d6017202ac01502ba22a41fc85cf01c221ac1648d54802307dc00486cb0dca0054003800b04d201ac1448aef244a018c474801107f201542248569074e22c4002842f142241d2035c1f700121b2c48e806312a9017636580070016005402e815d00d623fc208890704923ce4454869b1b822412035c06b128a04d44ae406b800e005402e815d001601ac1448b2b00ea033c5c1893d01a224f4224846509e607a41d3893a80eb005448d824915dd01ae02e86cb001601ac067891c80d7001c00a815d00d6112403a8063127a09247d28f391152155c4588224814b09240694075802a057448d89230492119479c88a912410176365800b0372017447e890719ae2372037c07f23e1017602e88e300ba257400581b918a201ae06889548023002c0dc86430021017602e813511c1017600581b9026a251449e846901a101566b8882115a62b2c2db801505ae1b3c54e8564802303443a0897e800f1a2c344868700aa115c003843b001612b41928011006e050c201825d0929004600382e1064a128421d805508be11f422b846f0816002c2568011092e15ac40e8d35075d015634380070876017401b8403006e001c192800b095a00543668dd100aa125202ec00705c215ac1d080070022125c21d840b064a002c256881d075e1b24021805d08da1994200875d02f61af202ec00708160c9400884970012005403782a5087a) (ReplayFast.packedGroup 6 0x25c0fc84ac81bb3e745c14097801a00041d780f300c211b40268325074203b41fa803f092e0284048847d0c8e06b40e787fb0dd61e44915409180c201342678d131b4203940ad85170642011421e8fce807f013407684cf03c20abc12382f701223e0c01f40918c0e05d4002827701ba025a030c04d0122013423984cf0a2a0154193814f00c1037e0a68ef70fe6037a079c00d01f603cc0c281070b06034429c40f3830a010c16e84a1029a00dc25e858308da10140b581190fae20bc0a98bb101e609e413981a283ef11b420281f59a7605ca0f7c10d0a9107a672e87391955008e61683f48017002c0114031801600c2003c0070401048600381208113001c04441e5800e13c20f1c0070d01065e003819680af001c02b414b800e052a06cc00701b107760058bc283af001c7bc41d5800e0eea0e9c00b078507460038c30839b001c37941cb800e2eda0e4c0071b09070e00391408237001c08d41c1800e1b5a0dec0070d8506ee003860c8373002c78641b5801619720d4c0070d65069600386ac8347001c355419d800e1aa20cdc0070d4d066600386a48323001c2e9418d800e424a0c5c00717dd06260039016830f001c2814185800e13d20c0c007096105f60058e5e82f7002c6e0417980162f8a0bbc0071bd505ce005874e82d7002c40a416580161d5a0b0c00b0eb9057e00584a682b3002c252415780161bba0a8c0071299053600384888267001c4bd412d800e24ca095c00711f1047e00389a08227001c4f14101800e2772063c0071395030600389ea8177001c4c740b5800e26c2052c0070541017600389d48033001c48b400d800e00344ea8113000e00344ea80190e2e25ca00cc00d00ba00644e7804d014a040405a8f9314f2136205ac00b000e00dc00989a9080a04043978821091e1adc4c386fd023e05740d39143057a1892052c26500bb001c006805c8123133c23980c70a2a155c2a98aa11b42056c1f88af306a60244212400d800e003427a8007014a21d400680190d56001c2a8803704ca015c14540a5800e00342b7407b800e442a006c007014a174c003800d014a01ec28f8dfb0d4d01ee00580b5014a0064006887500f6167401b80130e2626b420287e8816b0034052804d003201ec05a82390016001c2ce8037002626c4202848f0e5e263c41087e708ba23e40ae82d1091902d600389e3006e245c05a8405047226c205ac00b00263742052c019001a01ec2ce80a5016a002c166803700261c5c4a88221107a25b205ac157001902960068019014a0b3403d8265016a21444ab40b58016004c01b84050b3a2f1a052c007001a006443a807b014a29e44c780b50fce403c224813311f226c40ae8caf0a3e03042ad40b5800e00dc00980a9080a02ea052c007001a0b5c327801910ea01ec2ce86e50a7a245c052877110421f9c39388490e8602d405dc0bb136102d622c845d1a810296003891705ae02d403dc0070d4a001c36b817100f620840528a79195e26246a788f308e21ada052c00700162774166803700263e4c132883d135501ee003800b13ba00dc56586771222099453c89ab1312353c247400d801a00760038596801b001c2638019009a04ac00684cf0a2a031c6d08b69095d0036026812b0032029437f89df0b3a24d4166800d002605343f98821003a264480788fb01da259a00ec04d08e6109c49a82cd14d20384096862711f60c242be8cd10fca1fbc40187850e3628bc00e838b0f4a01ec395414d8b3a1faa0a1c4730e720542096c3f914d22f340b7412b8032029437f89df001a26cc09588210fce117422c88fb01c22642095c9df0b3a0b343f540ed81b6069c7ce40e5800e013424383f914d21b44070816f084a0f6c6f5809106ad029600384c70b2e00644ee8933001a013409687f3147a209c42287e7089204cc4d880a5000e133c28a8da1154204ac4c740a5800e201456589dd080e02944c7900f11f2036c0d38f9d12c90296003800b13d6424c4ee801306b229a436880ed20ea0f6c61085fd014a2f7c38d80e50bf504ce003845d08b223e4070898e825b001c00c89eb2126072c4ee40ed87f21b440b785fd0545031e2398326814b002c003850f0dde0a941558b4d129900761ac8338801b001c07680191f260134166801d0b2e131c37f87170e26246400686770fca1fbc51a8a5b14461cdc3c2882712ce04cc4d980c71d6a029447d87351321031e4ef894f07d63304317812d030a18cc0e640a5814a23ec0f880c7030d04ce005801308b211744c888fb115220f4267412ba01e23e2076c00713d61c2c00c8933000e27ac48b89dd1f26458c05acacb15a62a746584019800e00644ea86ff0e2e1c4c4eb897313a214cc4ae409d99020ca200cc0070032027427a85510a661aaa04ec019013a02d409585d1093502d604e871700320134095885112a202d4410885115ce010434d86b701da255c28f84f7113d02d64288acb0cee240204ec0070032055c20b85d28083121c0994019800e01342b78597098e006437f804103c202742da8991090e229204ec0410ba2004c04e89911df21adc224845908e226cc47d815d0fb6078c29081c0813b002c05a81431366133c6de819a8083246423c800d1062112451a8133104e264439a845912ce23ec4d981a709ee3e740624019800e131c2cb856f0026)) (q (ReplayFast.packedGroup 6 0x2ea40ec8b991f8a0fdc015861f02360a04134847f101201da012c0f900ca0ebc170840b029a031401080fb001e01ec236850b006a10ec260803b08fa1134351807f07ea018c012403b8876102c01d83f50ad2034a01dc5db07f222a48a1803b056604fc83a866b006609ca01dd1431152176c23682e10a16128c000852d0c3e00cc08b8263108200ec0ab4025804a12b203dc0fb00ca0ebc170840b018a0084007807b006a10ec04c83f50c86034e03f809d829a213c5f487ba8133098c3f9807b08fa018c94c84ac80cb03e4062802101f614f4007864f01a6277c49a80651366101404c81270f6a24642d5809d13220cd422c86b7104e207c6af87ad15fe253c2848c1901360b6409a88fa813b101406083f90bb61a344d184c1089e44b45b086b7061223ec40f827b22862bfc18640999366101406089df01ca26442d484590d6e2084413881f15121eb457f850918322dfc04d850d0132268c260829f095601e40ae806319fa24641248d5f129d02664ef89b313220cd429e864f013a026447d82d9123103964d9840501821a344d184c101ca12ac076c1190f750396060868d134613042ed83f91366450c03184a307b2246413d85ab061244b2032c0d3126a03044ef80c5004203ec007807b132216a407282b300ca03744d188fb09822d8a072c0d313be003c07d8021018a01ec4c885a9126a030434689a30982100c0708b61104223ec569815d040e2f44595409988ea07847ce80e509ca056c537809881cb11d430f804502d218ea04cc1e10bba001404c83f116363ac204ec48b01be03b40ae81a700563e7404e8b2b0c26077c0c9800481bb14840aa847f015e34642ab814707ee045c0f240658a42055423980650aae214c56140d381a6008400786ff020202ec346811f080615dc07040d381f6031401086ff001e01ec05a850b0d1a06a408f84030202034c602801881a711d4368806303c23e7430f815b05fe0bec12382a5031501ee04885db00f60374092802701a603947ce82ef23d5049603d847b0d1a176c1fc838505c60d0c0f2800503b204ea072d14302ba2cac45840dd80f611ec346847503c229a40f2815b179204ea048c15507f2024204cc61f0bba1b12048c52108f6156a03dc47b07f237542a9815b1162187c0ec87b6804303ec007802101220534170809900f60cea04cc3a10123003c01080fb005a03e403dc07b002b0acc00a407b8b8a282c03d815b012101ee2e28a0b00f6024630f866b0cda0fdc501407b89aa0a1c2b9809880c711d47ce80da805b025c4b3402181f200d4010843b075e0b8420580c501f6003c000802d095a018c236840100f611f42d681b480f710ec256806308da05341fc85db00a20fd401391650f121fcc8fc849700f616141c0407b86460372031c43b0122039423e83f50b5a39fc88c4021818a00d407d800f004224d407c80c11346277c01689190b56018c4d98d3f089e4722031c9a3012203944c888fb01c201fc4108ad32439008674180f900421bfc0804021806a008403181250dfe02ec03d8a8101c104d60ae824916aa3e940bf4125806a031400780fb005a008402885690dfe070c00c85ab01d302a435b4051a286057445485170a36048c38780048043031407d800f0122039401686ff0256006405d900f0b560082016c4750bba00b47ce84d50c3e0142072c51502ba346423f855707ee0fc40918f9d087a36b2062c0c512cd03862d484650d6d03161d080978dfe017a048c515223a024426a861e8123145488e87b703be048a03dc101017602d40c691da808f16ac2d48904806b1a34007402d83c211d47ce85070c3e056c2b980468047070c0374021904e28f403d400f81e6003404a8021001a03cc02685810b4a163400780e90741003e01085a501e616342c081e7001a0c94026800f006a0312010c00d01e60254011800d05c203cc192814d009a193c016857b01f200d40c18a91092e0e8404b80ed01ca11b41fa8405014207740b980210dd20aac403845b145e170c1c687510ff900d625680410b7211f2016c0230b32003417080f308160c940a6804d075e167c2d0847d095a03e453486d101c217f41fa8125092e0e840489075006a12e409a827f028611b4285840503ba059415587d5005a05620a1cf651f9e1e5421e413590762ec201ac1e107f2121c01a8553157e128a092c0f3001a01341d080d5890e0352074c47309ee067c2b685f3009e00145cc826a8047008c07c409d9eca05740d38f9d008a0e0c80e812480470034170801d00460274062846d080a0c9402181f481bf0abc0ae81a70492099a062c0f3001a102c192814d009a11cc27b83a1087a025c256804108fa037c02188310fde1e140f68279018a0fd4134801f05ee071c0b340df887a15b4505800503b2071204bc04d09ee10f42398a9101da025c22083c504ed025e2e881e11162025c59d409d801a0b8406f8324812f0fdc18e406182860abc0f48349234500d6076847303c217a455f843d04de068413b402381e600342058325029a0134267806108da025c07284ad008220c423e802b0fca1fbc51187370f0a0e843038023092e07c403c809d07ea028401a409d891605740d380e9013a1092011c4cf026a008a072c00d01e6013426781e10ba20e843038a0b0ce60fc421e820c812f00340218325075e) (ReplayFast.packedGroup 6 0xbe40ed814b191200ca01ac003003a003c010819a8067043c0524021856a323a00dc68d0cad003e0c2800380060024007857b00360084205849f0b3612fc1178a0b095a13b41fa8a2b05860e82010c00300360024056800e8037008400780030012006c208803306d21c4420540338006002400780210036085c03b815d009a3e94020848b034e00ac0788307011a282c002804507e2077c6d3855d0066465a010c10700060024010810d01f50086007800300122a440678874801f000c004800f10ea015c010823107410086010800f000640540044021820e000c004800f00ae0e84007800300120aec02b8875042e08dc06781e11f9a062408d802111de1c54095402183c21d1c59381b1107e01c2007c0030012085c07d8035081600841fa8233045e12b424f81e1001e11d42ee82e50c3e046c0ad86b519ce0bfa007c0fb006a102c001802107ea08bc24f8233095a003c23683af05c20024192803908fa191c2cf8537007e1b0201cc04d0816000c1fa822f093e08cc25680090bd20354360402181f2003c01a846d0006085c00480fb0072008401d802b008e10ec20083af082211f42d682e1000206d2023c15d1f4a122c0d3830701e2001404683f11792187c886403b806a0e8407d80390d1a00d4007858d0076014201cc0fb006a000c004804d01be0e8201ac03901f6000c11b80cf0462008447d8003046e033c1188047004307840018009195e036c0ae86b519ce0fc42ee804d09162f242ae80330ce1003e2c680fb004203e420580030012085c05583f5046612b40f0813d006a177423a800f0d1a00a4321843b254e17d403f88b1000a011404e83f102463ac201ac40b0006085c00480ab07ea08cc01a84ac804300e4001821701f6008400480ab046e02fc023c6ff0255003e1fc847b0da2003c07b857502dd00d602680610d81008611881e2801f0cfc1a186b52345000e001800f002607bc001800f0026025402c400f8006003c0108095020d00c631b811107f2088c2a0895a8043000c007802101b100960768b888043000c0108851001e215a010c00f020d004601b80690169003e001800f004a004404a80d1006e11b4202855f02ca1f540cb838b0d1a00c2008c0250042000c0248011016a054401a8417020100d601b84050a8e1e2401a80bb14f2019400c91f9025500d62d4821e802301240018b53009200940018875006e00d4031804700a626ac4cd801111e5014e2b4810b00da3014029816b120e01fc54984c1172101b66028908808f00dc0238171133624440368091131101b60ae83f9092622a42648033036e0bea023c03702160194112804716f101960ae83f9092622a48a184c90066148c64481f320d9018e01a8049000600dc53c885100c501260128021000621d401b800f010600d40858049016a047c0a880c7097613f46fa812b00ca0404299805e80cb02d427e8151180a05840be801903ae0a942ee81e104be06fc03687f70235012600180490a66068a024c003006e009401a80210092067408580830e2a30144864049801e000c01b806503460d8c2608715034a0124116406583460ad42ee81e104be06c40d580c880c7254c4aa8d7902f5016600182210345008600190150041014e4798c0511b9009613280028043015c0d1400381f203ec01085810b1a003c2d280cd0a421714009800302aa0ae45a180530741008607c807b0042016401a810b004a003c03280c105c224d44d989a3129e113c260806302c623ec255899101420cf45b087c508621d941b0818e80c701940108059006a042c4d182e11366031400780250b8a03ec031891900de13ec8a18091132101be48c80c105c2113c260806f0f9220845ff8fbb066226441fc827b061206e2032c07b006a0164010808100ca053420583f5087611b45cb849680cb15a403286ff0dd602d408f812b02a22bf43e48ad303a10206062807b0042016401a810b004a15ec07d800f0abe018c042814d081610ec2368497013e12b42858097089a020403787c9171e028c260816503721f541858a8b02bd025e236850b0186193c0378771029a13040b287d5106a04145d8827f0e9a1d24400873f0b823502042c00f0b8a1bfc05a81a9023e006404280bb012316fc0bd40858a160fe424988a9097201d203dc0f9006a016400780250b8a008407d801b00ee01ec15c808508a60314048885b03ca356c1db8194812305546d88651027e414a042c00f01f6009402c803500ee01ec15c801b004e0fe405380ff018901ee2e28a0b1faa3d0c72a8453000a0d2c1ec8fcb0aa6156c335811d0c3d01de00d815d04923e9403b805b05d901de2e28a0b000a39541f8834b0cd6416c30f808519f901a620280a880cb1bfc05a812b09b6054202cc0f9001e00942e28b0b004203ec346806500b20554048852100d201dc21d83f50c86053420584c100fe0e84427843d0f6a1efc5a1883500a6010c13480b1176101de00780fb00420094346806500d2024403b80c1126a268c4c884c1080623ec5b089670b7e1ed448c40779d06003c03285210122055402c868d0b8a2c2c04b843d0f6a03745a1839f00a609a403582871f3a0fdc1d880770c3e0f8a03bc6ff0176047c00c812b080616fc5b040538172014a034c0590b8a01a2032c5c51616282c00280cd0432107c6b08ebd0b22))) (q (q (ReplayFast.packedGroup 6 0xab4002800f14f20092007c0110dfe003c0064011801a01742ce8100801b006c010802f0256002408f8469000a004402b80510d6e004c006401181f200740178011004204ac004811f08d2017407d80230806015400c806303a501560048068804700bc010812b0012047c234805d00ee014435b88211596008c02a81d48047004c011401180ee00bc08080c1031a002408f805d0042004c0288a21002101de002804900ed01ee38480c680d72144299810680d3001402480210ba201a401c81e102ee01cc912806b00ca18e43fb407797060012017c021005e001403b805719d21c5c03d8191120625cc472822112da1174787407b80de01de0178053801201dc01086ff1232275c0298f0e80ef1bfc0108a19134500be017806f032200bc037800500e32144083406f805a0012017c0f9000a00241b1804900420b3437f801d0006275c47d82af08d22c745124021804200bc0c84003885a000a036c259000501a618d800280cf191400140658b92000a02dc587000501667d58002809f1d64001404b847e000a024c2830005011614a80028073094c001403384aa000a017c02f000a21440108106805f03e4010c0030d1e0014010801d005b0f1c001402180060014010802d020600bc019805a805f000c002802d0206008407d824300b100860018691005a008402e8181023e00e405d802f10422b2c0ea4039800600e400240218006001401681030d220954141804900561a6c01086b710422a2407d815d04b62cac17c82b3040e013c37f80448043000c002869105060c7c112815d00422cac05782068093000c002802d0073040c0438033848603ea016c003000a095414183d501f6009600181e105062ab415a8378800b00cc0168005004a04cc11d812a8067001442b402d80061a3c0128005065600940168005036500b60028191000600cc30d8691007200b400983751a9e012402e811f017602d408081c9066a3b646f04049800a00b401b82cd03821c5c4b9896d12d6072c78d896880730014016803301120642019c107000b00b40028025006633a40318049202a00e2024c025000a00cc0318715009100e6389806480670094002802d03461dbc3494005800a012c0cd802d0066068a002c003005a001414b819a800b00b40028039030900165138c69000a0aec31e86f480cb23d411e8912802f000c0f085d1002e1a4465783d51f560fdc3fb91eb141605142e3405b803208a40a8405182a208ac095403d8006010402d82b90e66290c0598315068200f2023c00302da18e41a7851d00a2011c05b8fe11485018e00c823d0255013e001869103b2077c02f8123009e480c2e340618006038c0ae8fa500be156426881231f56077c12d405f8a2e0c1202cc6ff1121014e48c823d11f50136001847f02ba32bc1ea804d028a0b547d583f7156636c2026c0030e960f52025c02511c608ac49b4049921a08f44774025804a017a01ac12900961db4211402580360092018c0490099009642b8031001200942d88034804b002489d8031004a014c34d8035859a00c4342803480a7105c0474051800608fc1088aa9088e0ae4546404f8006095412d815d03b2077c2b982f9000a050428d80e70b8e022c880404d800608fc07185c70a36145c62d40498006145411f80e30ab205545058047009e290c1c98f44808f3bd41054045934614643ba89b28063066c00180250b9e068c1fc8045008e18dc08880310a820c4409886730482019c644895b035e17bc167813710ce1942023c0f9008b068c0128417227501062e78a0b0e4a320c0bb81d903be011400283b91d5500fe0aa851b0ca100ee0018a6909c21d62012c05f0e26009201cc00302ba095415d839116d500964b0805f00061a3c01240358d6e20845658114804b215c4af80251f2600b46a78a790b3a1c544e1402592be002401681a3004a1adc132856900ca0892019c00303c2094c0ae8caf07fe0f52012c2cd10422b2c2b2895c8043000c0ae825508fe03ba00dc68f0005004600187e701c211a405d80870255003e10489de80131a44001c00300120642006cbed006d0026007800d0011003e008801b082e003a00dc01b0bca0036006810d0021006e00683af002200dc001849508160534019800f004211b4202801b00ae125c44a81790fe612b410e847d00721a3401284c10875009621d846d004a0fd2010c00d00420e82019c00d002200dc0018495029a03cc19282ad0c120e8401081f680370e84006c011001e105c006401180060072006c00300360404089801d006e00d405a8405001a0064008817902a1004600d800d003204b40678003003a00dc01a80b5080a003c0808bb502561174602400d8006007401b801b006a02d420281130202168c00980110012003434681a901d1004600d8035016a000c00e81130202168c096800f0026091c008803302ba04ac11b88a68037003c00d8003039a1c4c47a8237001a007401b8013033600844d684050d1a267426080248037000c389801d006e06640e6800f002600d44d684050036033c4898bb51292151c00185ab0e2626b4009878c8037000c00e80370e2600d44d68405001e05740cc825f00660024006801b0072205c4c586b7104e207c51e8aff03362dfc15a84fb0f32476a01cc25f0d1a0482019c003003a0aec02b8b6b2012) (ReplayFast.packedGroup 5 0x2421d800b00021124033844d0066057423e8dd50b9e450c00388670e4a051417c80490741005e00281090001004e0068005064a004c004843b0016130400080fd066e0e946bb87c1146a003c23e87bf106a2ec413c8015027212b200ac0010ba200e40f083d5009e00a40aa806d141619ca009c005001a003c00880090876002c260840300021124033803300260cdc132815d074a005403c84190f7e20d45d88279232e0be41ea81d9005647bc103401582ba000419b803301e203ac0158207195e0ac40264013800a002421d87a9000100460028011020e025407c4011800a00040088e3705c1004600680050012003c21d800b0982004423e83a500960c940008187008e11b4548844d095a35dc2dc8c4a8023003402580010ef238dc07d803d0d32009a007c0050375002e01b80f9000a003401b8325001200442d2800f002611b400b801508fa00a400c800b0959006600480010ba200e40f0806d00b619cc091803f141500560068005002e003c0008019004e010400a83a08033003c00080170026002401d8a690da201145058867007d005e0068005002611b40078037002216941928009000200cc00b84ad003211f4005c5b9059a002a00cc03307f2450c4548ab300bd004e002800f0a7a00dc00885a5092e0b5c19280090876000419b851508fa0e9400983f500ce006425682270b72007c021824b0fca1fb451187630f5e03d468f833107820d74223809b019601f401a401980020cdc00980290a2a174401c81e100da016c33a86730246282c0aa8eee80271454019815d08fe34642ab83f7024601640ef91968023003400280090002012c007804700c211b454884ad004e00f406b84b90061003e01b80fa800300140008095020e0004001c02d0125000600d80f9000a0c9400780fb012600041708005001a0ebc008832480030034002804905c216341d780db0006010c00083f5054a0abc21e8497001210ec260840300260e9c236850b03d6055a009c005087611f43218b5e801f001400683af064a0b8407d80090126003c008d2970959003e00280010086012421d8325075e078402780db000648940ad843d00be003c2368c4308fa17a45978073095e1344032400f800a00341d78325074e11f41d2859f22e100360a68005801a0044002801b03790016002800f00e203e4007c01b00220014007853301820124006818100ba16d405d803b00f5004600d8011001e0034002866900d6014c008c013002201bc0c84013803a004600d800f000a01ac07c800d00221bfc1094011800a003c024803b01f5003e00d800d0022003c38b812f0381003e0068d4f1f26)) (q (ReplayFast.packedGroup 2 0x10ec00584c108060c94285801908fa0e946bb87bb0f7e2bfc41a80bd1a522ec41fa809b04f200cc0ae801519fa12b403c8cd280330014005801308da001c0088549092e00640a483f480330034002801707f200042e7800b002611b4285800700221524004843b0982124c03a4007801a001400b801308da) (ReplayFast.packedGroup 1 0x40c88003003a000600d8005000e025400080f8800f041c000c0050002005c0038b5305c1001e0068005000e005c00880130a9211b400784970012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464787 : (runProg 6 (evenMask 217) (s2464787,get4 s2464787 0) p2464787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h64 h122
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464787 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1347 u19 19),(R u57 Z2067 57),(R u53 Z2755 53)⟩,⟨⟨Z440,Z3954,Z440,Z440⟩,(R (R Z1505 u22 22) u29 29),Z2257,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R Z627 u69 69),(R Z4034 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u65 Z1670 65),Z2388,(R u64 Z3266 64)⟩,⟨⟨(R Z950 u81 81),Z4103,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1848,(R (R Z2618 u19 19) u49 49),Z3568⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3859,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1380,Z2161,(R Z2802 u117 117)⟩,⟨⟨Z484,Z3983,Z484,Z484⟩,Z1532,Z2275,(R u57 Z3012 57)⟩,⟨⟨(R u70 Z677 70),Z4051,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1730,Z2415,(R u64 Z3282 64)⟩,⟨⟨Z999,Z4121,Z999,Z999⟩,(R u6 Z1912 6),Z2651,Z3635⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3882,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1403,(R (R Z2219 u105 105) u123 123),Z2849⟩,⟨⟨Z526,Z3999,Z526,Z526⟩,Z1571,Z2335,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u71 Z729 71),Z4068,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1775,Z2462,Z3355⟩,⟨⟨(R u71 Z1155 71),Z4139,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1965 7),Z2668,Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3920,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1419,Z2235,Z2895⟩,⟨⟨Z570,Z4017,Z570,Z570⟩,(R u64 Z1607 64),Z2366,Z3204⟩,⟨⟨Z787,(R Z4086 u29 29),Z787,Z787⟩,Z1809,Z2553,Z3436⟩,⟨⟨Z1207,Z4162,Z1207,Z1207⟩,Z2011,Z2688,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1356,Z2118,Z2764⟩,⟨⟨Z451,Z3962,Z451,Z451⟩,Z1511,Z2261,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u6 Z638 6),Z4038,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1693,Z2393,(R u64 Z3270 64)⟩,⟨⟨(R Z976 u19 19),Z4107,(R Z976 u19 19),(R Z976 u19 19)⟩,Z1852,Z2627,Z3574⟩⟩,⟨⟨⟨Z189,Z3863,Z189,Z189⟩,Z1384,Z2179,(R u53 Z2807 53)⟩,⟨⟨Z503,(R Z3987 u29 29),Z503,Z503⟩,Z1541,Z2306,Z3052⟩,⟨⟨(R u7 Z694 7),Z4055,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1742,Z2420,(R u64 Z3290 64)⟩,⟨⟨Z1003,Z4125,Z1003,Z1003⟩,(R u70 Z1935 70),Z2655,Z3652⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3891,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1407,Z2223,(R Z2855 u117 117)⟩,⟨⟨Z550,Z4003,Z550,Z550⟩,Z1576,Z2342,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z739,Z4073,Z739,Z739⟩,Z1783,Z2470,Z3375⟩,⟨⟨Z1181,Z4144,Z1181,Z1181⟩,(R u7 Z1978 7),Z2676,Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3928,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1425,Z2239,Z2904⟩,⟨⟨Z575,Z4021,Z575,Z575⟩,Z1618,Z2371,(R u64 Z3220 64)⟩,⟨⟨Z884,Z4090,Z884,Z884⟩,Z1824,(R (R (R Z2565 u18 18) u49 49) u58 58),Z3446⟩,⟨⟨Z1269,Z4166,Z1269,Z1269⟩,Z2035,Z2692,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3833,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1372 u89 89) u123 123),Z2132,Z2791⟩,⟨⟨Z468,Z3972,Z468,Z468⟩,Z1516,Z2266,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u70 Z661 70),Z4042,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1715 u2 2) u33 33),Z2399,(R u64 Z3274 64)⟩,⟨⟨Z984,Z4112,Z984,Z984⟩,Z1879,(R (R Z2642 u113 113) u123 123),Z3579⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3874,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1388,Z2194,(R u53 Z2817 53)⟩,⟨⟨Z510,Z3991,Z510,Z510⟩,Z1562,(R Z2324 u105 105),(R u64 Z3069 64)⟩,⟨⟨(R u7 Z706 7),Z4060,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1746,Z2425,Z3333⟩,⟨⟨(R u70 Z1100 70),Z4130,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1944 70),Z2659,Z3661⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3904,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1411,Z2227,(R u64 Z2868 64)⟩,⟨⟨Z554,Z4009,Z554,Z554⟩,Z1584,Z2357,(R u64 Z3160 64)⟩,⟨⟨Z771,(R Z4077 u29 29),Z771,Z771⟩,Z1794,Z2479,Z3382⟩,⟨⟨Z1191,Z4149,Z1191,Z1191⟩,(R u71 Z1994 71),Z2680,Z3724⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3938,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1477 u89 89) u125 125),Z2243,(R Z2909 u128 128)⟩,⟨⟨Z579,Z4025,Z579,Z579⟩,Z1625,Z2377,Z3257⟩,⟨⟨(R Z895 u81 81),Z4094,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1831,(R u122 Z2582 122),Z3509⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2045,Z2696,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3840,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1376,(R Z2142 u58 58),Z2796⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,Z1520,Z2270,(R u57 Z3002 57)⟩,⟨⟨(R u70 Z670 70),Z4047,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1722,Z2411,(R u64 Z3278 64)⟩,⟨⟨Z994,Z4116,Z994,Z994⟩,(R (R Z1901 u69 69) u117 117),Z2647,Z3610⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3878,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1393,Z2203,Z2838⟩,⟨⟨Z519,Z3995,Z519,Z519⟩,Z1566,Z2329,(R u122 Z3092 122)⟩,⟨⟨(R u71 Z721 71),Z4064,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1768 u3 3) u33 33),Z2433,Z3341⟩,⟨⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1950 70),Z2663,Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3912 u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1415,Z2231,Z2888⟩,⟨⟨Z561,Z4013,Z561,Z561⟩,Z1589,Z2361,(R Z3183 u58 58)⟩,⟨⟨Z778,(R Z4081 u29 29),Z778,Z778⟩,Z1799,(R Z2485 u128 128),Z3390⟩,⟨⟨Z1198,Z4154,Z1198,Z1198⟩,(R u71 Z2002 71),Z2684,Z3749⟩⟩,⟨⟨⟨Z421,Z3946,Z421,Z421⟩,Z1481,Z2253,(R u57 Z2921 57)⟩,⟨⟨Z618,Z4030,Z618,Z618⟩,(R Z1636 u128 128),Z2381,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z933,Z4099,Z933,Z933⟩,Z1841,(R Z2590 u113 113),Z3551⟩,⟨Z1328,Z2054,(R u53 (R u21 Z2710 21) 53),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3801,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1348 u19 19) u25 25),(R u57 Z2070 57),(R u53 Z2758 53)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3956,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1508,Z2258,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z628 u69 69),Z4035,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1673 65),Z2389,(R u64 Z3267 64)⟩,⟨⟨Z951,Z4104,Z951,Z951⟩,Z1849,(R Z2619 u19 19),Z3569⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3860,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,Z1381,(R u122 Z2162 122),(R Z2803 u117 117)⟩,⟨⟨Z493,Z3984,Z493,Z493⟩,Z1533,Z2276,(R u57 Z3013 57)⟩,⟨⟨(R u70 Z679 70),Z4052,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1731,Z2416,(R u64 Z3283 64)⟩,⟨⟨Z1000,Z4122,Z1000,Z1000⟩,(R u6 Z1918 6),Z2652,Z3641⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3883,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1404,(R (R Z2220 u105 105) u123 123),Z2850⟩,⟨⟨Z527,Z4000,Z527,Z527⟩,Z1572,Z2336,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z730 71),Z4069,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1777,Z2463,Z3357⟩,⟨⟨(R u71 Z1156 71),Z4140,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1971 7),Z2672,Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3922,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1420,Z2236,Z2897⟩,⟨⟨Z571,(R Z4018 u29 29),Z571,Z571⟩,Z1614,Z2367,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z789,(R Z4087 u29 29),Z789,Z789⟩,Z1810,(R (R Z2562 u49 49) u58 58),Z3437⟩,⟨⟨Z1210,Z4163,Z1210,Z1210⟩,Z2028,Z2689,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3826,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1365,Z2119,Z2765⟩,⟨⟨Z459,Z3964,Z459,Z459⟩,Z1512,Z2262,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u6 Z650 6),Z4039,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1704,Z2394,(R u64 Z3271 64)⟩,⟨⟨(R Z977 u18 18),Z4109,(R Z977 u18 18),(R Z977 u18 18)⟩,(R u53 Z1860 53),Z2630,Z3575⟩⟩,⟨⟨⟨Z190,Z3864,Z190,Z190⟩,Z1385,Z2185,(R u53 Z2808 53)⟩,⟨⟨Z504,(R Z3988 u29 29),Z504,Z504⟩,Z1553,Z2311,(R u64 Z3057 64)⟩,⟨⟨(R u7 Z700 7),Z4056,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1743,Z2421,Z3320⟩,⟨⟨(R u70 Z1095 70),Z4126,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1938 70),Z2656,Z3653⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3898,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1408,Z2224,(R Z2856 u117 117)⟩,⟨⟨Z551,Z4004,Z551,Z551⟩,Z1578,Z2348,(R u57 Z3117 57)⟩,⟨⟨Z758,Z4074,Z758,Z758⟩,Z1784,Z2472,Z3376⟩,⟨⟨(R (R Z1184 u22 22) u23 23),Z4145,(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R u71 Z1988 71),Z2677,Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3932,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1427,Z2240,(R Z2906 u128 128)⟩,⟨⟨Z576,Z4022,Z576,Z576⟩,Z1619,Z2372,(R u64 Z3221 64)⟩,⟨⟨Z886,Z4091,Z886,Z886⟩,Z1825,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3470⟩,⟨⟨(R (R Z1290 u18 18) u25 25),Z4167,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,Z2038,Z2693,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3835,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1373 u123 123),(R Z2138 u58 58),Z2792⟩,⟨⟨Z469,Z3974,Z469,Z469⟩,Z1517,Z2267,(R u122 Z2998 122)⟩,⟨⟨(R u70 Z664 70),Z4044,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1716 u2 2) u33 33),Z2401,(R u64 Z3275 64)⟩,⟨⟨Z986,Z4113,Z986,Z986⟩,Z1880,(R Z2643 u113 113),Z3598⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3875,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1389,Z2195,(R u53 Z2818 53)⟩,⟨⟨Z512,Z3992,Z512,Z512⟩,Z1563,(R (R Z2325 u105 105) u125 125),(R u64 Z3070 64)⟩,⟨⟨(R u71 Z714 71),Z4061,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1751,Z2427,Z3335⟩,⟨⟨(R u70 Z1102 70),Z4131,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1946 70),Z2660,Z3670⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3906,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1412,Z2228,(R u64 Z2876 64)⟩,⟨⟨Z555,Z4010,Z555,Z555⟩,Z1585,Z2358,(R u64 Z3172 64)⟩,⟨⟨Z772,(R Z4078 u29 29),Z772,Z772⟩,Z1795,(R Z2482 u128 128),Z3384⟩,⟨⟨Z1193,Z4150,Z1193,Z1193⟩,(R u71 Z1997 71),Z2681,Z3733⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3941,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1478 u85 85) u125 125),Z2250,(R Z2910 u128 128)⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,Z1627,Z2378,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z896 u81 81),Z4095,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1833,Z2583,Z3512⟩,⟨Z1312,Z2048,Z2697,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1377,(R Z2143 u58 58),Z2797⟩,⟨⟨Z474,Z3980,Z474,Z474⟩,Z1522,Z2271,(R u57 Z3003 57)⟩,⟨⟨(R u70 Z673 70),Z4048,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1724,Z2412,(R u64 Z3279 64)⟩,⟨⟨Z995,Z4117,Z995,Z995⟩,(R (R Z1902 u69 69) u117 117),Z2648,Z3613⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3879,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1394,Z2205,Z2839⟩,⟨⟨Z521,Z3996,Z521,Z521⟩,Z1567,Z2330,(R u122 Z3093 122)⟩,⟨⟨(R u71 Z723 71),Z4065,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1769 u3 3) u33 33),Z2434,Z3351⟩,⟨⟨(R u71 Z1144 71),Z4136,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1951 70),Z2664,Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3914,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1416,Z2232,Z2889⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,(R u64 Z1594 64),Z2362,(R u122 Z3201 122)⟩,⟨⟨Z781,(R Z4082 u29 29),Z781,Z781⟩,Z1800,(R Z2486 u128 128),Z3417⟩,⟨⟨Z1200,Z4155,Z1200,Z1200⟩,(R u71 Z2003 71),Z2685,Z3756⟩⟩,⟨⟨⟨Z433,Z3948,Z433,Z433⟩,Z1493,Z2254,(R u57 Z2924 57)⟩,⟨⟨Z619,Z4031,Z619,Z619⟩,(R Z1637 u128 128),Z2382,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z942,Z4100,Z942,Z942⟩,Z1842,Z2594,Z3563⟩,⟨(R (R Z1344 u19 19) u25 25),Z2059,(R u53 (R Z2721 u49 49) 53),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3803,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1353,(R u57 Z2076 57),(R u53 Z2759 53)⟩,⟨⟨Z448,Z3958,Z448,Z448⟩,Z1509,Z2259,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R Z630 u69 69),Z4036,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u65 Z1679 65),Z2390,(R u64 Z3268 64)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4105,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,Z1850,(R (R Z2620 u19 19) u49 49),Z3570⟩⟩,⟨⟨⟨Z187,Z3861,Z187,Z187⟩,Z1382,(R Z2165 u105 105),(R Z2804 u117 117)⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z3985,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1534,Z2297,(R u57 Z3014 57)⟩,⟨⟨Z682,Z4053,Z682,Z682⟩,Z1733,Z2418,(R u64 Z3284 64)⟩,⟨⟨Z1001,Z4123,Z1001,Z1001⟩,(R u6 Z1923 6),Z2653,Z3644⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3884,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1405,(R Z2221 u123 123),(R Z2853 u117 117)⟩,⟨⟨Z529,Z4001,Z529,Z529⟩,Z1573,Z2340,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u71 Z732 71),Z4070,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1778,Z2465,Z3372⟩,⟨⟨(R Z1158 u85 85),Z4141,(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R u7 Z1976 7),Z2674,Z3715⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3924,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1421,Z2237,Z2898⟩,⟨⟨Z572,Z4019,Z572,Z572⟩,Z1615,Z2368,Z3211⟩,⟨⟨Z790,(R Z4088 u29 29),Z790,Z790⟩,Z1820,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3439⟩,⟨⟨Z1212,Z4164,Z1212,Z1212⟩,Z2033,Z2690,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1370 u89 89) u123 123),Z2121,Z2770⟩,⟨⟨Z460,Z3966,Z460,Z460⟩,Z1513,Z2264,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u6 Z651 6),Z4040,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1707,Z2395,(R u64 Z3272 64)⟩,⟨⟨Z978,Z4110,Z978,Z978⟩,(R u53 Z1866 53),Z2639,Z3577⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3866,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1386,Z2191,Z2811⟩,⟨⟨Z506,Z3989,Z506,Z506⟩,(R (R Z1558 u23 23) u29 29),Z2317,(R u64 Z3058 64)⟩,⟨⟨(R u7 Z703 7),Z4057,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1744,Z2422,Z3328⟩,⟨⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1940 70),Z2657,Z3656⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1409,Z2225,(R Z2858 u117 117)⟩,⟨⟨Z552,Z4007,Z552,Z552⟩,Z1579,Z2353,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z760,Z4075,Z760,Z760⟩,Z1786,Z2474,Z3378⟩,⟨⟨(R (R Z1187 u22 22) u23 23),Z4146,(R (R Z1187 u22 22) u23 23),(R (R Z1187 u22 22) u23 23)⟩,(R u71 Z1991 71),Z2678,Z3721⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3934,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1457,Z2241,(R Z2907 u128 128)⟩,⟨⟨Z577,Z4023,Z577,Z577⟩,Z1621,Z2374,Z3231⟩,⟨⟨(R Z892 u81 81),Z4092,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1828,(R u122 Z2578 122),Z3472⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2042,Z2694,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1374 u89 89) u123 123),(R Z2140 u58 58),Z2793⟩,⟨⟨Z471,Z3976,Z471,Z471⟩,Z1518,Z2268,(R u57 Z3000 57)⟩,⟨⟨(R u70 Z667 70),Z4045,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1720,Z2409,(R u64 Z3276 64)⟩,⟨⟨Z990,Z4114,Z990,Z990⟩,Z1883,(R (R Z2644 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3876,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1390,Z2196,(R u53 Z2820 53)⟩,⟨⟨Z513,Z3993,Z513,Z513⟩,Z1564,(R (R Z2327 u105 105) u125 125),(R u64 Z3071 64)⟩,⟨⟨(R u71 Z717 71),Z4062,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1754,Z2430,Z3337⟩,⟨⟨(R u70 Z1103 70),Z4132,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1947 70),Z2661,Z3689⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3908,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1413,Z2229,Z2882⟩,⟨⟨Z559,Z4011,Z559,Z559⟩,Z1586,Z2359,(R u64 Z3173 64)⟩,⟨⟨Z775,(R Z4079 u29 29),Z775,Z775⟩,Z1797,Z2483,Z3385⟩,⟨⟨Z1194,Z4151,Z1194,Z1194⟩,(R u71 Z1999 71),Z2682,Z3737⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3942,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2251,(R Z2911 u128 128)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z4028,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1634,Z2379,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z929,Z4096,Z929,Z929⟩,Z1837,Z2586,Z3515⟩,⟨(R Z1316 u89 89),Z2049,Z2699,Z3787⟩⟩⟩,⟨⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z1378,(R u122 Z2155 122),(R Z2800 u117 117)⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,Z1523,Z2272,(R u57 Z3010 57)⟩,⟨⟨(R u70 Z674 70),(R Z4049 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1725,Z2413,(R u64 Z3280 64)⟩,⟨⟨Z996,Z4119,Z996,Z996⟩,(R (R Z1903 u69 69) u117 117),Z2649,Z3620⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3880,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1395,Z2214,Z2840⟩,⟨⟨Z522,Z3997,Z522,Z522⟩,Z1569,Z2332,(R u122 Z3094 122)⟩,⟨⟨(R u71 Z726 71),Z4066,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1773,Z2435,Z3352⟩,⟨⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1952,Z2665,Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3916,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1417,Z2233,Z2891⟩,⟨⟨Z566,Z4015,Z566,Z566⟩,Z1595,Z2363,(R u122 Z3202 122)⟩,⟨⟨Z784,(R Z4083 u29 29),Z784,Z784⟩,Z1804,(R Z2487 u128 128),Z3427⟩,⟨⟨Z1202,Z4156,Z1202,Z1202⟩,(R u71 Z2004 71),Z2686,Z3759⟩⟩,⟨⟨⟨Z434,Z3950,Z434,Z434⟩,Z1494,Z2255,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨Z622,Z4032,Z622,Z622⟩,(R Z1638 u128 128),Z2383,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z945 u81 81),Z4101,(R Z945 u81 81),(R Z945 u81 81)⟩,Z1846,(R Z2615 u49 49),Z3564⟩,⟨(R Z1345 u25 25),Z2060,Z2753,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3806,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1354,Z2117,(R u53 Z2761 53)⟩,⟨⟨Z450,Z3960,Z450,Z450⟩,Z1510,Z2260,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z633,Z4037,Z633,Z633⟩,(R (R Z1687 u105 105) u113 113),Z2392,(R u64 Z3269 64)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4106,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,Z1851,Z2626,Z3572⟩⟩,⟨⟨⟨Z188,Z3862,Z188,Z188⟩,Z1383,Z2170,Z2806⟩,⟨⟨Z501,Z3986,Z501,Z501⟩,Z1540,Z2299,(R u57 Z3015 57)⟩,⟨⟨Z686,Z4054,Z686,Z686⟩,Z1741,Z2419,(R u64 Z3288 64)⟩,⟨⟨Z1002,Z4124,Z1002,Z1002⟩,(R u6 Z1924 6),Z2654,Z3645⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3887,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1406,(R (R Z2222 u105 105) u123 123),(R Z2854 u117 117)⟩,⟨⟨Z542,Z4002,Z542,Z542⟩,Z1575,Z2341,(R u57 Z3111 57)⟩,⟨⟨Z735,Z4071,Z735,Z735⟩,Z1780,Z2468,Z3373⟩,⟨⟨Z1163,Z4143,Z1163,Z1163⟩,(R u7 Z1977 7),Z2675,Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3926,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1422,Z2238,Z2901⟩,⟨⟨Z574,Z4020,Z574,Z574⟩,Z1616,Z2369,(R u64 Z3219 64)⟩,⟨⟨Z882,(R Z4089 u29 29),Z882,Z882⟩,Z1823,(R (R Z2564 u18 18) u49 49),Z3441⟩,⟨⟨Z1214,Z4165,Z1214,Z1214⟩,Z2034,Z2691,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1371 u89 89) u123 123),Z2126,Z2790⟩,⟨⟨Z463,Z3968,Z463,Z463⟩,Z1514,Z2265,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u6 Z653 6),Z4041,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1710,Z2398,(R u64 Z3273 64)⟩,⟨⟨Z982,Z4111,Z982,Z982⟩,(R (R Z1874 u5 5) u33 33),(R (R Z2641 u113 113) u123 123),Z3578⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3873,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1387,Z2193,Z2812⟩,⟨⟨Z507,Z3990,Z507,Z507⟩,Z1561,(R (R Z2323 u105 105) u125 125),(R u64 Z3059 64)⟩,⟨⟨(R u7 Z704 7),Z4059,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1745,Z2424,Z3331⟩,⟨⟨(R u70 Z1099 70),Z4129,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1941 70),Z2658,Z3658⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1410,Z2226,Z2859⟩,⟨⟨Z553,Z4008,Z553,Z553⟩,Z1581,Z2356,Z3158⟩,⟨⟨Z763,Z4076,Z763,Z763⟩,Z1789,Z2476,Z3380⟩,⟨⟨Z1190,Z4147,Z1190,Z1190⟩,(R u71 Z1993 71),Z2679,Z3722⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2242,Z2908⟩,⟨⟨Z578,Z4024,Z578,Z578⟩,Z1624,Z2376,Z3237⟩,⟨⟨(R Z894 u81 81),Z4093,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1830,(R u122 Z2581 122),Z3508⟩,⟨(R (R Z1292 u25 25) u58 58),Z2043,Z2695,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3839,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1375,(R Z2141 u58 58),Z2794⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,Z1519,Z2269,(R u57 Z3001 57)⟩,⟨⟨(R u70 Z668 70),Z4046,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1721,Z2410,(R u64 Z3277 64)⟩,⟨⟨Z992,Z4115,Z992,Z992⟩,Z1889,(R (R Z2646 u113 113) u123 123),Z3603⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3877,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1391,Z2201,Z2837⟩,⟨⟨Z516,Z3994,Z516,Z516⟩,Z1565,(R (R Z2328 u105 105) u125 125),(R Z3076 u58 58)⟩,⟨⟨(R u71 Z720 71),(R Z4063 u29 29),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1763,Z2432,Z3339⟩,⟨⟨(R Z1105 u85 85),Z4133,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R u70 Z1949 70),Z2662,Z3690⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3910,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1414,Z2230,Z2886⟩,⟨⟨Z560,Z4012,Z560,Z560⟩,Z1587,Z2360,(R u64 Z3174 64)⟩,⟨⟨Z777,(R Z4080 u29 29),Z777,Z777⟩,Z1798,(R Z2484 u128 128),Z3386⟩,⟨⟨Z1196,Z4152,Z1196,Z1196⟩,(R u71 Z2000 71),Z2683,Z3739⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3944,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2252,(R u57 Z2919 57)⟩,⟨⟨Z616,Z4029,Z616,Z616⟩,(R Z1635 u128 128),Z2380,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z931,Z4098,Z931,Z931⟩,Z1839,(R u122 Z2587 122),Z3545⟩,⟨Z1322,Z2051,(R u53 Z2703 53),Z3789⟩⟩⟩,⟨⟨⟨⟨Z161,Z3858,Z161,Z161⟩,Z1379,(R u122 Z2160 122),(R Z2801 u117 117)⟩,⟨⟨Z481,Z3982,Z481,Z481⟩,Z1528,Z2273,(R u57 Z3011 57)⟩,⟨⟨(R u70 Z676 70),Z4050,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1727,Z2414,(R u64 Z3281 64)⟩,⟨⟨Z998,Z4120,Z998,Z998⟩,(R (R Z1904 u69 69) u117 117),Z2650,Z3632⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3881,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1402,(R (R Z2217 u105 105) u123 123),Z2841⟩,⟨⟨Z525,Z3998,Z525,Z525⟩,Z1570,Z2334,Z3098⟩,⟨⟨(R u71 Z727 71),Z4067,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1774,Z2457,Z3353⟩,⟨⟨(R u71 Z1153 71),Z4138,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1958,Z2667,Z3710⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3918,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1418,Z2234,Z2892⟩,⟨⟨Z569,Z4016,Z569,Z569⟩,(R u64 Z1596 64),Z2365,(R u122 Z3203 122)⟩,⟨⟨Z786,(R Z4084 u29 29),Z786,Z786⟩,Z1806,Z2541,Z3433⟩,⟨⟨Z1204,Z4157,Z1204,Z1204⟩,Z2005,Z2687,Z3760⟩⟩,⟨⟨⟨Z437,(R Z3952 u29 29),Z437,Z437⟩,Z1500,Z2256,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z625,Z4033,Z625,Z625⟩,(R Z1639 u128 128),Z2385,(R u64 Z3265 64)⟩,⟨⟨(R Z947 u81 81),Z4102,(R Z947 u81 81),(R Z947 u81 81)⟩,Z1847,(R (R Z2616 u19 19) u49 49),Z3566⟩,⟨(R (R Z1346 u19 19) u25 25),Z2061,(R u53 Z2754 53),Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464787 ok2464787)
