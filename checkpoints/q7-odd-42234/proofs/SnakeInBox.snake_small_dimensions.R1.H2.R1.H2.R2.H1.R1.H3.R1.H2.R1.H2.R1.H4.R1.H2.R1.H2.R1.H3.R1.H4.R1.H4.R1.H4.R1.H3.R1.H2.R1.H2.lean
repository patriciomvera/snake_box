import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2460625 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192090831) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 3473749) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244527) (lf 128656283091016) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073)) (node (node (lf 1433759) (lf 8120901689) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 12080685108) (lf 129204361732267) (lf 129204361732267)) (lf 13624713411) (lf 123709890977997)) (node (node (lf 84628054252196339615170568) (lf 141304358969537) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 10201735192) (lf 132504104607913) (lf 132504104607913)) (lf 128107668971721) (lf 123710025212113)) (node (node (lf 4228128799) (lf 3211553) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280857) (lf 131952670539816) (lf 136901614280857) (lf 136901614280857)) (lf 53331750412361) (lf 136905372803303))) (node (node (node (lf 565253) (lf 8855513644349823500462) (lf 565253) (lf 565253)) (node (lf 100616656707747) (lf 3473761) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200686117047) (lf 123159664394326) (lf 140200686117047) (lf 140200686117047)) (lf 119311307448473)) (node (node (lf 1812127763) (lf 1711438235534327868) (lf 1812127763) (lf 1812127763)) (node (lf 3288703013) (lf 15704563818) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 7969822190145161576596) (lf 9482770506746634698944) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416622757) (lf 14362484822) (lf 12416622757) (lf 12416622757)) (lf 113813212455107) (lf 9445746397716005126304)) (node (node (lf 1318945) (lf 3522857) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 136351522422836) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906966672) (lf 9150666052579048063144))) (node (node (node (lf 79791760533807327459983364) (lf 132506789224625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128485) (lf 3285391) (lf 57727649128485) (lf 57727649128485)) (node (lf 1581121) (lf 125359358771296) (lf 1581121) (lf 1581121)) (lf 12765570287955624935450)) (node (node (lf 99516071190675) (lf 140754603065566) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 12080701492) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3178761) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813337) (lf 16912621692) (lf 31339772813337) (lf 31339772813337)) (lf 5167996997) (lf 128108608413863)) (node (node (lf 123708011454621) (lf 3440955) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 139650191573046) (lf 68723570860061) (lf 68723570860061)) (lf 14832804037) (lf 8389533803))) (node (node (node (lf 1417373) (lf 1745077) (lf 1417373) (lf 1417373)) (node (lf 101716705222821) (lf 3441021) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 138553901154406) (lf 141300197728441) (lf 141300197728441)) (lf 68725987057755)) (node (node (lf 100615582834835) (lf 70926889590897) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695688745) (lf 15033491552) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485877828) (lf 8265145767599913156766)) (node (node (lf 6241361941) (lf 3227925) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 131951596797976) (lf 66524816023577) (lf 66524816023577)) (lf 5436465223) (lf 66527500754985)) (node (node (lf 29139809902627) (lf 3227973) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100906021037) (lf 117660629778496) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348821) (lf 13429788190295175299116)))) (node (node (node (node (lf 1597573) (lf 132507192058031) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 3408215) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823350956087) (lf 139651399532616) (lf 69823350956087) (lf 69823350956087)) (lf 119311441764553)) (node (node (lf 1187857) (lf 17249018041) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 12885991488) (lf 102816082649251) (lf 102816082649251)) (lf 46734143692867) (lf 139103053766869)) (node (node (lf 84122774184073) (lf 141304224751841) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497287824) (lf 12080783412) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262138234951729288) (lf 141302345490641)) (node (node (lf 6375858207) (lf 3457315) (lf 6375858207) (lf 6375858207)) (node (lf 136901614182553) (lf 100067638165556) (lf 136901614182553) (lf 136901614182553)) (lf 62128917192777) (lf 136904835915945))) (node (node (node (lf 1613957) (lf 1974385) (lf 1613957) (lf 1613957)) (node (lf 127005875314855) (lf 3391845) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 131955757547606) (lf 105015911309471) (lf 105015911309471)) (lf 136903761928345)) (node (node (lf 10403111059) (lf 2089087) (lf 10403111059) (lf 10403111059)) (node (lf 499757) (lf 16912449541) (lf 499757) (lf 499757)) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 105015777091751) (lf 15033573472) (lf 105015777091751) (lf 105015777091751)) (lf 129206375243971) (lf 7047258181)) (node (node (lf 35736342732825) (lf 3309873) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466222637210) (lf 105565330604086) (lf 104466222637210) (lf 104466222637210)) (lf 51133264076821) (lf 1925227))) (node (node (node (lf 7379382255801213173892) (lf 1153054011731607728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347790445215167578120) (lf 3252619) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 96718788228421268288241712) (lf 136354475212896) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122610379350171)) (node (node (lf 99516339658901) (lf 140203706269886) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 12483354682) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 123710025162959)) (node (node (lf 837756402579759250) (lf 3195149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023607) (lf 98966247473176) (lf 66524816023607) (lf 66524816023607)) (lf 6241755205) (lf 127558852591782)) (node (node (lf 8265006124671624773776) (lf 3244351) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311917) (lf 117660227125306) (lf 68723839311917) (lf 68723839311917)) (lf 1761367) (lf 7181475917))) (node (node (node (lf 253969) (lf 991319) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 3359103) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 7121298999747529801888) (lf 138554169589866) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 51133398294557)) (node (node (lf 118209782161559) (lf 70926889525313) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446953) (lf 15436144742) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 1843297)) (node (node (lf 12684861595) (lf 3227927) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974313) (lf 98967321215016) (lf 101717107974313) (lf 101717107974313)) (lf 14027448523) (lf 62129454227497)) (node (node (lf 55528894275619) (lf 3408201) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472877) (lf 126456722931776) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348809) (lf 62129856929871)))) (node (node (node (node (lf 1335443) (lf 131407411994831) (lf 1335443) (lf 1335443)) (node (lf 25841275035683) (lf 3440987) (lf 25841275035683) (lf 25841275035683)) (node (lf 69823216705567) (lf 125358553464916) (lf 69823216705567) (lf 69823216705567)) (lf 136904298930391)) (node (node (lf 663569) (lf 141303956185305) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 14362386518) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412161093) (lf 123709890928845)) (node (node (lf 119307280507017) (lf 141304224555201) (lf 119307280507017) (lf 119307280507017)) (node (lf 33538661720085) (lf 12483436602) (lf 33538661720085) (lf 33538661720085)) (lf 50033081294923) (lf 123709890961569)) (node (node (lf 14966595743) (lf 3211559) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 116560312827956) (lf 1531963) (lf 1531963)) (lf 132505178595529) (lf 132506789388457))) (node (node (node (lf 581639) (lf 62129454063665) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 3539301) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 123159932829786) (lf 140200551833775) (lf 140200551833775)) (lf 9150562459341049888920)) (node (node (lf 46730922074131) (lf 8523735103) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 1187847) (lf 11879686309) (lf 11879686309)) (lf 8412634141899923931268) (lf 69825498701915)) (node (node (lf 50031738707987) (lf 3260675) (lf 50031738707987) (lf 50031738707987)) (node (lf 104465954168998) (lf 15436226662) (lf 104465954168998) (lf 104465954168998)) (lf 129207314800843) (lf 15638241445)) (node (node (lf 87046200935750735069642768) (lf 3473717) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1548349) (lf 119858981978166) (lf 1548349) (lf 1548349)) (lf 12544200349672429617172) (lf 1630363545428901930))) (node (node (node (lf 630801) (lf 2040037) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 3473785) (lf 97318121824421) (lf 97318121824421)) (node (lf 96718788228420168508112928) (lf 128658162139236) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 999920078253801626)) (node (node (lf 7822122132367603810436) (lf 70927023841377) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 13422878792) (lf 11745452199) (lf 11745452199)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 109961363914776) (lf 35737953542185) (lf 35737953542185)) (lf 13758980293) (lf 62129454243941)) (node (node (lf 2617548835) (lf 3408193) (lf 2617548835) (lf 2617548835)) (node (lf 95509714816837451367415836) (lf 126456320278586) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311441649815) (lf 8389533797))) (node (node (node (lf 647199) (lf 1040439) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 1105925) (lf 1400875) (lf 1400875)) (node (lf 9445602264933327044768) (lf 139654083887216) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 53332555767837)) (node (node (lf 118209782210711) (lf 70926620958785) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751783085) (lf 16107233392) (lf 106114751783085) (lf 106114751783085)) (lf 119311039013063) (lf 53332555735073)) (node (node (lf 14832378013) (lf 3424537) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719513) (lf 109962437656616) (lf 106115288719513) (lf 106115288719513)) (lf 13893198023) (lf 66528037642313)) (node (node (lf 55528894341157) (lf 3162443) (lf 55528894341157) (lf 55528894341157)) (node (lf 7084401006900703232156) (lf 138551351017536) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882073) (lf 62129856897071)))) (node (node (node (node (lf 1089541) (lf 140203773452495) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 3318163) (lf 56628003266595) (lf 56628003266595)) (node (lf 106115691405471) (lf 136353669906516) (lf 106115691405471) (lf 106115691405471)) (lf 136903762043033)) (node (node (lf 1712273) (lf 2072701) (lf 1712273) (lf 1712273)) (node (lf 1053944579064422562) (lf 15301910628) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681115943859833552900) (lf 139103322218653)) (node (node (lf 101715631349897) (lf 141303419248833) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387139475112755220) (lf 13422960712) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 58829979639883) (lf 141302345375905)) (node (node (lf 12819095703) (lf 3408169) (lf 12819095703) (lf 12819095703)) (node (lf 1414164371881811994) (lf 125356405981236) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353741) (lf 136905372803241))) (node (node (node (lf 1630343) (lf 132507192074417) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 3457387) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751548574) (lf 131956025983066) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 52233044189211)) (node (node (lf 46732801155093) (lf 141304358887647) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433647) (lf 10201653272) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 69825498701903)) (node (node (lf 120407194837147) (lf 3482023) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465886920854) (lf 16107315312) (lf 104465886920854) (lf 104465886920854)) (lf 1053962173398221003) (lf 1892455)) (node (node (lf 123705863954585) (lf 3211577) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504365) (lf 128655075131446) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 130857655943338))) (node (node (node (lf 1679505) (lf 2072789) (lf 1679505) (lf 1679505)) (node (lf 97318121824393) (lf 3219847) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115691389105) (lf 139653278580836) (lf 106115691389105) (lf 106115691389105)) (lf 122060489179290)) (node (node (lf 1237015) (lf 70927023808577) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 14362402902) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 140202699612367)) (node (node (lf 2214830101) (lf 3260687) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 123155503644696) (lf 66524279119913) (lf 66524279119913)) (lf 14832738501) (lf 66528037642343)) (node (node (lf 11476967587) (lf 3522881) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (lf 118761685827734) (lf 8389533741))) (node (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 1089553) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 7896026205551422750854) (lf 141304359002337) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607919) (lf 16912539772) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 106390194929471084095537184)) (node (node (lf 8117414157133615939732) (lf 3162395) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297241) (lf 123156577386536) (lf 136901614297241) (lf 136901614297241)) (lf 16040714439) (lf 132506789404901)) (node (node (lf 99517145063587) (lf 3342673) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298010295745849426076) (lf 119860189937736) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426865737) (lf 69826438324271))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507192090799) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 3490133) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244511) (lf 131954818023496) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369)) (node (node (lf 1695903) (lf 13872528070709319761976) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 12214255621) (lf 102815948431523) (lf 102815948431523)) (lf 13624729795) (lf 139103322218715)) (node (node (lf 84628054252200188107210760) (lf 141304358904033) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7084346957107568115856) (lf 11274616849) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 6375612447) (lf 3277089) (lf 6375612447) (lf 6375612447)) (node (lf 106115288604825) (lf 136350717116456) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192783) (lf 132506789404873))) (node (node (node (lf 1122437) (lf 9372026984762365821102) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 3490145) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200686117039) (lf 125358687682646) (lf 140200686117039) (lf 140200686117039)) (lf 136904298930377)) (node (node (lf 1234000593027235859) (lf 17249050845) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 401453) (lf 16107217008) (lf 401453) (lf 401453)) (lf 125907840311491) (lf 9298167940976811344028)) (node (node (lf 7969822186296669536392) (lf 9482770504547611443392) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163456660) (lf 14630469649) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 9445746397715736690848)) (node (node (lf 35736342749209) (lf 3162411) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399583387) (lf 138550545711156) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906933904) (lf 9150634525732254580904))) (node (node (node (lf 79791760605864921497911300) (lf 1153054011731804368) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 3408241) (lf 57727649128457) (lf 57727649128457)) (node (lf 70922862567457) (lf 126458870415456) (lf 70922862567457) (lf 70922862567457)) (lf 1558296054712582170)) (node (node (lf 117108257235091) (lf 140754603065534) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 12214255623) (lf 7449468971) (lf 7449468971)) (lf 118210990497987) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3211529) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136309) (lf 17046683665) (lf 66524279136309) (lf 66524279136309)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 123708011454617) (lf 3506491) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977645) (lf 105565599039546) (lf 35738221977645) (lf 35738221977645)) (lf 14832803989) (lf 7584178253))) (node (node (node (lf 1679517) (lf 1135043460841767092) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115557105825) (lf 139653412798566) (lf 106115557105825) (lf 106115557105825)) (lf 53332555816989)) (node (node (lf 118207768879251) (lf 70926889590881) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446959) (lf 15301640199) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527523827993837576) (lf 9371954918371161129118)) (node (node (lf 6241624093) (lf 3277077) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 136349643374616) (lf 66524279021593) (lf 66524279021593)) (lf 6376005711) (lf 57731273269289)) (node (node (lf 55528088969251) (lf 3342661) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 119859653066816) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593) (lf 13429788193593710182444)))) (node (node (node (node (lf 1204359) (lf 140203907735759) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 3424599) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956079) (lf 117661971955796) (lf 69823350956079) (lf 69823350956079)) (lf 136903762043093)) (node (node (lf 139273) (lf 16712016089) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 13422862408) (lf 129204361715875) (lf 129204361715875)) (lf 55530236715075) (lf 121510733455517)) (node (node (lf 119307280507029) (lf 141304224751809) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827363070096) (lf 12214255633) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 8560262142083443769480) (lf 123710025113761)) (node (node (lf 10805829787) (lf 3227941) (lf 10805829787) (lf 10805829787)) (node (lf 7084382990303170461848) (lf 102266661453876) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 101553901283135817486237712) (lf 128108608430249))) (node (node (node (lf 73735) (lf 7584211025) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 3424613) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866551) (lf 136353804124246) (lf 140200551866551) (lf 140200551866551)) (lf 9150593986187843240136)) (node (node (lf 84672462880915) (lf 8658083951) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 16912523388) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 1826911)) (node (node (lf 32437539397651) (lf 3195139) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091735) (lf 15301640209) (lf 105015777091735) (lf 105015777091735)) (lf 129207314784459) (lf 6778560549)) (node (node (lf 53330676293661) (lf 3375413) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844155546) (lf 109963377180726) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972254741) (lf 7449960523))) (node (node (node (lf 7379454313395251101828) (lf 9445818464106941382832) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96718788228421268288241696) (lf 138553498501216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 121510733373595)) (node (node (lf 117108525703317) (lf 2105473) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 12885426183) (lf 11879702695) (lf 11879702695)) (lf 127008023060679) (lf 140202833862871)) (node (node (lf 981871590655615122) (lf 3244301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772715033) (lf 100065759117336) (lf 31339772715033) (lf 31339772715033)) (lf 630853) (lf 1071984270166769830)) (node (node (lf 8265006124671624741008) (lf 3277119) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723839311901) (lf 119859250413626) (lf 68723839311901) (lf 68723839311901)) (lf 12617996333166656798742) (lf 7181475885))) (node (node (node (lf 385041) (lf 991287) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 3383707) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9445602264933595545776) (lf 139653681234026) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68725718605853)) (node (node (lf 100615985488019) (lf 70926889394241) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494582086001678942224) (lf 15704342535) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119310502125765) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3277079) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974297) (lf 100066832859176) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 66527500738633)) (node (node (lf 29140078370853) (lf 3424585) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 128655746220096) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769431) (lf 62129856929839)))) (node (node (node (node (lf 1597587) (lf 131407411994799) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 3490139) (lf 30239321546787) (lf 30239321546787)) (node (lf 96114251522628260181950494) (lf 126458065109076) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 123709622509721)) (node (node (lf 1187977) (lf 141303956185273) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 14630821978) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042054213) (lf 139103322218709)) (node (node (lf 119309428007063) (lf 141303956250849) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608667668) (lf 12885426193) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 50032947060803) (lf 123709890896033)) (node (node (lf 10671579287) (lf 3227943) (lf 10671579287) (lf 10671579287)) (node (lf 34638710399019) (lf 117659824472116) (lf 34638710399019) (lf 34638710399019)) (lf 132506252353743) (lf 136904835899593))) (node (node (node (lf 1122439) (lf 111225898279995991730552880) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 3359079) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 125358956118106) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843141784)) (node (node (lf 46732801122323) (lf 8523604031) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 1105937) (lf 12685025453) (lf 12685025453)) (lf 8412670170696942895236) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 3326211) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954168982) (lf 15704342545) (lf 104465954168982) (lf 104465954168982)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 87046201075363972919820304) (lf 3506485) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738222026805) (lf 123157516910646) (lf 35738222026805) (lf 35738222026805)) (lf 1531274456747122708) (lf 131407411765419))) (node (node (node (lf 9887797121271134814212) (lf 2040021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 3506553) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691421873) (lf 131956697071716) (lf 106115691421873) (lf 106115691421873)) (lf 122060556427418)) (node (node (lf 7822230218758660702340) (lf 70927023841345) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 14227767303) (lf 12819226795) (lf 12819226795)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 1946378261) (lf 3162383) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 116558433779736) (lf 35737953542169) (lf 35737953542169)) (lf 14832738507) (lf 66527500755045)) (node (node (lf 2885984291) (lf 3440961) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187765) (lf 128655343566906) (lf 106115557187765) (lf 106115557187765)) (lf 122609976533143) (lf 7584129101))) (node (node (node (lf 9961593105864873607174) (lf 843863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747504683) (lf 1089543) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445602263833815416992) (lf 138555109113976) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 68725987057741)) (node (node (lf 6715326495144419672198) (lf 70926084087873) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 16643981319) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614601) (lf 70925010214945)) (node (node (lf 12684861589) (lf 3473689) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184567) (lf 116559507521576) (lf 136902151184567) (lf 136902151184567)) (lf 14966972619) (lf 66528037642281)) (node (node (lf 88255274378863047984037892) (lf 3539279) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808194401697964) (lf 139650862661696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287332425) (lf 69826572574799)))) (node (node (node (node (lf 73733) (lf 140203773452463) (lf 73733) (lf 73733)) (node (lf 88859811120685952419553286) (lf 3375457) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200686117051) (lf 138552693194836) (lf 140200686117051) (lf 140200686117051)) (lf 123709622493385)) (node (node (lf 1204243) (lf 8658067549) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 15435874309) (lf 3288703019) (lf 3288703019)) (lf 112713432342723) (lf 139103053717709)) (node (node (lf 119309428072601) (lf 9482770506747171700960) (lf 119309428072601) (lf 119309428072601)) (node (lf 1387141674136010772) (lf 14227767313) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 58829979607107) (lf 9445746397716005191888)) (node (node (lf 14966579351) (lf 3424553) (lf 14966579351) (lf 14966579351)) (node (lf 1414163272302936090) (lf 126455917625396) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132506252353737) (lf 132506789159081))) (node (node (node (lf 1122313) (lf 141303419363505) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 3309933) (lf 1384489) (lf 1384489)) (node (lf 9371810785588751483038) (lf 136354072559706) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52232909840411)) (node (node (lf 46732801187861) (lf 141304358887615) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 11274616839) (lf 3288719403) (lf 3288719403)) (lf 56629748359235) (lf 69825498701855)) (node (node (lf 102814874558611) (lf 3514795) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515577) (lf 16643981329) (lf 1515577) (lf 1515577)) (lf 1053962173263995074) (lf 13208364209916567142438)) (node (node (lf 123708011454623) (lf 3277113) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504349) (lf 131953610063926) (lf 33539064504349) (lf 33539064504349)) (lf 14832836821) (lf 15772237994))) (node (node (node (lf 1286277) (lf 2072757) (lf 1286277) (lf 1286277)) (node (lf 128104984289447) (lf 3375485) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691323553) (lf 128658296356966) (lf 106115691323553) (lf 106115691323553)) (lf 1810525)) (node (node (lf 47830433718291) (lf 70927023743073) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 14630469639) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 140202699612319)) (node (node (lf 4093911069) (lf 3293455) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 125354526933016) (lf 66524279119897) (lf 66524279119897)) (lf 990906280989769924) (lf 62129454243913)) (node (node (lf 11476983971) (lf 3547567) (lf 11476983971) (lf 11476983971)) (node (lf 103916399665325) (lf 139650460008506) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 8389435469))) (node (node (node (lf 1302663) (lf 8658034793) (lf 1302663) (lf 1302663)) (node (lf 58827831861283) (lf 1187973) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 105180088500219139439820828)) (node (node (lf 1253401) (lf 141304359002305) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 17046683655) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 106390194929471084095471648)) (node (node (lf 1302559) (lf 3195163) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 125355600674856) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 136904835916005)) (node (node (lf 125905424130211) (lf 3375445) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808193998979228) (lf 123158724870216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48933972287513) (lf 110620845065368920025317422))))) (node (node (node (node (node (lf 1204357) (lf 140203907735783) (lf 1204357) (lf 1204357)) (node (lf 6641602578041397330052) (lf 3539285) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956091) (lf 136352864600136) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385)) (node (node (lf 1695919) (lf 17249018089) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 12214902838) (lf 129204227498147) (lf 129204227498147)) (lf 111063963566275) (lf 123709890977949)) (node (node (lf 84628054252200188107194376) (lf 141304358904001) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855234388183685070992) (lf 11275477032) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7969930299079227113608) (lf 123710025212065)) (node (node (lf 2080595991) (lf 3359011) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184553) (lf 138549740404776) (lf 136902151184553) (lf 136902151184553)) (lf 53331750395977) (lf 132506789404841))) (node (node (node (lf 1220741) (lf 9372026984762097385646) (lf 1220741) (lf 1220741)) (node (lf 100617059377319) (lf 3514795) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117023) (lf 126458199326806) (lf 140200686117023) (lf 140200686117023)) (lf 123709622395033)) (node (node (lf 10134659219) (lf 17249050813) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 16643981317) (lf 4094009381) (lf 4094009381)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576584) (lf 9482761497348356702400) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1499191) (lf 14630920282) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 9445746396616225063072)) (node (node (lf 53328528793625) (lf 3309867) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015911211163) (lf 139650057355316) (lf 105015911211163) (lf 105015911211163)) (lf 1744981) (lf 9150666052579047833768))) (node (node (node (lf 110512261243017) (lf 1153054011731804336) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 3457393) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 70922862469153) (lf 128657893703776) (lf 70922862469153) (lf 70922862469153)) (lf 1558297154224209946)) (node (node (lf 117108525670547) (lf 140754602934462) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 12214919222) (lf 4228243495) (lf 4228243495)) (lf 127007083520195) (lf 140202833862875)) (node (node (lf 120409073901723) (lf 3227913) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558569) (lf 17046839422) (lf 35737953558569) (lf 35737953558569)) (lf 6241787981) (lf 130857454854342)) (node (node (lf 7084274890716363292816) (lf 3522875) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738221977629) (lf 109963645616186) (lf 35738221977629) (lf 35738221977629)) (lf 14295802005) (lf 7584178221))) (node (node (node (lf 1679533) (lf 1040505) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 3506557) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197728433) (lf 131957099724906) (lf 141300197728433) (lf 141300197728433)) (lf 51133398294605)) (node (node (lf 100615985504407) (lf 70926889590849) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416605737) (lf 15301927012) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877768) (lf 9371954918370892693662)) (node (node (lf 10805813403) (lf 3162391) (lf 10805813403) (lf 10805813403)) (node (lf 94300641436780481776779288) (lf 138548666662936) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 6375989319) (lf 66528037642341)) (node (node (lf 29140078338083) (lf 3211591) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115557138605) (lf 123158187999296) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882133) (lf 1957999)))) (node (node (node (node (lf 1335431) (lf 140203907735727) (lf 1335431) (lf 1335431)) (node (lf 8412526040113757855876) (lf 3359067) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705591) (lf 119860995244116) (lf 69823216705591) (lf 69823216705591)) (lf 119311441764505)) (node (node (lf 270353) (lf 16712016057) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 14228168788) (lf 129205167055019) (lf 129205167055019)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 88520954929289) (lf 141304224686305) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482805) (lf 12215001142) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 123709890961617)) (node (node (lf 10805829783) (lf 3309861) (lf 10805829783) (lf 10805829783)) (node (lf 9150449853405433594024) (lf 105565196386356) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 101553901350691461298487312) (lf 136905372803301))) (node (node (node (lf 188423) (lf 7584210993) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 3457381) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 138552827412566) (lf 140200551866543) (lf 140200551866543)) (lf 8265118743802991411352)) (node (node (lf 1220629) (lf 8658083935) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 17046683653) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 53332690034775)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 15302008932) (lf 101717107859607) (lf 101717107859607)) (lf 120410416439491) (lf 1603338648727093284)) (node (node (lf 53330676293657) (lf 3391797) (lf 53330676293657) (lf 53330676293657)) (node (lf 103366643761306) (lf 116560447045686) (lf 103366643761306) (lf 103366643761306)) (lf 51132995510293) (lf 7449960491))) (node (node (node (lf 237585) (lf 1153054011328954544) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 3424633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96718788228421268288176160) (lf 139653010145376) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 122610245001371)) (node (node (lf 117110136316053) (lf 70927023841401) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 12886007872) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 981886983952629915) (lf 3260685) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136297) (lf 102264782405656) (lf 66524279136297) (lf 66524279136297)) (lf 761933) (lf 130857387475110)) (node (node (lf 8265006124671490523280) (lf 3350935) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570810925) (lf 123157785346106) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991) (lf 8389484621))) (node (node (node (lf 647185) (lf 1040487) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 3408255) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9445602264933595545760) (lf 136355548954736) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 53332555767885)) (node (node (lf 118208171532435) (lf 70926621089889) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 15704580202) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595147973) (lf 53332690018337)) (node (node (lf 10805813397) (lf 3375385) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 102265856147496) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 66527500738601)) (node (node (lf 55528357437477) (lf 3457353) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 131954281152576) (lf 139100905971885) (lf 139100905971885)) (lf 53332287348761) (lf 69826572574823)))) (node (node (node (node (lf 1597603) (lf 140203773485263) (lf 1597603) (lf 1597603)) (node (lf 56627600613411) (lf 3277149) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405495) (lf 128657088397396) (lf 106115691405495) (lf 106115691405495)) (lf 136903762043081)) (node (node (lf 1319057) (lf 136904835801273) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 15033475168) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042086981) (lf 123709890928797)) (node (node (lf 119307817394325) (lf 141303956250817) (lf 119307817394325) (lf 119307817394325)) (node (lf 1387141674337476644) (lf 12886089792) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 58829979623499) (lf 123709622460577)) (node (node (lf 12819095707) (lf 3309863) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455803985946) (lf 119858847760436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709085556937) (lf 128108474212521))) (node (node (node (lf 1237127) (lf 141303419363561) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 3359083) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7084410014100092207262) (lf 126458467762266) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9150593986187708924056)) (node (node (lf 29139004497941) (lf 69826438225983) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 1187975) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 69825498701911)) (node (node (lf 10404368998033204142098) (lf 3416479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101167352037526) (lf 15704662122) (lf 101167352037526) (lf 101167352037526)) (lf 981897982156300482) (lf 15369543845)) (node (node (lf 123705863954589) (lf 3522869) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738222026781) (lf 125356540198966) (lf 35738222026781) (lf 35738222026781)) (lf 1531272257522401300) (lf 15973834954))) (node (node (node (lf 1286289) (lf 2039989) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 3539321) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691421857) (lf 136354743648356) (lf 106115691421857) (lf 106115691421857)) (lf 999920078253801626)) (node (node (lf 7822230220957683957892) (lf 70927023808625) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 14228185172) (lf 16040452267) (lf 16040452267)) (lf 7896134315035445444742) (lf 140202699612375)) (node (node (lf 4093878299) (lf 3211535) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 117657945423896) (lf 66524816023605) (lf 66524816023605)) (lf 14027432133) (lf 57731273498697)) (node (node (lf 1306066984232058915) (lf 3473729) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 106115557187757) (lf 131953878499386) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959238) (lf 7584129069))) (node (node (node (lf 1302673) (lf 843831) (lf 1302673) (lf 1302673)) (node (lf 32438613270563) (lf 1106053) (lf 32438613270563) (lf 32438613270563)) (node (lf 1597507) (lf 139654620758136) (lf 1597507) (lf 1597507)) (lf 68725987057693)) (node (node (lf 7895918115861830975622) (lf 141304359002361) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 16644104312) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 106390194929471084095537232)) (node (node (lf 14832345237) (lf 3490073) (lf 14832345237) (lf 14832345237)) (node (lf 101717107875993) (lf 117659019165736) (lf 101717107875993) (lf 101717107875993)) (lf 16040714443) (lf 62129453998121)) (node (node (lf 88255274414894044026257412) (lf 3178833) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 116561655005256) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526963769429) (lf 69826572574767)))) (node (node (node (node (lf 172037) (lf 9372026984762366017742) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 3408225) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372719) (lf 139652204838996) (lf 106115691372719) (lf 106115691372719)) (lf 136904298930389)) (node (node (lf 1543675923) (lf 8658067517) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 15436128358) (lf 3020251173) (lf 3020251173)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 6789122479188201341064) (lf 9482770506747171700928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447589) (lf 14228267092) (lf 103916265447589) (lf 103916265447589)) (lf 12175328513094859710530) (lf 8302034753247350751392)) (node (node (lf 14966841503) (lf 3457321) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371814563866) (lf 128654940913716) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8265082710607389065360) (lf 136904835670185))) (node (node (node (lf 40134926082057) (lf 141303419314385) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 3342701) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371810785588483047582) (lf 138553095848026) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1558297154291458122)) (node (node (lf 83418980732527781374738436) (lf 141304358756543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 11275395112) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 69825364451415)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558581) (lf 16644186232) (lf 35737953558581) (lf 35737953558581)) (lf 1679437) (lf 131407277777095)) (node (node (lf 106113677893785) (lf 3359035) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860085) (lf 136351656640566) (lf 68723570860085) (lf 68723570860085)) (lf 14564368581) (lf 130857655943338))) (node (node (node (lf 1417349) (lf 1876181) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 3391869) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115557171377) (lf 131956831289446) (lf 106115557171377) (lf 106115557171377)) (lf 53332555817045)) (node (node (lf 84022336846697872777953286) (lf 70927023743041) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8781505959783715651750) (lf 14630838362) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 140202699579599)) (node (node (lf 6241394717) (lf 3391763) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 126454038577176) (lf 35737953443865) (lf 35737953443865)) (lf 1695823) (lf 62129454243881)) (node (node (lf 93469629776035) (lf 3490115) (lf 93469629776035) (lf 93469629776035)) (node (lf 103916399665309) (lf 109964048269376) (lf 103916399665309) (lf 103916399665309)) (lf 122060220711062) (lf 8389435437))) (node (node (node (lf 1433735) (lf 8658034777) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 10201636888) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1450199766641705027) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 141304358969585) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 17046757502) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 106390194929471083827036192)) (node (node (lf 2214846491) (lf 3277083) (lf 2214846491) (lf 2214846491)) (node (lf 101716973658265) (lf 126455112319016) (lf 101716973658265) (lf 101716973658265)) (lf 8781650092566125297862) (lf 128108608659657)) (node (node (lf 125905692565667) (lf 3391829) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 125357748158536) (lf 1564735) (lf 1564735)) (lf 66526426865689) (lf 132507192090855))))) (node (node (node (node (node (lf 1335429) (lf 132507192058063) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 3359063) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738356211759) (lf 138551887888456) (lf 35738356211759) (lf 35738356211759)) (lf 123709622509781)) (node (node (lf 927837191354318982) (lf 17249018073) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 12483338298) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 121510733455565)) (node (node (lf 88520954929301) (lf 141304358772929) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497320592) (lf 12080021521) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560226109437932765320) (lf 123710025179345)) (node (node (lf 6375596059) (lf 3391779) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 139649252048936) (lf 136902151184537) (lf 136902151184537)) (lf 62128917192781) (lf 136904835915977))) (node (node (node (lf 1351813) (lf 9372022478413690945710) (lf 1351813) (lf 1351813)) (node (lf 127005338443943) (lf 3375461) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911309487) (lf 128657222615126) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930329)) (node (node (lf 10403094675) (lf 140754468700348) (lf 10403094675) (lf 10403094675)) (node (lf 368677) (lf 16644087928) (lf 368677) (lf 368677)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 7969822190145161560200) (lf 3162371) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835849238) (lf 15033171985) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410282221763) (lf 1876069)) (node (node (lf 53330676293663) (lf 3211569) (lf 53330676293663) (lf 53330676293663)) (node (lf 104466222637226) (lf 102266795671606) (lf 104466222637226) (lf 104466222637226)) (lf 51133264076869) (lf 9150666052578913616040))) (node (node (node (lf 6198790635083801870468) (lf 1085498367650955440) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 3482023) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96716463925156082222497824) (lf 131956428636256) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 122610379350219)) (node (node (lf 117110136283283) (lf 1153061708313116862) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 12482723847) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 123710025195679)) (node (node (lf 120409073868947) (lf 3178765) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558553) (lf 92369177608216) (lf 35737953558553) (lf 35737953558553)) (lf 663629) (lf 130857454854310)) (node (node (lf 8264866511433774596240) (lf 3277117) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311925) (lf 116560715481146) (lf 68723839311925) (lf 68723839311925)) (lf 990910679573102740) (lf 8389484645))) (node (node (node (lf 918828892453732484) (lf 991335) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 3539325) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 106115288670369) (lf 136355146301546) (lf 106115288670369) (lf 106115288670369)) (lf 68725718605909)) (node (node (lf 118208171548823) (lf 70926889525345) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 15435874311) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485861384) (lf 9371950412022486253726)) (node (node (lf 10537361557) (lf 3211543) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719541) (lf 139648178307096) (lf 106115288719541) (lf 106115288719541)) (lf 100949364644900102929465414) (lf 62129454227529)) (node (node (lf 55528357404707) (lf 3375433) (lf 55528357404707) (lf 55528357404707)) (node (lf 106115557138589) (lf 125357211287616) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603545) (lf 69826572574827)))) (node (node (node (node (lf 1597575) (lf 140203773485287) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 3391835) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 123159530176596) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509769)) (node (node (lf 401425) (lf 16711884985) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 14362001413) (lf 129205167022243) (lf 129205167022243)) (lf 55531042021443) (lf 139103053766813)) (node (node (lf 119307817394327) (lf 141304224686273) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339638464533) (lf 12482723857) (lf 31339638464533) (lf 31339638464533)) (lf 1663051) (lf 141302345474265)) (node (node (lf 12819112095) (lf 3162407) (lf 12819112095) (lf 12819112095)) (node (lf 9150449853405299277976) (lf 109963242962996) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123709085573321) (lf 132506789388489))) (node (node (node (lf 319495) (lf 7583965233) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 3506533) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866527) (lf 139652339056726) (lf 140200551866527) (lf 140200551866527)) (lf 9150593986187843240088)) (node (node (lf 29138736029715) (lf 70927023595583) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 17046741118) (lf 12684992683) (lf 12684992683)) (lf 7822338331541218279556) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 3227907) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 15435874321) (lf 105015642742935) (lf 105015642742935)) (lf 129206509461699) (lf 15638241477)) (node (node (lf 87045020344130017658339344) (lf 3424565) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 104466155389082) (lf 117659958689846) (lf 104466155389082) (lf 104466155389082)) (lf 1531274456747122756) (lf 7181262891))) (node (node (node (lf 368657) (lf 2072825) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 96718788228421268019740704) (lf 126459138850916) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 122060556427466)) (node (node (lf 6641530511650192507012) (lf 70927023841393) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 13422362631) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 105563317338136) (lf 66524279136281) (lf 66524279136281)) (lf 14027432139) (lf 1908841)) (node (node (lf 1335331) (lf 3375425) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 125356808634426) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943) (lf 8389484589))) (node (node (node (lf 385055) (lf 1040471) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 3441023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9445602264933595480224) (lf 138554572243056) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68725987057749)) (node (node (lf 118209782145171) (lf 70926621089857) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524526761) (lf 16107044871) (lf 97318524526761) (lf 97318524526761)) (lf 110514274869385) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3408153) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 105564391079976) (lf 106115288719529) (lf 106115288719529)) (lf 16040730831) (lf 57731139051561)) (node (node (lf 55528894308389) (lf 3490121) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971869) (lf 136352327729216) (lf 139100905971869) (lf 139100905971869)) (lf 66526426882121) (lf 62129856897103)))) (node (node (node (node (lf 873787397950718084) (lf 140203773485231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 3342685) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405487) (lf 131955623329876) (lf 106115691405487) (lf 106115691405487)) (lf 119311441666201)) (node (node (lf 1450129) (lf 1153058409375531192) (lf 1450129) (lf 1450129)) (node (lf 1053944578930204834) (lf 15301640197) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926681079912863791333380) (lf 139103322218701)) (node (node (lf 119309428007061) (lf 141303956119745) (lf 119309428007061) (lf 119309428007061)) (node (lf 1387141674337476628) (lf 13422362641) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 50033081278531) (lf 141302345441441)) (node (node (lf 14966579355) (lf 3375401) (lf 14966579355) (lf 14966579355)) (node (lf 1414164371881812010) (lf 123157382692916) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132505178579145) (lf 136905372803273))) (node (node (node (lf 1368199) (lf 132507192074449) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 3441003) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9371810785588751548590) (lf 128657491050586) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1794139)) (node (node (lf 46731190542357) (lf 14093889002892771967038) (lf 46731190542357) (lf 46731190542357)) (node (lf 846773498580123812) (lf 10200743943) (lf 846773498580123812) (lf 846773498580123812)) (lf 8412670172896167501956) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 3449251) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552431766) (lf 16107044881) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 106113677910169) (lf 3424567) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311931) (lf 126456051843126) (lf 68723839311931) (lf 68723839311931)) (lf 1531274456545656852) (lf 15973834922))) (node (node (node (lf 1417361) (lf 2072805) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 3187075) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744829) (lf 138553766936676) (lf 141300197744829) (lf 141300197744829)) (lf 120960977551514)) (node (node (lf 7822230220957885309060) (lf 70927023808609) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 14362001415) (lf 12819226791) (lf 12819226791)) (lf 8486430125394151096454) (lf 122610245099679)) (node (node (lf 6241361947) (lf 3244303) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 119856968712216) (lf 31339638497305) (lf 31339638497305)) (lf 14832771277) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3506497) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (lf 122060287959190) (lf 8389533773))) (node (node (node (lf 1433745) (lf 712759) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 1187845) (lf 58827831877675) (lf 58827831877675)) (node (lf 4765294659) (lf 139654889193596) (lf 4765294659) (lf 4765294659)) (lf 68725718556749)) (node (node (lf 7896026205551489900678) (lf 141304359002353) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849705) (lf 16912449543) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 106389051217826615441096736)) (node (node (lf 14832607389) (lf 3522841) (lf 14832607389) (lf 14832607389)) (node (lf 136901614297257) (lf 119858042454056) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 66527500509225)) (node (node (lf 95119098552483) (lf 3211601) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401632412) (lf 117661166649416) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287332377) (lf 69826438324303)))) (node (node (node (node (lf 303109) (lf 9372026984762366017710) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 3440993) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691372703) (lf 119861129461846) (lf 106115691372703) (lf 106115691372703)) (lf 123709622493337)) (node (node (lf 1812111379) (lf 8389369917) (lf 1812111379) (lf 1812111379)) (node (lf 368683) (lf 15704342533) (lf 368683) (lf 368683)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 7969714099905612644488) (lf 9482770506747171569856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685090997) (lf 14362001425) (lf 12685090997) (lf 12685090997)) (lf 12175328519691929477186) (lf 9445746397716005191840)) (node (node (lf 8191210140627843104918) (lf 3506473) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 131953475846196) (lf 105016045559979) (lf 105016045559979)) (lf 8855378520966094717072) (lf 9150666052579048063176))) (node (node (node (lf 79790579942186610048679940) (lf 141303419314353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 3162479) (lf 26940786647049) (lf 26940786647049)) (node (lf 9371806279240076607646) (lf 139652607492186) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1558297154291458074)) (node (node (lf 83418980840616371454885892) (lf 140203773386943) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 12080021511) (lf 4228259887) (lf 4228259887)) (lf 98531217821732469624815622) (lf 69825364451407)) (node (node (lf 120409073885339) (lf 3383707) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772813353) (lf 16912449553) (lf 31339772813353) (lf 31339772813353)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 123705863938201) (lf 3391803) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570860077) (lf 138550679928886) (lf 68723570860077) (lf 68723570860077)) (lf 14564368533) (lf 7584178277))) (node (node (node (lf 1679493) (lf 1876149) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 3416479) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171361) (lf 136354877866086) (lf 106115557171361) (lf 106115557171361)) (lf 53332555817037)) (node (node (lf 84023517546408279781031942) (lf 70927023611969) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (lf 57729259970569) (lf 140202699579551)) (node (node (lf 4093878293) (lf 3195157) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 128653061865496) (lf 66524816023593) (lf 66524816023593)) (lf 5436465227) (lf 66527500755017)) (node (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 116561118134336) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 13429734147099646853164))) (node (node (node (lf 1695879) (lf 8658034745) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 11275378728) (lf 102816082665643) (lf 102816082665643)) (lf 13356277955) (lf 123709890978005)) (node (node (lf 84628054252200188107210772) (lf 141304358969569) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 10200743953) (lf 132504104607917) (lf 132504104607917)) (lf 128106595131529) (lf 106390194929469984315408416)) (node (node (lf 2214846487) (lf 3178785) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280873) (lf 128654135607336) (lf 136901614280873) (lf 136901614280873)) (lf 1712209) (lf 128108608659625)) (node (node (lf 125906229436579) (lf 3424597) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738356244535) (lf 126457259802696) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417) (lf 140203907735787))))))
set_option maxRecDepth 524288 in
private def p2460625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37ca6fac097012637943a7876d0ea62c145988db51b9137ce59e8865168a37ae2108dc990d62c326e0c857165a025c04a846f121e36fe3df8b3892532cd45a089291b7e2ca459a8b410cde3704428885f167a2c244718deb163237cc58a8dc91bb137ce1e383551be202e46f78b009b932cd45a08dbf0b4a2ca43378dc11bd62c644288b3d11c6217c5848dc900f201dc03a805900ae01546f78b010c5e0d6c05c8df107620ef4588841b074e0ea41498011002a052c29b86d50c9d37c6450893794c224dc4d783169bdf185c6eb4deb9652214459e88e310be2c242ef8097012a37ac525893514ba22846e587c107620ef458a8b39162221945a289051bdb106c2374deb90be2c244288b3d1bca1d3c3b8875f16722cc46ec8de98132025c6f3c805108d3796441835506860d644328867162a2c345828b451662378e2108de1845236b26eec0b90b6536fe5a085df166a37744438b3d1bc22c8430786130c0e2c645808b1d1b7e232c42f8b0906b602e46f1888310ca1dc45a289031671378e42f8b09166a292c49a87c1135a2ce448c8b15078e0c5a6e0cdc1166937866ee88871bbf21a459e4ddd96822cd46ee8b3d10a236fa494cb1d10ba36fa493c929124d37766e48099012a1c844348b211bb71b2c6ecc865168937265a0805900aa16ec354870f1b91375e4348b209bab37345864dd19ba2294a6e9c7651671374649d85b29b9f213459c4dcd884211c26e4cb350132025c3e08b391b9221326e5c3c711ca22826e4cb3511162cf43e38b2d1b8f1de46e2c8671661370e05c83169b832d046dfc7c7165936f613b827b0c7e18f409681310a3614546564dbb91ba101445b4db9817207bc1ab831893e3295c4f843f58902154425a43f387ea01841f94db78b3221326dac36f1b6708a41364d0987d634226d8c8091b5f08b43a34dad86de0cc26c2c4d31b0936ae2ac84ae9b5313446d487450bba202440380f1010d36a600a84d10e8a1d2440482329b4f156425a4da59012212a6d1c09501322c8459486110e453686604876f18b1367e1ab803d020936766ce8bff0ede2df26cec7550eae2dc2278c5d709e21772659c68f1965366e2ba856910953666211880d118d365e21088c49b2b18943914d9389921d126c8c60d0bb1363e40288429b1b1e0c3a34d8b8f0a21326c4c30108d5361e42682cf108527b652389ec9b0b201c3a24d838f0a211a6c0c22f066935fe25c874c9afb220c6bdccf9149535e63ff8ccc9417293c5054a0794d6281a6bbc93513fa16d26bac3bd073135ce4fe8a5f143935c623f84d69adf051c1d74d6b9ad629526b6c74f109935ae12589a1927a26824cdca4f133535a664888a09acf108468d4c91992226ba6b2cc9113fd358e20a83329ac308a43a34d5f88560ea26aec72d1a8626626adc6dd1ab320644604d5789961d126aac3bd19e1354e1148d049aa335244b74d4f85ae021a6a6c937143d352e4e88d4994be26b26a3c6c10bad35162cd879b1099350e52f8a289a83294c4ceca2512e924e64ce8939089d34fe26585da9a7b24dc526497994ae25e269dca4d149e274a69cc6d50ca525ee52c897a9a6f0f641d44d35866634ce23083a89a630c04238493992722752416c82d089134be2c988489a5b0edc4504d2b9362092c694c9391339349e36985310cb134961b783369a4720144614d2189a2177268fca4b1a3b297c52e4d1b86ce0cca68cc36f1a2f108419b4d158c0e1b2c2eb4d138dae1772688c6070bad343e33f8652936b24f44da4d0d870a0c041364d0b900a2302684c3e900cd341e52f89ad063134161b48334927724ec5014d038b6a28b65168a471401340618c8cff940633f651289b299f727a467cca5f13f933de3968cf5997226c2534ca6b14d133ce36a85dc99e3198445049bd8b261c824c9ca49132524fe49f89bc99df20143a54ced803e007418c4ceb8996338a674c4ab0a19339e52984e313df24ec4f74ce589961d22671c6090bb13386402884a998b33144d64cdf86da0cd266ec7830e95336e26587870e9133661de8314946726ac5358a3299af124c3964ccf8af2333a66ac81b0af2021a669c28f0f79334611187890e9128d65358a34999f0b6c0434ccd91fa2302665c27f075533264058cc791ee2302662ca5f1495330e5ac80b9172d33062178cbf8dbe232265ec1470ca532ee20c83a8997324e45164cb78bbe175463d4cb5926a27f42d94cab800607c46554cb38d1a019a658c8f5118925564aa894980a624b64968948924f249c0014caf8a661eea656c0031957014c4938a57128d32a62988ca78db2193a652c3d30751328e26585d4991b216c5cb8859181e213c62488fb191a0d545f24ca189262fea64fc8cf11aa312c4278c48993b14b42424c9b9182232445183a50ca532660018073125629644aa4c9792aa01ca64ac129015a02aa649c7d1188d324649b8a60991f12043da4c8d91f2232c47b8c4710ce310c4348c2110ae31043b2888310d6177c2fc85fd17662fec5ac84cb191703a42ec4c8984521d22643c355175132166428c210bfe2fda642c5eb0bde2fea641cc8117520d545c44c8186860d245c64c7f98fa315462f875118d931f663e8c4f0eb2314a63ec7530eca317263dcc7b18fa302c2f58c0e98fb17d42f28c2098f7306461585e1189131e60a4800500cd) (q (ReplayFast.packedGroup 6 0x368c58e8e57122e2c0458a888510aa2c241e380b906a63a945308a4f135e0c4c71381df1c1a2c1249bc353126e3a92724c975167a015402c8e3390a61aa2703c7571c4927ae52789ea92eb2c844ba8dd899d318246514a5d906a1ed24bac975167238b452e8d0b1b8929765a08ce91652238c52e4ce992ea2ce471689031d1529764ba8b391cf629724ecc0130152276252ece2d12ea2ce45a08b2900aa01643548ce91c0e292c52f8a5d0cb623244608905162a34b4588842b1b9133a64ba8b390132025c3a78ce91bce2cc2674c7530ebe2cb458c860919d1381e4358867161a2cc440288c908422c5472888830bbe17fc6518b1892eb1a844ba86891682399c6ec886716621a844ba86890cfe20a443c8e2d101e29344648deb124925d66e28e07114638b44ba8929149a3762703cb1d12ea177c02a80590cb62d04354860f0c262c645808e071c662c22703c77111c20d6c05c8dd19ba2220a526c80f118125d66e28dc91c5a175c0748b0101de03642ea8a4d16822384724887914f62ad432d84cb09a22c6400b8605045e381c4418a4b14a6297c5128a5d12ea1f0459a8e3316123954588828f03ba39a45848b1d10c602e40fd8101007a2c12719c85f1cbd381e19d8e3306c62c2458281f91c0d293672486a11c5a196c341868916522c742fa88ed1d1a29345278a1f1d0d3a8e03a8ab501e63a4e05483a89d0f23b4432886b10ce175c2ea8b45161a2cc42658e8701d22c6458a8b010b1206b437f4e8d8bea220c432886b0bae2d145868e8701d23a4a724c7711c922c62350ce2d0132025402a80591d1a3aac35086a71d2e3a8c75cce0f1689342e47b8d0a9d6f371459e4eab90b23aaa75ac80f1cc938fe2f48e3e9d67026404b87c7108e1ff459a4eab9c5a0264746809500aa0164352872316823aac5968853167a21945a28eb1920639ca757c9131ce53ab611187469a3f34b468f88829d57015402c885710ba1a9a674c74f0ebe33a2754c60511053a9e434886f167a23fc5a24ce999d22c62752c3c71141392604c80930e9e1d64724850a99d302640498ce8948b291c5224ea392121c8a750c58909c13a666bd85ae9d2f23e43914e8d9c5a015402c8e8d0dd21c3c74b8b211b46181c59e86a70e1e38b474c8e9f90ae2cb274ec0b919fb16cc501ca0319fa0c5a74dc4870b5d3a664338b3110ca2d144608a29900a203c5144e979d1a016402a8869167a187442786a69d2b0ecc18b495792ae01ca749cb0106c22c52748c8051d1f10844634e8d80aa01642dd86a09adb026404b8d6c9d1739ec4604e89921e2122743ce851b9135360d688f10df235344414e8591f6365a511ca2514453a0e009814713b13a063ff88c89cff1ecc29b4e7d90d62cf273dc8051b8939e64808097012a108473bc37308e139d61d888a09cab0ef44504e239c462cd2716ce551642377c4298e2c9ce71f4459c4e71914207bc737ca67136a0c52736c8250f6939ae3da82929cd3217472f4e678f822cd2732c7bf1669395672a8b451c5a398e4328e6190a62cf272fc7d1165939761e38e5b8df2228472ccd1d1439395e04a809301d20de40924e559c5a016402a86cb0daa21643524dcd812e025447d8dcc9ca723b42c485ff0de9394604a809306760d241b08b0d160203a430681249c5f03a46c84e2d80b201547168e2f0d961b543504e4f8f02212a726c8711689392e3bd88249c93132c5984e478bee39160d686f89c8702e418c4e418be638fe2c486f49c5f38bc6ec8e3d909e2cf24dbca4f136d38ee0f7831519ea335a71cc3190b561cb271bc0e906e20492719c09501260cec1ad8e329c6b03a45804e33960238c607481249c5f38b402c80550d521b043534e2d9642386c02c80551c5a1aa436286a69c5b2c844278dde9c571dec7144113822e044c0554e2990e62cc26a6cd4d1499389e427885116822cb41e381ef062538960f7872c9c471ffc4244e218d8a1c8270fc4930b5d387604b809306ee36ca70dc86f168938661bb83349c2f375c59e4e15834a1bf2709c22f0e99384611787489c1f219459e49d98a6e196249ec93d13b1383604b809306ee09ba705c86b161a219c598833b06be381c5824e0991962302703c097012608a4132423d847a1122702c36b1b91380e33885b29c03124c2da4de98f0237a26ffc1a9016a03fa6fec003132224ae52c892a9bf306ac4aac95500e537d615282a108a1375604b809506aa0d0c6ea8b149b7f02d418b49ad817216d249ac3b3089524a62ef8929109e2cf44d68b15126a3712670c35507660c52514cdbf166924d64278b3d10ae2cb449a874f0eca2ce46ec8099012e23dc6704935966a215c5968859163a216c584884f167a026404b8865168a37d4525893514521efc59c8df911ee21326fac85b1612213c59e83551106232c6fa4dfb84520ce26fac3550132025c44188d911de219c5a28b39166237064028848935b24a442c8b1d10ae2cb442d8b09109e2cf42ef8dc1076222944d68dd8928f251c02949ad935a37ac46149ad9bea292c49a89ac9beb37d46f588c510ce21a45988b21100a1b2c59c88ed1651373e04c80970e9e1d946e749ad812e02544d68deb08e20cec18b8315017207bc58083831609370659a8dc1125137e63a787830f0a2c645828df783de335a6f9c099012e21326e0cdc1109e) (ReplayFast.packedGroup 6 0x11a024c023009101060458040807f022c01f40438116010a020c02b008100fe015803e808700ac021408794ea021a007c00f010d003600680868017002c043401795e2005a559cad9002d29c656a801694d72b3400b4a5f958a005a52ccaf9002d295e570801694932bd400b4a4795fa005a520caed002d2896568801694332b0400b4a139572005a507cae9002d2836572801693e72af400b49dd9592005a4edcadd002d273655a8016938b2acc00b407d80fa005a03dc07b002d00e601c8016806f00dc00b40338066005a4dfca71002d01fe03f8016806b00d400b4053939a014a001c9cd000501ce50c8072929b29044a64933948224ca498ca41126124be524892e931729244c54969949225a24b0ca4912c12516524894492bf29644af49a394ae268a4c7ca57131d259652b896492b3297c4ac40a394be028a4c4ca5f141d261e52f89be92a329ac4a8498594d628324bbc9db138925764ed897688fb289423e495b944a284a0eaca4703a9159e4f9856688fb277423e41d5931207524acc98703a925464c281d481472574051407392b601ca4a6c95900e5014e4a880529297252c0294933929a014a001c933000524c64988002925f24bc0014e3b8ede38ea6d4c00f1b513b5601c8ed49bff0d4c6ff4d35885634d2786c3891e191a7601c869c9eaf0dc47664d6d91ee35b26ccc9051b31375619d8dd499ab00e466a42ed811e0bb2175c08f05d506be04681ae836702340d941b1811a06c2646c8f9191902f600e80bc817f007405f41f5803e07d20f9c01f03e5037e01680de81bb00b406e421b805e086a10ec02f043912fe01884be897b00c425e44978042125a020c01b008100fe00d803e8b1b02442c6458b8122162a021c01b00853c261568f089ea7025c7a94e578c32395a6b8c0391ae136ae0148daa9c3b1e2470e4da78052369a2d1c0990b45136601c84d889ab00e426a44d78072135a259c0290965012e019804a8b3b02642ce45a1813216822cfc0990b3d033e01280ce81a7009406940d1804a034206ac02501a90c1604b83048607025c1814309812e0c22185c0970615327e46d8c9e838b02540e241cb812a072a023c033008d073604a81cc809300cc02441c7812a071a667c039199d03ce01a80f281eb00d407a40f7806a03da11bc037046d08ce01b823281f300d407c44af805212ba06bc02501ad0c1e04b8306841b009c10641c9812a072211cc037047108d601b8234896b00a425a44b1805212c225bc029096d082e013820a840f009c1034209804e0822102c02704093bde04a8ef69e1700947854e698aa239a21fac02907e93d5630885d49ea70aac1834f51835a0d4c2254f4f82ee1aa47a6c06507f53d2e298864e9e9314c43dd4f4789a61d327a2c5310f693d0e2bd856d10953d06422856f10993cfe29888110f693cf6298857c9473291c51c4f3b8996183c2814f39808a049a79bc87518253cd6100826e949f0c544d7ca4f135d3cce0b2846c9e63065c1d44f2f8b321c82796c287074d3cae269857c92a7254c0394f298d9e231a793c6cb118912660d086fe88ef1394273847709313c9633a83cf11413c8e05a83cf062d3c862b887b4929f014c50c894e9e3f18d42eb4f1d8cc2303278dc87718151c5638a884c9e3306442384f179dc63042504cd1d141124ae49580029e2b196c327492d80a624b44d349e194922782789c28d074d3c460ef87369e1f02b418b4f0d8f3a18a444b4f0b814e059c06a4f0983b2082a783c04502393c160ed83a69e07203c4644f0190e22eb277fc7c718293bf63ce8615112d3bee14783a69df31b544644ef7831605940e34ef590da304a779c30110893bc648b8eef8f3a225a776cc171dca306a775c52f0f693ba668e8a429dcf0b443db4ee58fa23042771c7d1182d3b8611483309dbf3b7c4388877185d3b7e5d7886f17813b765d3887717913b6e434886b175d3b66631886f184910e61178338886f10e404084369daf298450f86751142056c37c4ed589aa15ac2bc88468d3b10a4667469b8d3a1a6c0334ed38d2e1a64033445788c2115c19843f180c601941f84ed1833a10ea767c5e10b5d3b3620f80e506653b2e5e983b717d53b264758ea493fb297c4fe85ae99f700f42d78cfb09c5353e01b8d4e9d8f2034762c42d11853b0e2f98e1e9d8307bc75fc49314593af621988c49d770b344224eab859a2122746c4330dbe2312745caf5010d3a1e0cc85dc92a7295c4a94e69890214da733c8c91182106c4924a3f94ae28fa730ca2b167a21a4350496b80e603744ac8a4112d528b62d78a2d0e59397e21583388ea31d4424984e11c6733ec2d74e2991ea2302515c6a11c52015402c8a2b109e38ca728c28f0f75386e4078e1a9c9b1ff44234a2b94561a847168e0d1c3539266b285ae93ff293c4ff4e278a661ed2706c8ff1499368e3e88b40945724a4350884f1c1a368c5154e0d9c5a026404a805500b23832515cb35109e28aa6d1c8fd1c3528ae59c87c1168125d65278a2a8d4325d459e884f0d4125c652789708d4325d459e8e2d0132025402a80591b461a844658e0d8e4638ca6d1c975167a2c8402a80590c16184435446a18d4225d473046a19c5a25d459e86a1161a026404a805500b21aa439188ff1c991a865a08b2112ea2cf43508e2d0cb63924374867f0c22))) (q (q (ReplayFast.packedGroup 6 0x214460850c985660c12863c7c118cd3fc60e18ff092ef25dc5334ff186e23fc26e1c3531b854316276847f0961430e3df8c26a1831efc5dc50bf890615c426a50bd8d9a1b2480450bb805600bc57181ef049542e604a80990d421c8280ed01d03de2caa85bc1c306e211b285ac17f036538b685a8095013238b43924e378386184c71b50b5812a026439150b3849e092c15e82eca163014c4fc5039877640e2857c7bf18a942b633285aea1570d641a88beea1530ecc7eb50a78c1e328a852c7d9214a1f5c4a350a58cea0f044504ed7943e3b5c3398946a1470d740d6844ea143185c7f0509f89021544258509d8fa2316284dce590df542668218e54a12f25144a541838dea060c37f50958356058437c50938f7e31aa848c7d11881423e6488e54a11b0d5c6e1508b8fa22d6a844ce551cb21bd27c5c0911f15421e3e88c4ea10b0d4c80a50838f0e355a840c615194541fe4c28a1aa0fb10147e2c3b31f8941ee2b88536a0df41bc32750738cc641ca83cc7bf18cd41de202907587663d42839c12d0c7d41c601e84e2a0df065c32b506d835e25344c1506b8dfa151437c506984621d32833cfe116b9419628787b4a0c708ac198506182ce029c067505f930e274282ec77d1aad416e0f083189b7f0eec6df5059872e415e13887b6a0ab177c2fa8c7b1fc22d8a1dfc3bf053e0e5a7dcc7f51f7105e60628178a0a7210c3da90518a9e1672827c4890b5d41361db81ad0895412e584800b001e003450c4f1d8cde3c7250ac7570e5919ee33d89331429412600689f2a08f027c05e5045801a2922821ca651fb7288c37c46738ce63f6a820c0e9024540fe4d9899d020140f618a83b920770784656503981760c6a81bc6191fc140d605985b29257254c4958c96a06702dc08250318f06355a495c947091a24aa050c0a101bd40be4d9899d127626c44f680b90bee00f42498e1f1b3e1bc4273502d92a6325c4ab892f128e3ffc246502b83b60a42814c3870c32225c7ab80e90bae176419983350da61d0420e800d0469085605d80b3128e252c4938945042a0104125501587664052813cbf307fe2f02812c0e92041408e80f822f0bba1b4c80450218c2e132c2ec501f845e134c804501d8116023c127501b8252194a80cc953192e251c7ff84950b61123624685ae9caf2c345808e571641405e24985b0a02b02e47a890139a960c5a808c2850f6d403e1d981a7089540361dd900b81760c5a804c00f001600da803c03d09cd40163df8c6ca00715cc73450018ffa1d127ffc6710cda25227fec49313fe16ba7fdc3571ff302e46808fee9fef19b47ed4ff58ede335a7f9ce4116c13fc607481209fdf17dc6ee4fed81722d1a7f5c54b12913fa60748cea9fcf2cbc57389549fcb15dc7ab86e29fc718347f0c0e90bad3a560568e9493bf15fc42441a5834a254c4ef4fdf83be33827eec65f1fb7161437a4fd9848211227ebc2e908913f561b88fd381d20cca1dcc3b91fa307ac18a4fcf849e09340e8821c9f9b0ba45594fcb9ae616ba7e4c9c1142236f41cb4fc79f8e303c2f18bfa9f8f17842f48bf49f8b0ba41a884489f8715e426a4fc190ee2eea7dfc77b0e893ef625284849f7715ac2ce4fb985c220ca7dbc411081e25527dac13119593ece048808d0df92c966208c230d5a30ca4f1cb25001e002c00689da8007125c00189e29f631efc6374faf983a21bc6054fad90de307a7d5cc591f5321bc6114fa7835e24cc4c14fa5892a16ba7d1cb950d5a2e4a7d0cc0f181a1ab46054f9f984e203c6124f9d8cba16ca7cdc9ff14213e667cc835f06aa2da27cccb6f06b22e321a6cf99069a0d645c44f9996d20d0c5b54f9787662b227cacf951f2e30c435e8c209f2f1ac435a8c1e9f2b313461786ad187d3e4e14087b89f2331243308c3a9f1f1b7436f800e9f1b15b42bb850a9f17161c2c1895489f313e427e88469f1328343e38a409f0f2ee43e38bb49f0b065c0a54f8386c600f41274f8198b21db45c34f7f85aa0b640ee4f7d845a1d327bdc28f0f6d3de62b987b49eef1e0c3a24f758aee15cc2424f73807200d42ec40f7833603da7b8c56d0b453dbe0d686fa9edb21c44368bb69ed710142068ba89ed3065c0a44f6798d61f1c62c4f6590e22e9a69bcd3718ca1f1c6294f6398c63d8643a8bc09ebf15ec41280810dc93d7603f807b0dc93d6e0cd80f49eb312742824ae195ea2b827a9c7690ee63152025c09300953c267848b6b068e2d1a784c35d068a2d2a69bc7c10fa2314257acaf5184217c45ac4afd81de0cca57cc2ab0f6d2bd62f5860316a92bc652b85eb15252bb64ed866114ad2ba63e88b9895cb1d1c3a684f50f4d2b866248c2b0bda2d8a56ec06302912b6601c80370e992aae0ec8aaa95ab2d241bc8b8895a307bc66c4acd8c8e1ed2564c35103de0c52562c3ff068a1122560c4a5157b14cc2424ab3835a0d742284aab855a081200bcaa3002d2a4e5488ab294e32a345384a6b951229aa52fca8514bd29665558a5894af2a5452b4a49954e2922523caaf148d29065508a40944b2a2c5124a1995022862509ca7d1425283e54e8a0e941b2a6450649f394fe27ca4eeca8713b9276e54989da9573105469b408794f6021a4e6ca7b1399271653c89c48067008c01949bf803226fa55ac0271e1129d61648f528097008c02540478046) (ReplayFast.packedGroup 6 0x8f28f1c32706620ce4074838e847b10ac54383b3047a33828f0c90523bf108446151a58bbe0024003800515222bc42f891a514f9477616282bd0891476e2b0858ca3b31bfc2b1858aa39f122465646a580b6017c35286490db61b648e48086950b19bc4504327864e2a04542886b23b1459e3679166a297002400380050bfa179453e8a93239e1b2c8a551d990aa2a9a8c5c6671141444e33385b2864f2a141939112a2b70ba48a8c58910653f461e18fd0a29f0f0c18a913f85421122890c8eb0cde3952193d13f14fa2a140048007000a462c19351158ffe2492193c327227e29f40738023004a047c02d9151224244528a6c05b004a008c306811f222b44542eb4327950a0c9c8a74e718f0a1d1a193d13f14fa45448908327000a002400386d513b62a545428a89067a4764546865d22b62a9c30c884f10a2453452c8a99071223ac1e38e7113e5476602d8029004a017c30688590d4a171a8ebc28d075d47564338a48a3a723c48e2c84f154d0c9e19391c51509474684b803ea38b21ac43a8aa7153a45fc7144327a2a2448402d81c9227e29f4542830d00ba0024003800514b20fec8e28327231718648c549b79292259a193d151224244fc53e8a85004a008c0048007000a453408f80d92316454454483c722422a54475913f14fa2a140048007000a214c1c48a8d13e619bc764833d14c2299c4d789b7127a0c5411e8326a297455c4605121a2962abc0028009000e448454986cb227e29f48e78a8510d621d45538a9d11fe23048bfc81922fd47168a88a89150a01740048007000a0ff41ff89dd074e471446451cf8c26009401181b901ce047a8e6c9d11a3a3a928e5c2db08794726146842d075d471e1e388d3089140ee0f5903aa0170f148054935867a0ffc49a51c585aa021c40a8292a2db00a4011879b22d9470e01480250b8d44fe5428009000e001489f918aa38300a401286070b8d46fe1358a7e83a30744656513f950a4544544833d0012001c002913f152a213c52c91bb237b214c53851bb878e02e433785f719f946e616a83aea27f2a1489f9112940702e42f38a031bb944fe07d8009000e00143088853151a46e432d884f14b2199c89f89daa37345445448005000e00244278a59078e2a1419e80b9062e26cc49d91b910a22a628dcc009000e001480b8a250fa22a8c8dbc7972345405e2fd9016a05f02e481751b58f2e44a28d9c5710bb946c68ac9128a337189c8cd51af922a1e5c44b51ad83de3fd28acc79922b146ae119874ca3531fdc4a951a7874e0b4414951a5870643828d1c0290046166c307850ca3431bfc08285890085271e49989c69b13243c6c45151950a45448a7519f800a0024003919d90b229c28cdc38721c146560048007000a184431386231522284c545849322194386012802321c1463e31390e0a2a32a148ca91510846109404386dd22254546002800700124544542918f118546661468086a28723ec8a15195a2a2465454251978f82005a8cac007000a0024460918f9202462a8a8ca850012001c0029151231e462a8c9c1450cb21ecc1d75191808604028c7c4251202231436f9112a1eb02e487a5151950a463c40d9150a31f2a14043881922a30024003800522a146360048007000a196c3278aeca3130b3c182500f8806403a6bdcd7b2311462e4358a48a313196c2d94e3f8d5a38fa8c3c8f91181461630b85d6a3071b1446251818d5a44428bfc81b010d45f6112841d066d45ee2988086a2f30a343db51778f8e2a828bac7fd206145ce4328aaea2e3219c507516f8842348a8acc023004e45628b6c59b0a1945ae3678cc8a2d3230c462880d1016459e3688086a2cb21a4524516390d22a428b0d1411525457e4328a48a2bb068408e515b90d62a128acc30104dd455e406880b010d45563a382cb0605454e3a28749101208ca8a8c875141d453e4388aaea29b016c0128023024e048c07381c8a29721c4542514990da283a817c1ef205e0c628a3c05d0046009c135826f05960c1a703c009000e00143c08799141e381c4f951459a520ba4123514391861b7c36e8423010d45060128023208144fe360865321da351a89ec3c71c7544ee3e88a58a07f40fc18c51278f1a449c54c4ac585d22b1289cc127024606340e451378f7e005a89ac5e1226706b46ee91319ae61be2897c1ef145944b63c384d4a257240446251298fa2005a893c009000e00143cc879713e638ec5455125892a123c65651238fa22a62890c8771509447e4378a90a23b15cc32b511b804a008c0db80e5023944660ca8434a22f047488ac1910391444e43b8a90a22323cc71f510f8f2e14321f7c3ed07de019a4d6c5e7135944362f380b92217280c2da51098b36142a883c47f09b144162cd8724a2070ea415783aea2030ba43b98832a1ff0f2c0d48450a1fb06440e250fb88560e9a87ccb29001a002c52b50f78ca619640bb855300cd32ae0f48caaa1d700c44a490eaa1eb0ef43338cfca1e71b74878c819119143be4838f26a1db064c07950eb8aca062464b50e984520ddc13550e7815e0c5a527c3c706a6293a872c795008a1422871c00d001e00d2870c1c3024d437e2578736a1bb1ff43a350db8b321c9286cc1c306e2049a86bc47f095d435617f8848a1a7331418b50d183a60a7413e50cf8eca2dea866c8532197)) (q (ReplayFast.packedGroup 6 0x1489c916489770c9c25d922d155e10ac47b8333118623140cd9156a47b164c42151ef864e0024003800501b203a48f78a12a47706b407f44bb897648b455744bb800a001c0048a59227229245768a8d064e10ac25d922f152a292c3378d1d1ce948b60048005000e44e48af51bf81ca021a25dc90322cd08560048007000a44e45248027004a085454083230762484454c885b14b21f1c5208aed151a484454c911b0e9e220c5258d1d0fa22a8c450866f152a12360048007000a219c4348865153a2a4c55786cb1206293210ad11b0012001c002913914921d3c4418a5113da34a45258d4919f2350c9088a9915da2a345448a73003246fc551821514fe1e6c3c28a8b141e124c66b82a703d235dc05980b9017612ec2a3854d091a139c4938941007d12ee53c8a73003225244a38943124e00fc25d84e2842b1d3c9088a990012001c00281ef244228943c18a0f142a12542479211153207bc53c8a7300320c647e880b9042948869088df7153146fe88d8009000e001489c8a490e9e220c5288d29149635249088a9915120c9c8df89f303de0ba47cb824713ba083c198842b22e546fe4148009000e001489c8a4922e20c9c02e8023004e488289cc009000e00148f49139152a001c0028009237e448e4899123002d46fe88d8a8915da2a3489c8a95000e0014004885514320f1c9088a99232a001c002800910aa28641e388972246449c5515167864e10ac4618331118a0b648b35139800e0014004885514320c9c9088a9915da2a3401280230dd246fc557923b14fa452489c8629245a2a44545811d092603944278a590cde3b3c4ff8a610fa2395455189dd11fa455c65f523b800e0014004885514322bb45468a89223648e68dd91e8a4673d6c46251bf800e001400491bf23d3213c52c51c1834e255289cc05b004a008c89c51bf800e0014004885514322bb45468a89223621bc54991492376284a576c85315d932fe21588c295db484454c8007000a00244308a191512446c5248aed237e470432d869314b2372c5308d3d1106219c432874f0eca2a745578cbf154546fe0048005000e3d468b18a4895db00240028007149247a45098a89152a2bb400380050012218450c911b24222a641938333066a0ff442c8a59078e3d444e98d3d1106219c3b68a9d045229fa576ca950012001400391e91426218450c8a892236484454c83270046009c57683fd065e216452c83c71ea2274c69e88830e9e1db48df4aed864e0014004800710c247a44348a9301e2284c9178aed2463216452c518d91ee2312576ca4b1a3a001c002800914322a2402e805b11320fec8c68aed1b9548be88d921115320c9c44188670eda2a747708a7ea31b0f1c54a92111532002400380051496295468e893d0f8e3d44520922f13ba0e9c14680870a621b4c8c68ea4a45f016c0028391080a34b40a48aaf0cb634e28f4d1e90c1a458a916c32700b6043c0e4818f066547a6193914122c5448e90891229217484454c8009000e0014485913aa29347a4193511b8012001c002922d154e215450c911b155e48bc5098357229148be88d8aaf245a2a9c19d83270012001c002886f152647a630c9140a29329fc9179148a237001c0028009067648b455388551432446c544835106a629fc53e922f141e44ac193805b004a008c21991e9065e04749198122a3d30174011802704ca09ac3cc9208a2570c9c19980e923d5446e19d922d154e0c9c2108901066644ac88d80e924622a42895c3270842001c002800910aa28645098357225629fa8bfc00722fe47a291bc57b010d48d6249866f0b5d48ce31381c8a2570024002800706760c9c7708a0f225647aa8f3c8fd23cd44ae193833b066208941998007000a002442a8a1901d203c4509808706a61b748958a6aa46321cc54e917f118548be1938023004e43a63c490e8a45b0cec193805d0046009c4338a9d245a48bc53f822904ca09ac166878524520c1a917d22d064e0024003800506be488c535522d864e219c54e833b0012001c0028ee1066627cc1b18a7d10d203a45495199a42e4662915ca7f24530c9c4338865153a2abc913c4211dc12a161d88a84a2bb0c9c012802307fa0cbc8ae844ca44b0c9c911c42122e548861148ee12412099290fca8110b644ea90ec64f243715ec3da5217902a1b644645211a4220024003800510a22924193886710d2219454e8a93155e485c19c80f122fe48663a685d31191485e0028009000e214452488691526219c54e921110ca2abc87983270462021c36f921581e22324909c7430bb948460048007000a2144524832710ce21a44328a9d15262abc2188433010e45fc907c4d30dba48363a6920b865e1772904c2cd060d481e46488351189481655784211e4d480e1b880e91ac5480607486131a8d47fe21588c8a3fb1de439b4cbf864e20143a382311b0a021c2198cbea3f724148b751f9886210cc04351f791960c9c0048007000a23bc46a88ed14d62abc54a8e850842459c36886cb11860b64198833906e203d28fac32700b638a446282db104210cc2b781c50e4547ce21591eca3e30b5c11a51ef835a02e407f51ed90da2aba8f5c873152147a616c8234a3cf24048a351e59a3a27428f1c235067108f61868a55127a292c6a48a890012001c00289f310f20c9c10791e307fa) (ReplayFast.packedGroup 6 0x17e02f91eaa2bb484454c81ef0eae00a40118009000e0014427888f14b20f1c18989b11972335c3e88a25154644ee2cd910e9543002400380050cde29ee4308a7080bf017c8f6408783de341a02fcaa100be0c9c9088a990012001c00289f30eae457454487392236017421586d5223e2314464915722fe005c19c80e9142644ec54a917114f60ec487d82d5010e485c1495171a236484454c8009000e00144e98d3d11062a9c3e888f514b144ee9088a990012001c00288f92275017e55083270012001c00289f3004e017c8b88a8098f31c3c3294a7b8012001c00289f3035a2acc22582e907fa2a8c88f91571191017e8ae8a89150e468c193921115321d5c013911b14f6017402d8009000e017c0028f971366352449d8a4b11062a9c1bc885314262a3405c8e3b144a185443685b3155e196c36a86530bae064c63c4aa18012001c00280272236276c55091bea3470ecc8d18a80a37f2a1c1938009000e00144338aa706da0de44298a1914262a348d8d0f523d1468e0048007000a0edc42d8a5895430c9c8f9800500b61ce488f814b0012001c4ed9211153227cc3ab802722360c9c8d18a19154226cc6a4893b1496220c553837910a6284c54680b9222647a28d1c0050012001c013832722e30db48ea4aa18012001c00289f3004e446c9088a99064e07bc550837910a6284c54680b90626457e1d883a8a2bb009c1938009000e00141b991d4a23f0c9c003808101e2478a550c009000e00148ea4a8581e20ce210ac3cf016a0c4a013c215064e2a145508aaf08420ccc1988027223e44ae46188c5033645fa88fd211153200240038005120a44a2013c327042a2a8455784210666009c002911f154e1e748f38f0d1dfa48ca88fd229042938969088a990012001c00291b095432a149088a990012001c0028aa12251381e89582349543009c10a8009000e00148af91af0c2a447a542c2150012001c0028a59091a2abc427915e891b0c9c2108e85091a066c199448d864e108474288fb0662230c16c9236804f00240038005154229248b18a8b1c0e2a3488d848d0e9e00240038005154229244418a4b042a0c9c712914122e60024002800714260c9c02d842106660cc4078915d152a071c0138a5911f6230c238825b22fd009e68e8cf924222a640128009000e0014013866f150a405c19180b9143145761939139884243ba712ce070012001c0028aa1149208541938e25066603a431a886521de2aba895c2d91dcd38960048007000a292491282149c0f446c246874f0012001c0028aa11492220c5258d1d042a0c9c712922322560024002800714920c9c19985cf22e60c9c19892111c0d44ae00380050012218450c83272386196c42c8a591caa277420a8d63066203c400280070012216452c91c30cb6484454c805b11420ec43e383a9074e29040a586490c960b442ea87b50af2021a7a8d12b064d38960048007000a2a847a8461f8c3e4382703c8c51192241439f879e9543123454582150012001c00284bb237a2a549089139153112ee9088a99000e0014004885514322a2c8cd8a1310a62a3424980b91a060024002800710aa28644298a8d24222a642498e0709751236545821524222a640048007000a1234553885514322a844f9876f10a62a34249915d152a466c50980b91c4a16d28aed211153208544298a8d2273124c00280070012213c52c885514322a844f981ef0ede19bc5164e25940232e47124aa1a4222a640048007000a456425dc017109e44ea246c2152456446c9088a9915161dac4418a4b1a3a00940048007000a009c25d8aa11502216c191886114b22a3454287c7152a12345204aa1951612ec88d921115321dac4418a511a52292c6a182151c4a484454c81ef15161dac1938009000e001489c8aa10f8e29644878867153a48941998331041e08c412382df1e8211c40c68086a2730014004800724222a64545849314e21dac8b88a8b064e00243fe90010e8e083c123824b05be00f476a8a7d225718348a04e25a422389454c44bba4222a640048007000a005c25d8a710fa248c2576c48b0e5912ee88d921115321dac4418a4b1a86484454c8009000e00143e88a5910b637dc50c4215a4222a640048007000a12ec00b8215151644ac90f42159512002400380052272292410a84bb002e451c4f9911b24222a643b2888314a2291452a893d245a2abc8b18009000e001400b82e90052008c02f8aed0a0e14242bf860f0c2e440454a85a114261f94851856d07fa2322576c009000e00142659170897712ec5438a89000e001400491a314320ecc89c8a4924222a645768a8d22360c9c8958a2522ba47e491783330662292c6a48f97062e29fc05c8225237e29f28fcc007000a002489c8a4922e647be8fc8326a347017402d8025004e0c8c42d83f6a2bb08540048007000a44e452480290046164428384c722c512ee10a8029004a008c0048007000a009c25d8323143248fc549912b144a468c54a91ef22ba16442638506a3df00240038005227229245768a8d1512446c193922f0666294c4ce91eea2bb0c9c2148427010d44ae10a8009000e001489c8a4915da2a34544911b24222a641938023004e1dac2498883149629546a1893d244229fc135822904de283c16f8cd71aee02e41888a7d22ba44aa91fc009000e)))) (q (q (ReplayFast.packedGroup 6 0x292454685fd0bca29f48208a92804f00642ef8009000e0014013833b0ac22a9c4858a7d10a62a3432185ef144a2a548708a8906a229fc8b6879d228d242e4858a910ac22a9c0048007000a179c8de490b8ac22a9c19d85df0012001c002885322922a3450986430bde0d5c1a98a25152a29fc7788a6a8ac30cec2ef8327004a008c0048007000a0d541ac835b14d629fc53e90412349009e00c85df064e00a401280230012001c00280270ac229242fc85fd0bea17945128a7d152a2a4c074811f12162a7426585db0e161412485c009000e00148ea8561804e00642ef83270012001c00285ef152a158453f83770c8628948b6879d002e451c48588968bdf0c9c0048007000a17dc2f08a7d15260de48a44561804e484454c80190bbe002400380050ac2213c52c85ef112e190c8da8a248c87177c1938009000e00142fd85e322c229f22f7c009000e00148914561804e00641938009000e00141bc837314262a242fd85e7017228945498cef22ba283a013c019000a00240038a7113b6216452c85df24222a6419387d11546009c0f78a7f22da2a2c4298a490bde18145498a7d06ea3d42013c005000e002400c8a7110b229640138a410bbe470c3218561155d187e4ed83270012001c0028853149217c453e83710c3d276e1938009000e001454a885314922bc43018a7d1ea203a41b8914c8c87196c9088a9911321f445518643150e1a968478cd88c871ffc193842b1186232448186a48ac3219402fc853154d009e9088a990012001c00287c7246100661938009000e0014013801914fa0de4524805f22e508f6409917880bf0014004800724222a641938027003229f41b58a1906ea27cc0f7837115120de4524911b0eda220c5258d4919c2277402f8a9d00ba016c215823d1546201469188c911ee29641fd90fb1abe3e140cb9177064e10ac8cc423d800a0024003921115320c9c013801914fa0dac50c837513e607bc1b88a8906f2292488d876d1106294469482e9048e08f48b1423f901e230a00cc9db0031036e47b88c28033036c540801910c22a34002800700122964013832722360db4524921115320da44f9876d1106292c67c87c7113e290470f856114490066002800700122964321911b004e0c9c06d8a8106da29249088a9906d227cc3b6888314aa24f452889ed06ce2a2453c80190f8e29048bd823f21fe2acc3e887db0e5615844a48a8b154327dc01e900723b6138a2b0c05f153a0c9c01380db15020da41b39211153201743e88aa30ffa1e0c8aa9190847f0024003800514b2009c19380db15020d9c544921115320da44f987c71482017c54e82df05d22a8c3fe823f2322289211fc009000e001452c8027064e036c54083671512446c1b68a4924222a641b489f30eda220c174917b047e29444f6872b200e138c2b08a7b24222a643ed8643223600240038005004e0c9c06d8a8106da29241b489f30eda220c5258d1d14f200644508aa10cf242c42c6517b80be2a740048007000a2964013832701b62a0488d836d1492484454c836913e61db44418a4b0f8e29045288d291a861f4455187fd22f60b7c39691911516124c53d5191a23600240038005004e0c9c06d8a8106da29249088a9906d227cc3b6888314a6288c1b38a8900be2a743c188470afe166c54a81ad15421bfa8bdd21115321db40048007000a3e0c1238a25041e3632321c009000e00149088a990c86276e06d885b1501190e3ee8a5881b70014004800701b629c407d864313b648c26bbc19301e9276e220830d00be2a744ed80269a0f1d9444149dba4222a641938009000e00143e887c7154629043fe89db1a031e146b049db90a60e3a321c0050012001c9088a99064e009c88d8a6b06e60dbc52489f30eda07bc4418a4b1a920c540048007000a036c5388009000e00145359231223600240038005004e0c9c1b98a4924222a641b789f30eda220c52589891a92017c54e8ad113ba10540028009000e484454c8ad113ba0ec444f87d10f8e2a8c52083a9074e1ff4094828d0f6a143c32189db028a45ea06dd2111532009c88d83270012001c00280db14d60dcc1b78a4913e61db4539c883149635246dc40db8172484454c830d01f6017c54e8027223600a40118009000e001422080db078646fc4d88d49148a34a44e88a4b14e627cc1c782e51566340c54a8a250c461e1c286857f0b3635dc00b40db8172484454c911b01b607bc68080b91a0e16d2681c4931a0646b2683c0db0882009c18680fb04760e3c44780b924222a6488d80db03de017c54e8441004e0c3407d823b071e00240028007092628943c38d071486266401480230a1a15fc6bb8aa30b3648e454a4d77a4222a640f7805f153a446c17487691066091c3f2820f0e8d33be3c380290046132c30a850881b7017c54e911b14fe29cc5258a53133a036a539c009000e0014193802706ee292402f8a9d0452446c9088a99110621a43a787650ed62a4c4328aa3144a132c6778aae81b729fc05c9211153229e401480230012001c00c80051a920c6480581e91aee1254249848f1292289406d89430f162a4c02184cb020a14240d6860f1529036e53c8a730032251c4a489271286036c8c851bf878607c4189405f8012001c0028327004e017c1bb91d4a3471b5c2eb517f89ae17728b8ca4f14c1) (q (ReplayFast.packedGroup 6 0x2ca436289e2a29747942255149828e195a711c099012e1f1c71151478ffe2cd26f6c097012a37b28a1c6111c59370604c80971b8142e659086cb217145067598b40a277025c049822906ea09b2895c127024a029407c4cad83d232b2883c50b220e1432893ce731681448e1ef83a6a23f21b45ed511d866a47c4199511b8026034287fc3db07ba019a87bc42d102e2322870d0e10c9e194c29881451d22438e14683a705b61eda870d0e1051a438c32685310752067474850e38f6a195c2bd81451d2143861d6864d0f750f0645087d70782251a85bc5e71bb9423e3e88bb4a0831b5c811c1430ca53cee2cd87830996183c79d90412046423c1fa90b7217a3a44366871d031a176a85ec8070d9215f285bc8090e960b2c423508f99d633a40cd86c91d2220248185023a0822c343c184cb0c1e166c79d90230ab2369c34a8ceb19d2019c0cd87030d923a441798da4a0832c343c184cb0c1e166c811850b20ba36143a488091d221b342ed80e701da011c1118032a04700543a285d50e922024543501f84f21ec230dc59b0c361c6a804c7851f0b089c3a3415b8ce61bd437c858102b625527b9c8fb1ab63c447488f5d8dbe3d4621288c49e2323ec778c81b1da7108c4614e91961a0034005800f14bd38964878e21860221326e9cd6d17e2236463b4d6d919a23945f94d098b3624643924cab8e8e32ac3a24cef898a00e2659c7830ffa40043a38cab898a08bc01c4af180a628f43ef4ad9a23a194a557c5e101762a8c6b985b2954f2c04006800f0016284a551c1ab0ce21be254ec173019d2a666148bc918422f844798fc4952b21dc43a8c24952313f46d54a8d91de180c1b08d0714aa24f483a885b16112a2e6b68dd295130b9c4aa4005800a43da1f7c00507dd2a1e00290bc950300148714a7f800a407a53ec005201129ee002902280fb001403e4a79800a3d7203dc00500f500d6002803480ff001403f4037800a00da4edc0051ee500e600280389217001456c469b800a1a6a321c0051da517be0028d08897700146594067800a019a246c099012a3882193c17702d60eaa0f6c621023d078e2a8853480b705a40a44027855a0a42012c171038d008e24a848f195500660f681e31959002605c835b1e220c4a003c1e9063100160138009000e00148b2884f00320024003800514b2016c54488e511d62a9c54a80230c3a188c54680251515008e00380050012006452c805b151223945538023151646f4012c009000e0014193801914b2016c54488e5154e12341bb89f306da28641bc8a13004a484454c80298172340a011c019000a001c0048a5900b62a244758a9511ca2a9c4748aa30052008c89d448d80320014003800914b2016c54488eb152a239455388e91546215450c848d06a60d4453e8a7f0c4e17ba246c007000a002400c8a5900b62a244728aa710aa286446588eb152a0f1c4298a8d11d22a8c9088a99224e465444b405b800a001c0048a59004a00649088a99064e016c55788cd119e23445538aa3152a214c1b98e2523362a3442a89f31426286405c8d03144a017631191ae80b70c9c0048007000a017400b84bb154e0dcc42a805a80bb123454a832708420064465916880b7123454a83270842009c2e480191196017402d80050666459c1fc846d216e063407a448d864e108400280070012296400c88cb11c6239c5538aa306e64564198912b0665009e00c88cb064e002400380051526009c54a848d1546242c52c88e311d623445538a6b155e0dcc210864322ae230a485c0050012001c5498027152a006448591d31511242e0028009000e2a4c2468aa3004e2a5400c8327109e292446b8aaf1d0a1b7c8ab9142891b009c54a832700320024003800511da239c47988db154e29645358aaf06e61232013c01911960c9c0048007000a009c00b84bb154e213c52c88e9119e481453544bb80320024003800511c247dc52c4027864e00240038005004e29ac25d8a7f06de45649148a488c870c9c20f80f1066512ee0048005000e08ec25d8a4922e6001c0048005004e29ac00c88cb064e1b2c2108643223e455c4634643800e0024002802714d6006446583270d963a4225dc009000a001c193802714d6009400c88cb0c2246dc1b984bb112d009e00c9211153200240038005004e29644728aa710a618448db8a8d10aa2a2c50c83c70bde27cc30fc3511c7517be00c88cb064e15861bb805f8f32225a013c019004e2abc46c91c4804f00644658f2722d647ba012c01911960c9c0048007000a177c0128a7d004e292402f8a9322820dc454488e511de23c446c8a5915462a54557914b233d017e0048007000a009c52480190bca29c48cf8a5911ca187c5354027804a29f42ef801911960c9c0048007000a0de44299149112e213c5468a9114b217843218a95144a43843cb8a8911d2005a012c5df0032232c1938009000e001407d8025151a179c2fd85fd0bee2a4c5128aa7152a33bc8db8017004e29ac4278a59119e4812013c009000e001400b80191196110447488dd14b22abc3658f271c5247d440a91ee804b017c00280070012216452c89db00320c9c2f888e5119a2a4c5359139155d00661938009000e001400c8027150200941b6836b1492284c2fe8a7a804b009c54080190bbe0c9c01280230012001c002885510c2) (ReplayFast.packedGroup 6 0x45cc5a287d11c462ce215fc44b08a20afc17549c98ffe2414379c41b1185015637989c9167245cc5a28b4100aa23f4711405580aa3ada4e4c6f31b45264e3ce850c8de738f46e280558de62c248cc80551632264c3c18e72932738b44c98055163245cc5a280fb0e4e28a44e646f38de645cc5a289c9101e264c58e848d1652015458c80fb0e4e21e41ad89cd0f161e0c5828b3903de46445258d491c8527362468099012601643a28d57098a18bc25a850c93932cd402a89c91631264e02a8b1913262cd44e4d173168a026404b87bf167220143c188469327214c59e80551632465442c8b4122e62d144078f771ce5015602a86f39c5a2cf22b2c07700ae01e402c880f0f6e1ed43a387450906088c81584d5139a14d40a38d3880ab015459c89930aca2c548b98b4511f61efc3798b348acb45cc5a28993091a2ca402a8b3911da16242b2860100ee01d403c81ad06c23aa45298a230dfe1bf435587bf166a203c3db88c907fa2a3458888591936458c58e4993a24e01568b98b450132025c40280551b062c1202ac5651326232c8b98b451bd22cf44828b1506c23aa45288d29149633e447b8b4100aa00f412581ef161227246bfc86116392ac64998963017d27262468b290c0248d24c9d1731b822d122b2d173168a1dac3b38b3d1bd22ce202ac055161a083c2b2874713261e0473e49939672399475a820f22e62d142b2874d1cc201e402c87b50f6e120c26a85350daa385c32946f39bd608fa2b2d17314522d122b1c01509a9086e4278b4080ab45cc5a28a291d6a2c6402a8b3d1c3a2c148b98b451cf22c542468b290c02083c3a38781167223cc8b686ab1c52368a02ad173168a158c58a84211d6a2c6410d803d22f61dac2468b290c02083c19c80d900aa25bc4f48a4b0206464444186f3167213944028d7e80ab086c03c807700ea158c58a820f22e62d14210833106ce412c11d917b1d6a2c643b5887901f635242b28b1100aa11841ec8d23224d01568b98b4508420ce43938e6100ea015403c80591bda43ec1d48e93120a052c07a87a70daa193c3a390b91cfd15962468b2915a240bc5a088591639158e75a8b19043600f411d9173168a45ec3b58879091a2ca4300820f01f611040d688f11d52294c52a899d127a040c06c8339066a0ff4215838f08962c441db919884372c141079173168a086c58a84dd884236b210dc07900ee01d4582919b209645cc5a2917b1d6a2c643b58325091a2ca4300820f0e722ac40448a77035a23c47548a4b14a2294c52a8d431a9227b44ce8a23127a467c19c80d901fe040c6ff80b9163a4694162821b132226544c989c909ba0624209807319c215942b18df51fd6138226ec76b091a2ca40448a770dfa41ac26e894b03e21cb28d2c48d165206b422583c710b22d028cfc48d16520ff421590751621466e8b98b4522f61234594820f012e024c1b4826d06621e141fe842b08422ce45888b1511da464452a893d209a466642d8b40a2f70cec1b18361160a489c58a4eb5841e3ad459e919522e62d146c6917b167146562658dd6a323180c4768d069d6b45cc5a28d8d16721e1c75a8746a2f73ad43a64d8d900a36328b9d1731c1d45de04b809506de1054234517390da2cc4716c84f1c5945b63b7803d06ba06b417485890dfa287c4cd89eb049e1cac8035143891a2ca403b807500f21aac35889e32286194a151c2a3055211428b3c54d0a8e1bfa7f4c48d165217d430185ff163a2c047f48b18a29b25244a18040a28714cc70b50b98a66134449485d49d6708bc753c20d03b9398e1a991ba9c5b2d043e88b390f023aca70bc07500aa385c008828f0291385e03b8057139a051c1484df38906135a496c92d05d5123670b8df3091a398c58e4df3968a3a9c2468b1d1642181c6f94e17891a2c74716861d0c0e385a75cc3cb1caf19e44504ddb8cee12442d7448d9bb62d147078ddb168a123407d86271c5a21c47538e569c9f02540498055024e049405280d49bb712346ed8ea71c9d2a261718a889c9f2c843098df38132025459086a10d961c726edc48d1c5a42e43138dde9457419431e448d891a3ae45a08a2b167a23345a288cb11c22ce46ed85a51c5a17243188df30f1e388c5964df3891a3ae45a08a2b167a232c4708df3167128ae2468ddb1d722d045159167168937764ae81009457232c04c809710e621dc5988b0d1cf22c544748b39100a393a246cddb16023ae45a08099012a01dc03a80792286459c5a2886910ee2cf45868a2b1cf21c842468b150d5645344f18ddd13f627fc4c28a610c7e462c69681290762357c5884ddd8bce377442a8b08a2cf21bc6ed51439d4e376a757c0b90625376e5908ddb167a3abc869c85116593ac67528d6522253abe75c8b411d5e450a6edcddb165a45b46ec8eb91d622d026edc6a11642026404a90d30c1e376c38e50d396322c048b3916d119617f475c8b4100ee01d403c8865168a240c4838b39162a217c3b8904b110602e41e390d2a2db42e46ec516796020d6c42f8b0887930f242244eb9a2ce242447c8eb8a2d314cc3274c898efe32228b3ce3d1bb221a485c51658e9a1d1412e87a6a2c719744f15161854611228aec33904ba0cca8acc1470759455e08b80d69cf7026404b8e7b109142c6858858aa2ab27dc2c5514d80ee01d403c866f0cce))) (q (q (ReplayFast.packedGroup 6 0x273600488c5118633543a189c783360ce2494cbbf109e2ef239acb830452317a2b2c37906ea2dd44348b82891b00246a74099801a29f203cc87906a21ba426d8041049e26646948d4914a221a444185f5062a0f1c03c809910b231848128c2c8133304c8128c7a80f32d4c42c8b6480ef3a64441407598ee00fe4378c2c801301e403a8077091a2ca401f8b2d13fa412c004885710ba2d0458e88eb0cde273404bca611d4902564ae8a048013002459e803f21a5024e3378ff880132c540048b0510d6219c58689c71661002603c807700ea27f48258b15091a2ca404c809706b2159469c8b4111c62cd458e85f5001237943b98094801312345948b35163a19bc11d803f165a292c67c800900af3a6c39b4009966a2c744fe8009163200fc59680990126015c03c81df0e6a0814555850d0a0e005449487b716722c045458b211c36136259ccd4900f201dc03a89fd1c86412a59ac03f10ba2cb2588c66f1d9d27f601f885f16591a8633789fc8acb00fc596800916321df46e24009807e2cb40048d2a80b30cf418a4009801200fc5968099012e37644338b310ef2379a004c009168a00fc59688511c1d002601f8b2d1a56159459a8dc50012136c01f8b2d00b2203c647885d095d159659c803f0aca2cb22d8c1a71bf115963e088571681080e35886610de9002601f8b2d0132025c1018851167a00243b8875f16722cc442388051bb10026101803f165a215c5a0848d1652217458e866f10a22cf42ff88e300f201dc03a885f2096026404b8de5149634746e58b150012025659c884d120a3762004c03f165a215c5a08851167a01e403b807510be412c2468b2911c617fc42e8b1d0cde080c39b8de5149634746e58b151caa2c445298a231a92368c3508b2109b620a43e08e53166a1aac2b28dc70836231400483a7012a2aaa004c03f165a0ec4230800910d62c0458680e90b61371e03b8079168a20943db91430f69159601f8b2d10a22cf442b8b410f822cd46d186a10406136c6e385651bb1371e01f8b2d10a22cf442b8b4110be1f0459a82030e6e2aac3db880f1bb1370601e835d049d368e01f8b2d10a2377a101c03f165a080c5908da31c562cf26d1c2031bad360e21583308407080c59c803f165a1e346e38b3c9aff03a41b58334840700fc59682031a57214459e4b09807a34ac72142038e9e00fc596848d165201dc03a807911da17fc6bf8d3d1106080c8258359160a219c3bf8b308407123459488ed0bfe080c58a888310ce21944358b31168a2c348bd8e351acd080e441803f165a0d541af8b09160a080c7054d7f9bb200fc5968857091a2ca46bf8a1f10f220a401f8b2d168224943e08b351b06394c337885d1639360e3558a4d1b8935fe69c8b410f822cd45308a1f091a2ca4476803f165a01dc03a807910ba217c58e904b0cde390472a86ab1622376420d88c9101e371204ac48d012e02548bb846907063a8c78f4d39807e3a7a546c01302912a2e04c80930c2e14324e6c48d165200fc5968851167a17d4471807900ee01d442f904b0cde27fc69e8de510d221ac3a78b2110ce2c347f78b31160244ec8128b050eee2c624e3c03f165a025c049877f1b6917ae05c8341062d0df61db8ac485d70f1c737421b815a2674082403f807e0df4175821a86fb00fc8b98b4511ea23f48934055a3ca2b1201fc05516022cf44358b0d10d22c84074886716623fa48b98b45007e0df447d8b1511ee2ce44e688cb00ee01d403c85eb06760dac1ba888320962c145258a5103de0ba46a48d2919c2091c588820f1cbd17ae02a8b01167a21ac5868869164203a401f9173168a02540498125125216c603b805706660cd445d842b20561eda1e8c9c707a10df65a087d1007e2cf48b98b451672241458a837d06760d7c1a48b05151a2c321becb3d0bd634e401f8b3916822734465888314960df46bf803f119645cc5a28905162a1f1c59a8a8b00aa2c0459e8d39139a220c52585b11a3a20d43db872700ae228469683b116220a3c1038e05064516c667c80551602123459480ad019a2c7433785b286fb347467c8d4300aa2c0459e85eb1a7200fc5a08b3915162734465879b06fa2c646bf88a10762218458e8cd70926077c2d880ad064535fe2468b290cde35fa2f5c03f16722d045459173168a241458a8b3d00ee01d403c904b06aa0f1c2f58d8303de2c143c28dc49b07273459e803f1196220c5258d49062917ae01f8b39167a20d42468b290bd617fc5908b1920623712545d173168a026404b87c7228e211a4e6cb3d22e62d143a787530eca2a2c5989141167100fe59e8dcf007e273269cc48d165217d46bf4a8d80aa2c04433886916622c84514c229011303a419a403f967a00fc58c885b01122c1442c8b1d1452372402a8b0122e62d141b88dcc945301e403b8075209628a459c848d165223b48b98b451baa17d46838a4b0f7e2cd46a48b1510d63e5c5868b11085608fc6e2408980aa2c0404483751b91022642d80891b9221645464c9b84420cc2546c0551602393c08583350452371253bc01101a9022602a8b01012a024c6f78126807f2cf42468b290bfe28a459c858911da0154044807700ea29dc03c885910b62c7482584931bca292c5288d4319f227b427387d519ae07bc01f89431ffe16ba514d1731cf62d124e6cb4105d7) (ReplayFast.packedGroup 6 0x308c6eb8c2c8133002404c4dd78f8e1f4461387ff18512ca646288c310ea21444278dcd102e20345948b05960a315a594c8c3101a2ca26e6c0090dbe3e3c006800b1d2200dc01a83389653214440b8d3696432c74428884f184a31845908b29118a1b7c5358817101a34da594c851189e213c5808c6096432144627884f1642318258ec85110e605446278b2110ee21cc5db8853182621545cd8b2902a237344628b1d18ba203453586d10336310c199837906e6373e5ae8e6317d12c764398b1c9b9b214c6098855173623fc480888918862fa419883331cc60b645ae80e514d535361ab8dce903f16946e6481d8c063532351c81d010a207a34fc69f00c61a8a6eac8e72149373e3b7902e8033007c00c4023803e008a6e6c5f720a93726475904c9b8f02348364dc595363f9a6a6c3611a990df6474837c9b470d447e84d9391de44026bbc8df20ed353e2f98ff69a7315ec7bc4d2b8eee3e0a646c80920112d164698ea49683203c3a6418586de45f2050c18501412cf6168902a967315c46f9402783b2009a59ac0a921d92ca64398151165220544058b3198b62cb63e08c5c965321cc4288c4f13420544590c8c3160323f453e49a190aa214c428815110e621dc1fe89a1176e304c6278b9b08661084218842b17d22f445358b011642317466688fd0d9e310c33788eb224242145308b5d13fe26bc7678f9709262df47868bfe964321cc4d08b1d90a2313c3e88150960310cc2188a6b10a2313c4058a7d8fa23172535c009001a002c0078a0e934321440a8887713422ed4535880513dd29ae42a887713422e244298bad10a22ed40a88a6b14fa067466689ee94fb27f424684230e8e2ea43c48787078e2dac30f8baa94d721dc4288bb502a22c044f7c7d1177526861fe885502a210cc2108431085626844f78a7d14d62e3253ec9fd160221544288a7d15d22e7a4f7c009086210cc40c89ef001612344468a81066929f61e3885113fa2c0458c8a7d16f62f3c62988e91f8a274468e91212316310469b8c330d86383258cc853161b3b8c8664b01999a1e042bb874494fb29f458687450aee33345804b0d8f022c063e88b8094fb0f1c1a88e3b0fa229f43a287810f0e300a53ec577099233346014a6b90a205445f38b6f03de0db440c8a6b0e8a15dc66687d117d929ae40c885117ce214c5ef81510e9e22143c388c117ba1b3c36c84930bc62f9478e8a2c86db0024006800b001e29aa0a8c87310ee21a4494815106da2144429884f10aa315c60d8c61174629f42108b0117e129f6427885118ae0ccc1988231045e29f44078805160b3ec46344a7d8012230c464888503361d142bb8a7c960310cc218842b17b20ecc4d08b8506a238ec603878713de28c66c989fc93df002440c8cd5091a1d224d0c00904521e24582436d801205444348877125221cc62f8c7310ae216c62a8ba106da30144d08bef13de0ff4219842b17ae28c46c68c6d16022e0c3c58b059ac233543a44b01876631547cb89ab127e1efc1cb8c6704e22a2e40787b6946321a42158bd708662fbc4398c5f041e123439a8819099207bc8558f970e8a3ddc4d8874f228a31b24f7c86910ee24a40a8887318be31cc4d08bef10b62e84198873521562c324e6c0a91aed26860048f11084223ec74283330662230c0cd89ee86db00244348c7310b62e8442c8c1910ae31544398c5f02a221dc494836d03de1dbc66b8a31134226d46dc8b63139a3d5c788842111f60cc446189ef845e206453e49cd90ae315442d8ba103de2fbc8558f9717ae10ac6c18b01041e23dc12382e918d90db6004886918e6216460c85e310ae3154249885b17422a944398c5f16762bcc0a8887712522e0c39a8ee1066a360c1fe8433084210c45eb8bef07660db45b180e1150220646b0874d0e9e1e1425c85770ae231b446088f91146312432787b50b1230ec63384e10d5a19744f58fc886db0d4c886415190d221dc49488730b920db462f8c7310ae216442d8c5518322e840a88c050bc62a2c1d889cd17061cd42b2836f17de0ecc5eb842b07520ce40c98e9301e9273642b8c5510b23064602849310b62e840f78b050ede335c1b88a2f1972350c5f789ef14a2290c1d98bd708562c0446588f7191a31b42c482e909c220cc25c87e522c90546434885b1742215c62a8aa510e6317c59d833b09b627340f78b0501f60dc45f78b0d07fa10ac1948bd71b1a0ecc7cb8c6d136226ac6a48f5305d234a449f89d1088e1f4c127839902a22c563ea914c961b21a442b8c5510b62e840f7885910e6317c2e48b0111f223dc4528c7b18da3d4c1748b0d136226ac6948a070f7e091c633820f101e0ce43a688c901b212e435585ca961b3e5c5eb83a90f7e319c11e880f11921ed40cb857313f92c0662a88c3047e20145804b058476216c42b8c55071e108447d823f22de2c068028c66939b0024434885b1742216460c887318be0cec2e48b830e6a15941b7878b16c62fbc3a4874719aa10cc4e6833911f222e445188a5032631241d4865317ae30ec1d9865d14052a2e19d88690b92124c71d910d0aca2d8a4fec0090016003c006890a86db00244348877125221cc4288853109e0db44448377111e22341bc8c57183631845d18b8516ca011c2f38db9017226cc681893b180e16d42438509139a10cc1948cd50e8d)) (q (ReplayFast.packedGroup 6 0x33928ccc0ef067146560fd8f7ea2fb206c46450a595aa2e84852886b10d221945c48b93174a08a419c90f301e2412c40d92189d3f064c74f50bd8b2642f28bdc19d22dd45de3bc8746a2e71df43a3516f832a194a8b6c13f0759459614387b6a14b2b545d090a510ca2e928b1c0c301c604828a3c34f1711429656a8ba1214a451c36e88691725451e8a39143886610c482550a5a28e10cc218904b214a20648a150a595aa42945d05147a28e2e228a6c1c30e45451e56a886b174145163e08b9ca2872b545d0886b10ce21a45c48b9b1726449e269920ca1a7202c46050a590ce2e6a382c70508dd415600490d50c85414e004884510860bfc2cc86430bde229a804c0ed00f52ba60cc80aa95ab21545748b9f21a61e048048b9d0ffa41545c98d8520622b54308888720a52b56893885520aa2e4c5748b9f20122e7456a8d79174a175c07890a4a24f434c42a8ae9173e1e0482a8b931b0a40245ce87fd15aa35e45d291272095415642a9009173a2b545748b9f1af241528a0c843227715a482850d390aa2e6c8048b9d15aa2ba45cf8d7910da2e9273ec37321052b5642a884f174621445cc8ad51cf9420e0cd819d06652b5656a885520122e743ff87fd174a21b45cd506d85560c0a67dc2251b592b5642a884f174621445cc913b15aa2e9446188fd1cf92b5689d90d310aa213c5d18853172221445cc886d10de21c45cd8b931712420c5c784930fa22e7c3c091270e8a358483684b90ba62da45cb83330ede17cc67d8ad4a27721544278ba310a22e648a08ba510da44ec5cd514190aa213c5d1885117322c0489dd0b90f0239f2899c615167143b60768143015541b642a906d21da2e4c364904aa24f2154436887117362e243c0910184621d1a869c855109e2e8c4298b910cde434a876c85520da1b345c94fe98c2a3fa2869cb970cce41b45ca86c1172542e60ce87470e8a15dc2465077856a0e9a836c85520da21bc5d288ff20ed42964388b88a0db21544278ba310a22e6483687c70fa22e743fe8b9ea0db2154836507790aa21bc5d289a1118541b64398b9aa0ab21bc5d2504d8a661352817ccf9113616ba815c0090f2e166c31191af0e360e1c1c28047221e142c23f8da6a01321544278ba310a21f1c5cc50058f2e188c2814ff78f8e2e727f5c5530a6d3fa66518b009fcf178435686f495d321544278ba310a22ba27e8cbed1f631f445f34f83979e07bc5b64f1f867a0d445b54eb7833210d275ac6590c9e05ac0a44ea380c21aa2750cbd50fa22f3a74fc0a902913a6e00488c51bbe2302749c34707fe372273fc767092617cc7504e7d8fa22e7a73dc00900162a026e7cc131736373c6214e799e3a303c3338c3089df13bc279855a9ce70a241d34e6f8ad2153c2d04e6587ea1964327816b0ab21aa2730c0e70bad393e2fb91329c7b08941984e3581720d4c91d4e2d8392072c0b68045024538ae0b983fa9c470ddc1d781db0469387616987b69c37066c6f34e178862382a707c6dd1c1b20544604e0b902e230a702c2db104137e636e8df3898e17526f5c009001a003c0058a5896431424285855509692c7647f8deb1e4d2c064278b1d07fa26845808c2d18c221d45df84210856375c5f88bd91642312c47f8dea96431b7442a884f1746214c60d8b210baa3f842bc8b651182232c8424b218dba21544278ba310a6306c30c888716ca2304842880b11e631ba580cb1d10a22c8458086dd1be6230440a880b1a6d37ce36e885111fa22ec44385d50ae237663da8d3696032c8458e8dd916022fa4212842314d52c064288b1d164237646278b0110aa2c745908dd91736375c5db833d078e21446278b2f15ce214c6098deb188619bc4758e631d4a2d7453089ff135e016418b900b03de02cc5be802307123bf42d785f317fd37ae00486110d96175c46085d51bbf06646674dd99bae214c42a887517122eb46ef8e9108460b6c2168ba9174e37645d986cb11fe23026ecc8551712214c5d68dd910a22ed47319121169629844d78f9716d60e246f588fd13dd37ae44b879913dd377e21281990dbe2ea42eb8dd98c2218646ef8bb29baf00242198431091a0034007800b13b62a0444783349643002458e89a1184a21d45d7843308622c84006800f00162a4a590cb1d134221446118dd7163a26844298c0b10aa2e4c6128875175e10845f0842b17922c844288ccd1bdd2c861e38b1f15ae2a3c1fe86ab0d9e1b6445f85731842307c337912114b624fc4c2839704e236f43de8c26963b21444278b1d16422ca46118c2d1bb215ec4618de991fa37b26eccb1d109e2c845948c2d10a2308c6eb88c896531b7446288c9110e15e42ea4b21963a214c428884f10aa21e45908875165223fc48088fd111237644648de91bd6315c6168c4b18362e8c5df8bf10daa37347e98c3d044a2d9432e8b8506ba07bc7fc4deb90f221445908b1d165223f44448de91bb223246f583330336026411582251c0e34da6f7cc231bdb1f446144deb90ea27bc5da4de990ea37a26eccb29110e222447e890111fe21d44298851109e215443c88b91bb2379c6f4c331176a2eec3e889289bcf0b6404c4dd99bb230b45df8de581e2175a6eccdd90bae03c40738b8917662eb45d48ddf9cc62d2a6eccbaf18162e4c6108be1066603947318b549653214442788c31652) (ReplayFast.packedGroup 6 0x2dd41af88190e8a07242ef811509fe3ddc312924109fa30a46108c23090a23bc683852d1496307c67c8f9c89ff177c4348c0b16ea0d7c3a788790c5613fc2b4852d0a42217c3d38cc912061a9c39044ff90d215f42428593090e30a42da88ef1af9072629e825f06d6497c19a8231066610cc103822f006e1234267905f1ace033427f80c910321d1443c81250392430c937857d0e322302937c5690a5a1484937885f0f4d49be66489030d4e1c6a861d2410b1e15f41fa850489ff21a440c84cf0e8a012c27f8f77248212146148c230a5e430a82fcf8f0bb939ae69d888284bf219c4348c250a7a0dac7e98433086229ac36e8fe3182610845f480e91afe081c03b8fe10bba177c30b8613099a2ce45ff8c43006e23c411081d716fa012c1af87771106292c67c825f015a03242d981490cb619743288c3484bf0c8c08e816f0391081e29e836b10ce21a443c801101c203046b38335066610cc2468207184a447436e80ab1fc21774309856b0af2445c12f825910b623044238924840f0dac0708335066614f4219848d0862359c03b8869045239ac5f08b7506be081a38bc04b0246047438b862a840f0dac0708335066610cc24688190452359c06080110156081c88b905f0992012a103c4330db2217c0a6806102d2081c191505f8182038405581291ace0dac19a8333086210cc2468e6b17c22f2440c822907fa445c0258b751182232c42d8f77185a30a41db82e90732417c2245117824604740b281c90e2e2302735ca7f0dba177229ec07706d6219c4328869185e318c5ed8fd31afe03a41188229045e0f7401b80c1204a02ac0258195023a29ec21d81bd837a05321eec86510ce318c1148b87046221a461780e915f62d0c23a84d11b2240942ec85dd183a30242ef86130d5606743bb8c4d091a29ec2bd8f75187e1d14243865d0b5e27ec5008cf9130a32e450e863f20e6394c0988c710ef2316425b872d0a7a006203bc36b10ce2194434887907ba30bc6318fd31afe03a41188229045e1054214848d14f629fc9378b8717e630fc6c88c1d1cd6291c81285d90bba30242ef86131eea1ddc626848711e2197403b4e6b9afe0dac7e98429046229fc20a822901d2030481285d90bba02ac02586130276445a1eec36b0856360c1998fd301ca03846128231045e026401a84cf103247fc46187450db21b3c2b98e6b07b60f4c1ee83df029624941d78a5d052539ae87d8d5f02960184735526f867630bc5c38fd306be10545f9526d9766181c76d526b989e49a64398c22a4cf0b2c18251a98ff246a2932c3711ac538963c28e24a4c7109446152619d8e230c4058e7aa4bf08a419a430986120ada92ec3e707ca019a92dc6530c9e04fc2958066a4b311246a58314a4af0de41bb8046a4ab182c2ea4f2d87c23cb287ec8f91e4d0d3e433886b176d0d261a78b4f06922d2a1a7c361069e2ea27e5c72521fa1c6a6aac8eb1aa929d61d883b31abe2f421fbc65d09263f2c7f341118f8230a2084c33b24a60cd473d874d099e2a4c07a87470ad615c419884211b0623040848111185623f43bd8e291bb230b2088cbe110f20d541af8b9316ea1e14086c85b124904265f0833b11fe240c47c8c2b06aa0d7c5c98b7503f2077453a826502220434084871d06460abc1fb5253886245f2851c8f32145494682c8c26a49f347469650a385d2428a7e1c7471f861d22926c7c71845492e3e88c22a4930a2c00652478e9a1d1c922c77d09a9490e40d88c2907b20f438f43d787ae0f5403352418efa28c291fc3e307c2019a91dc51512a948e63e88c2ca46f1f1c6165235985248ce3e08f9ea463105419851618552458289fc2a5227d48be2cd860f0bb2142c07180468ec348bc5bd8761189d48be3a9876d16f90026624865d18750016004800487df00241f74a8780122a1a540c009150140a6004902894ff002453f4a7b801229ea006c0090019002e004800a801f00240074f8f80123e3a34dc0090d351a76004869c8c8700243214da9801236a22f7c0090bdd12ee00484ba99ab002466a40478012011a024c0090091333e0048cce80cf0024033522da456315c4278c54a457215c4288c72a4532b545d0885f18a9489e00483a707520a1c09f8066a44b0c5418c872d02be152c4a552238f06201c910c4c90e95487e00480990016003c00680390e9548664028d8d0e8a13242464e3186ea38c2345c0090d161a1c033521190ce21ac10e5205856a082a8fcc00904ca339402451f786ea3f4a8fac9031e4d4116004800f20893a2e00486d90db63a2a8f8c00923e21b7c36e800aa3e7368c4a451f180121b7c36e800d1f1e29228f7c8c31bce0ce287fc71f0e46155c2cf50b1801243fa1fbc17707ed425637a9095216147b600487870a0e140c3148046a093002400790489bbf002419a87491bbe1d1a8f5c5df0c1e184c5ff8b5d0ee20d8444151e98f82316a8f3c57523c71964679864f23b705ac74f51d5a3aa23844718c46a3ab31244738c6ca3a723844728bec9e6310b41d382d5119111de0ce8f30834b11dc0d286fca38b0b64119469580121a4434a8066a3871a1c32b51bf8f761ed416a8290a37b0024006800b001e27728ddc2d3052146de6e98c72a36b2f0c46c8bd680bf0e1448a805ea34b15c42418534a33f00542978292a3371e243a34ce58f16))))) (q (q (q (ReplayFast.packedGroup 6 0x25a404e80de8393231446489251016379a086c603035a2df45738a9b231a232462e87e505b249c43b982e9046a220c0ed8a5114aa448c522893d17a2364c228840308020a8c1da8f8a814b01dc4338879014a03bc0e48b5d1af6310c301926f24e60f9c6528be9035a043435586d5186a0f7c1d4812920fe1984927507f8df241fc31f43df87620f7c8218c60821b23148ff91e9021932960778367194a0f4c1988ef7074e3c1423482d1055600d454082931f1e347a939cc4311c6493a1f3c867039249bc03b8b5d014a03bc1f3836106c62fa45be885b0e2e318454086dd1a3e316c6ea8b2c9fb714842be85550909375648291e9118d0f9e9378d7b03920294077807710ce3f6c5f483670662375448291e9118e1b7473d82cb08d611c41f381c69bab072443380771af649bc7ed8be906ce216c630833116ba310c30180a518ba3754441885f18f937565e88b2f153603bc5258a531a3a26245118dd513e249cc35586dd0daa39ec61a822b0cc218f401a87c10dea1f5c2af84750a3949ce4648d419a82379a7edc867039249bc03b8b5d1af6310c05280ef10f2110493a8fdb186a1b549394fdb90ce07246bd8c4300ee2d7430181ad014a03bc937927510b611044338bd1188621e46308925076e33c433088c514ca1aac7ed5275835a219c30191e91df230d45e888c911861aac47b8c61076e410e6788661208549ce42d8925118949c630187731cd6428a937c867039235ec621807716ba029407783fd085610c42108bd115022fa436e836111e249bc9388cc918c20edc6e4923713a230d468e8987203734b41cc865b203549c643c810ca4df219c5f488f106c22a0436e8bd11d3623042ba91e3186a48dc927c85b18c148de1db8dc913a234746784d7b814a03bc3658d7b120623048f4c80d10162a026bdc07710ce07240528c5d1af6177c30791e921fa318442f9086a3f71efc62751e980922ffc62e8b5d01b221e41fe843108420cac1978be921e62df46b5885f0f3d43ce477877106c23aa452a893d14a234a401e82e909fe093c22480ad03be0ec41914d7b814a35ec6fc88670392317405286cb1cf610c487e8c611192205c8f450c39cf610c46f388c89af7219c0e48c5d00ee029443c8bff0092217c627879f1af639ec21890fd1d2f1f446304d7b8d9635ec2ea8579119135ee042886718ba1dc403b8b5d07fa10ac210832b065e2f445f4836111de3aa452a893d1ad62df4174885b08920edc6304d6b84da09ac15883069a8347a468fc81511911c5e1b48e3c839302946be87170e9a134c2e981c8980339e44504717814a03bc197823121e62a0229ec7c7180113fe1b1803d11063504080410b86c600f46b58882814b219c4348c251afa02943a7820717ee03363a3823114610296066886910ce30946be80a508620cbc73d85770e99029603b886916aa02945f080cd10ce30946be885b185a042c61088c310be240c6f7410b8d5620743378106814b0334355807701ea02944348867184a35f45aa8879084237841b3885b16ea374461683631cf61b3c36c8ae11842307c38c86611106292c5298d1d1446228437c83b103420c8c23491fb05620c12066c86910ce30946be810b019a2f8421088c88217081c5fb92530216132473d42078ed6217c61140cd80ee03d400980cd09fe15c410384d489ff21a4433810b1849097e3c5874a821735f43a6832f119103364348867184a35f40858bf7019a081c2be81c8840f21a44338207184904460888c2c840f13240e4d2531cf50336434810b17ee219c6128d7d1c1201dc5aa836123fe2f2407a80a910f2494c73d858f15c20334441410b90d2219c6128d7d1c1201dc5aa836123fe2f2407a80a91d5203365258d1d019904262b584d4819b218442d8659181630b460f86671a5903261818ed480ef21a41b580770a7a081c12f81c901ca03a46be8dd115021c5c03f822f0e8e0cc43a6874f084213242b585770ae22f845fb81090192217c6118e09019a041e4308c0a819b17e44418a4b1a86347466b81df0646216c75a83b1185a462c60f40c990d22f2405680c9019a042c0838149181617e427f87231d2e1c744658c2d0cb6347a27fc8691816308427f88f1183e220c6bd86548e2f0724072820706d614f412f8dd11502133c38b41118222309a6e8c23108620cc238bc25f0a7a07240728d7d0e9a08a438b4d7d9032206c73d47178a7a097c0e480e501d21d143a6832f0462081c540871710d2216c61691fb10be37ba38cc8cb11851c5e3a7886916ea2f8443088c910d2302c1af88790d9e1b646108c7b183e23c432e8883149633e42d784871ee9072612f82070a7a01dc1b5886910f2359c19a833324be083c118822f07fa10cc01b848d099e20643a2874f20be2f245f08b7506be07244308c0b0e2e1b3c36c8c2118f6307c478865d1106292c42d924f18591c5e43c87170e323ddc42d8939924a230238cc04b0c56048a38bcb7517c221e438c871711811c661af87450e9e3ddc3128c290246048417488ef0076068449c824c89ff21a46058879184231ec478865d1ba10726434853d04be0dac19a8231040e08bc01b833308661234267905f039234e442f8c271846216c91b41c990d2033429e825f06d60cd41188207045e00dc1998433091a133c82f8c0b019202b46b38be124be) (q (ReplayFast.packedGroup 6 0x1dc5b38107170e0d8c12185dd01b203c4077885f0baa31647c0886110b6177c60e8c7719ce083c1968231045e39ec5238d051196374c47188e1189a31c430790bd1812148401e849324ba40bc236896f0342040a682c4750bbe02944328c5900ee2d9c57d8b4310ce318c00c8c090f8e31ac65988110a5e376200cc4ff02161f6c05b80b10031339e63b874d021a07d469b4243820e2e1c1b184b9099630243028777007a339c68d886110be307462c885b0485339e0838b870996302401e87770c0a134c25c836301e239ec118885f06623164430885b06ce3074121cdd30926339c75441f59026204473d410d900e202473d40d19a5227b412684e505be15fc42540a590ce029421980d101e21b7c6b38339021a48545f4410d814a10cc06880f106660da419d8339041e359c36f808100ee0c34433887904860c7c0868d05118a232449283e51a2a2d7454d8b2f16fa08d462e8c130ee60ba40e785fd1106292c5288d1d1a523ae43ec82470fae1f440fa898b1295341621986df242a3182086c43301e20ccc1b4833b06721b7c87e88c907ca2d740868c4287cb1b7c0789212863f232c4624243814a034436f843310ce463412188cb11ca231c4028c608487029421980d10dbe03c4199836910ce090c1f28b7c8487029421980d123ea029421980d10dbe219c18f824307ca310a18fc0a50866034436f80f106660da419c808123fe201411a831f1e09090e052843301a21b7c03b886704860f945ae424390ce029421980d10dbe46348af82431a09457e77c88050ffe318462d885f22471f1c6274d0588661b7c1f28c348487029421980d10dbe463407883330676219c682886710d621a41f282429a0b31841f2c8051191034643480d110b630b2103c80501b50346052843310d2219c612810700ee081c5f08d1b06ce066c075818d066208bc01a80d107620f941e990f11852238468250f1900a24144634d0590d22d545ba836310f230a4933877308e2241c5708c211106292c68e87c119e2309c60f83e78a6646fa068c46d08d22414933806105620c8c43080d0840f21a4052843300ee2d5443c88e507ce081c35581970da21b6c5708c21183e06b433086f9143a347469688a122be2f221f3c86910ce30944029234840f02940e4c4331191041e1b48ee0814b01dc4338869014a359c0e483fd085610c41f38d0516aa2a3c6128b1f15ae2f845e48f2906c2157440c86cf1c12461c61681a3020e13245fb82071d51041e40c81070e9e1d12083c8830bfa041a0d1c3b71496295468e8987127a34b41df83970892112c0ae854d0576068c4aa4d0587ce0724218842b014a359c03b86cb1a0a35ec78a85dca0ff465c5204f1589a2134c00580389af708bc00688191e8d341668a86cb10ce2d745f48bd114d6304c1b085fd0cbf197c2ee4ca582de071232fc3fd199e15ac2b888670d96461c63088e51a2a304c2eb86cb10ce0edc32f89d11496112444191eb05be1d3c62e89031095197e1db8d1d130e34b48c583990cb630d4094865087cf0724218842b07fa02946b3807710ce21a41f38b5d184a2fa46218bd114d60d8447886dd10b631846e4923713a230d468e8cf31a5a15c478a43e7839210c421583fd014a359c03b886910f2329432f8b5517c22b8461083611aa62dd49388c291a0a201446086ab1af630b442c8c0b1e521b6460f865d07cd3ca6007800b001a2a4a6bdc3611792372491b89d3183e34f436c88830e9e487a682c36110d22f241fe88bb117a342c61683b71b9248dc4e989d1183e34f468e8987110634b41cc874f0cb604a456c921e8cbf072421880a50cbe22ec45e89fd09a6177232fc869014a359c0e48431194a0ff403b865f066a341419d8d7b1182333c40c880520be43e4005836d209200345539271002d35ee05281c90cbe0cd419d88691ace10c4652842b07fa01dc35588bf0dba1b547c7921f21f2002c8de836d001a2a9c4f1874f246e207452c865d2339329646583d1194a230436e8f8f21f23506478836c994b333c40c880520be25a687c800b001a1c6647680168cbf123436e83b487a32f844788c20839302946b3886710d20ce40e483d124e608c404c88190e310f4646583d1184a2fa487e83df91ca31821e8c2310132206479441c9814a0ce443481c907a208c404c88190d9e231c68f83b511f2240c08843d190ce21a461286cb21fa31848fa88c91a8231720e4c0a506660da419d8339041e359c03b830d10ce21a40e486ab07a22d746128be916fa310c36e86d50132379c61a82b905a206b4301886710d621a4461865f18c2090c1ef83a68cbf06b43018ae7153623dc8918c5d17a249c43b982e90806220c40e8a5114a629543318d29144624f412386fd1bea3e2a1e8c6ab041e21e411880990aba206436e86d916aa2a3c58f8ad717c22dd45708c21183e06b44618969113223dc61492710ee60ba4441881d14a22954331865f1a5224f412384511bea0f444a484030802325a4b4cc2117c221e44928c2d0cc20f9e151881c83930294199836906760ce46b38077039208c48788098876b08c453f85dc85471d3c3bb8d8514622fda0e4c86710f22d745f48c43021a0722121c6610c0606b45978ae717a20edc91b8cf1080610045308a6514ce25c469e8a23127a220c37c84510d5e090c4ab8103020a) (ReplayFast.packedGroup 6 0xed40a68a8702d605a462688e3114e31da039c87917e60e3c4788333066a31340ca8231150e0ed200cc86710ca21a403b80a516ce30bc63180730d5602fc00c84b909a617342e984d10996276c6a98c09170e1ddc01e8363034a0ff40ce919d1e2a2fcc213821b189a1b040e8885b1ba507464328c3f17b60d8c01e87770c0a026c57d8b43155a21ac4348ea9149629445298a55130e262469489ed133a24f427184e51b82150c15080ab015a031c27f8105183a06a424481d08543150c094814d073a19140a784790abe251c4f8892704f6147210dc60511e206b440e8ea90cb6294452989ed133a138c0828487015a16b42e38c1c834b174c6a98b8706c6132c604803d0eee181426885cd13b60ce468d8231150e2fcc53f8c4d11e206b40cb8ea90156086c529401990ca02944348c2f017e01cc355886718c601dc5b3830d034a041c5c38019148e03bc8cc85d91a36083c1188a870bbe2fcc62688f1035a0af46758c1d0542002c0cb86d7015630fc056865d226216ca150c6ab0da615ec61f905d0cba3e0440e4019814a21944338c6310d230bc0d28107170e01cc57d8b4300ee2d9c4358475054203640cd8321181218143bb898f1cf61b242bd8c4d0e9a083c42f8c5910c2216c60e8c7711c600624c7cc63020e2e1c01e87770c0a03641b18b43155a0ae411883310e9a0d9c08681f517e631c463582e911de3aa45288a531a5226743e18fcf02061f144c781a9128d0c8603982a10336219443380a518c621a461783210d92003c118874d0e9204340fa877d249e31c2190c07310d221940528c2f0542173c0cd886718c601dc5b381a5020e2e1c1b18047189a0b8400782310e921df442d8ce685c3180c432886718c621a4617856d0da615ec7ba8f59187e40c482e8487183a31c462c865d1d324642150c86510ce02946318869185e02fc0d28107170e01cc355807716ce0c3419c85d91a36083c11885df17e62a1c62688f1035a0a843a2857b001e1b5c61f82bd19d6307432e881d0df23e0450e849f13121214287863c857b2d9c62681ad11e2177c1b18c090eee00f4754810b14a629544ce893d020a040c6fa82bc85432d9c62681ad11e2177c10783630d561d3c39f881d110629445298d29133a0b84604803d02160934082810305420af604e82bc85c333ac27e8c1d1eea19744fe86d7187d06964328077014a21a46178073033a0c84246832f10ce318c1188a7b187e08a405f82430bb21d144328b6710d230bc3648c4d0c062e1c1b1855d041e1aac4338c6310f21d3c4db8c7111da220c5258a5114a633e44c48d2913da288c0d28ceb09fa30747ba865d148e16cc64a863e834b31c43a78c4d170e2bec5a18aad16ce30243d38635007a16247ee87270b4a093417081a4936f1e0c4cac8610c690c8643280a500e602fc12188670e9a318a15ecc0916ce3aa45298a23133a177c5a18aad10f2313431a81ad103a1694082906b02c22ac2121c19d0af60b6c0ffc00b001e291a05fc07310ca219c0528c6310d230bc11780bf1aa6041c2e9815581421d3205fc86510ce0294631822f00e621a46178879017e055426985d306720cd40ce832082ab08bc708874d0af6028421c819b1cf604347bf81ff0f4d02fe43280a510d230bc4338c63045e01cc2658e110e9a1df43c18c5918e2028421c819b246902862bd819d05b60032039c86510ce02946318869185e01dc12190f309a6132c60489f920662e1c3bb80a510ca219c6318869185e43cc2658c0900ee2d9c12184d313f240cc5c3803d045e073c8ce8bf306c2181425c915f07fa2d0c556886b1106292c5288a55130e34a44f6893d017e138c2728dc101b2150c19a913f02f610a45ed807303ba09c41ce8397014205544db40738c0a220c5288d29007a073c4328afb168621a461781df03fe042c1278c59057a48442498995183a01cc6888581189944fe432886718c621a461784d306430034169832103b940ce11783691aa607e40cc8e7b059a47e205fc3610c0a220c52a893d14a6267452889ed1a522bec5a18aad061a00f427f84e309ca040c2a181a91b82251c4998963017e02c44308c1c817f249c24480be9b8344fc172824e93f3219403b80a516ce090c4348c2f10ce318c87984d3233a2fcc1b084cb1812181426884b922be291c0778d53170e1ddc01e888314a227b42718861183a124c42f8c588b1b06a481941d1807a1634224824d1b820a940e8458d85d20b944a3805312ca27e406f80710b1943ce12183fd10ca219c0528c6310d230bc03b8b67242a2fcc2ee80d903320cac19785210e9a43cc3a4524fa3d631aa879c1f518e231ac8f5877f0efa2e1c604860521e548564348865014a30bc121886718c60d9c927885f2429493e9058ddea42b02944328c5910d230bc4338c6304860d9c20f902f18e2485411d919d24de21e43d3924f00fe17742ea832f15ca13f42ba8484a4df03bc2ee524f845e0cd43a6923583ea424a90ac0a510ca21a4617886718c6090c1b3841f205e31c45c382291aa6377c3a6877f03ea31ac43291eb8f7e31628afc24310ca219c0528c6310d230bc42d915ea33b107c2468367083a465e73d8334a2bf31dc6e988e1083e1074638902f09a642f60068f14a05f14842ee4d05845e291a290c32f021a1d32121c86510ce02946318869185e))) (q (q (ReplayFast.packedGroup 6 0x16d482d83b91a9e1bf47ff8489128e260449381af02fe05f4051415586e228a20a6c4d10e99033e4328c7100e6219c6318869185e006410d891118ee033c15e80d2819f3c2c0568c1d174a03bc0aa832116ce035c5c3835b0bfa05d43b98883149633e48898c3f0d82194a039c86510ce318c4348c2f0032232c03980cf029a31c447688ef189a2fcc10dc21b002203bc0aa832101ae01840b681730b5a0c14237841f00163c54364926e8b5b08c420e91988437034c06a80e9204a184c0e1806302ea175c39286c90b3d0536067807310fa232c432886718c621a46178019029a31dc6e988e3189a086c06980d5204a0dc40e18e3702e611cc180804a843702b4008801301de055406b806300c20c8410d84cb0f0648ba190c36f24bd086e2578c09183a2e945c382051a0647f462c41bf882a0ea20aac0ef02a9053643280cf183a01cc056887f10fa00645d2886718c621a4617814d0cb605d42d980d501ae281407789b50632215c62c81ef170e0dd492f414d90ca033c60e8073015a21fc4658019174a219c6318869185e05345c388a7076205cc18b80d71362409465c8c09235a06920a6c865019e01cc465886718c621a46178019045205340df844506ea035c0b988a6819f0c8443280cf189a238c10d4521866a0cc4078841d0a42134c73d40cf90ca219c6318869185e033c15ec0e902ab40941b88e3724be012a067c86910ca30bc30380731196219c6318019057a0554114836f0b5a11146f083350022066420e80cf001a05b40ba86c90e3d16b600984d1019e17543a4806302da05d436487850b3e1c92222c33501de291a0aac86516ce00644348c2f10ce318c4658073057a30245c3803d0c0e02b443f887d10f62e9422285ad0ef231640f7903f02aa03644cc89e90bb234ac25c873d05be277c27245ad8c0e36142d6874710b21ff463b885d1ecd1a6e85a81008b5b08c41178099150e3792222c86518e2238410d44438bde229a15ec4cb19d633a407880ef0d9239ec54e80cf0462107467287490e9a01840b6846f0f064622039c86510ce318c4348c2f00e62e1c11482bd0642216463b88e311c2313463886070f0a0c046da8ff119ca01221eecddf1bc10c8642c8dd2857b21944338c6300e62e1c1148869185e05340df8a4701de02ac8cc925f032a0dbc5f988ef18e21e146468d85001506fe4328c1d10ce318c4348c2f037e31643bf81fb1c2235842698f7f10ae00346e9841f1bc106fe432886718c621a4617822919ca302443f887d119600645d28493037e036407480f116ce02e42da8a0512ba26d407f831703420ec42218bf306de3784239841d060239ec63884d300ef01dc3a641bf90ca219c631887f10fa00645d2925f08720dd41b78b6717e602e447785b518e228143c289b51c22358418b869d07662f6a0a6c86510ce318c1148869185e0054268874d0e921dfc3c28c5918e223bc5f980770bba090c692407781e248d2039c87f10fa21ec00c8865174a219c6318869185e08ec03980d901d203c40778b67008e01dc107832f065a08c4117809914fe291c0a68c5910ba307405c81bf090a15d442b874518ee1de4150c8e118e106fe243849f0b6a3024502803d1bb905360f781bf1a9236e418a814d1839086e42c8c76837f232c4b789990496091c01e82df181206fc60e80b901fe0684222847117e506fe67486090ada3d6203bc86510d230bc03980e916ce03bc4338c6301e2036443f887d10f62bec00c8ba5155a01dc638810d0e9a1d1c81884b909a613443bc8c091cf6291c62c803d0572073c0f78029183a40fc0578155133227a412584e32422122c6fe41559a920c540a6c859113a31da03bc86510d230bc03980e916ce219c63180f110fa00645d288e118ee216460e80b910ae316468187bf181231ac26581f50e9901ce11d886510ce318c4348c2f003221e40398077029a2fcc1c788f1066a3134118822f150e3484523414d90ca219c6318869185e05341178439083e107400684d302aa17720a6c865047601cc03b8b6710fe00645d2886718c621a46178a4709a217742ec814d067208c45438c4d11da238c6388c77037e33ac3c18c1d1b0a003c36b8c3f0cba3fe40f781a4837f219462688e318ee21e442c8634817f121c25280be829b21a44328c2f10ce318c2688b6710fe21ec00c8ba510f2107c20e8243001e1d143a68f750d9215cc107848709fa18d46048fbd007a02fe62c81ef1aba092a03bc86510ce318c4348c2f204a012c03b926506e22f6c1998335014b0f74682407791962fcc47788f118e2313430985d70bb2047c36486cd09a21c2c5238439001a02847554073847621944338c6310d230bc00880ab00e64094025807717e623c462686132402175c2ec811f032e3c540df8231029a109c8cc407786e201dc19a4073802208ec432886718c621a4617801900e602948cc8195083a3c5493782430e990296432801910d230bc4338c63047600440398b6710fe21f45d28077014a17742eb83b509961d0c3a08141028630245ed8c3f017e344460e80b921ea340c0e8cc77034b215c62c40bf919621e4626863511da238c6388c77108a0bfc22e869b114d02961188011119621e40cb8a87001629fc626856d0af6176447688e318e231dc42188590f0618d203bc23111960ccc6b1819514f6) (ReplayFast.packedGroup 6 0xc5c0ef844b015a06840e88b6700920e3c754874f04d107461ba804b023d0696006842705a62f6c7ef81dc82ab0ff4005842717b60ecc089c317192a0e62067c86510ce318c4348c2f015e17642658c0909a2175c00c8ba500ee2fcc1aa807310f208c4114822f14fe2a1c5c38a47033a065c626877701360ccc05585ff11060e3c0568a4b018633e46a480cf183902be00c8865174a01dc5f9835500e6219c6318869185e21e42ef80af09a2132c2e88c0902aa2e1c3bb8883149634746a481d1046208bc53f8a4704860ccc1c7860d0c26044c60e8c4d028206945ed4243821606545ed8e95015507462ef8ba517e60d542658c09170e1ddc4418a4b1a9234742e88879066a0ce41c7810b0c1a184c5ed8c1d189a06967cb912103a10556432886718c621a461780af0996302426885d10bbe00645d2807717e60d540398b43155a08ec114925f06720dd41fe8b6702162f6c1d98155089241d42258c4d0352181c60e80b9062e26ac4d98d49127e24ec52583970b6a220c14d82bb09221dc4496415587660d5443289d313a226bc4c38ce1062e0e641cb81df015a04a413880ab03ba291a085c4d30d3a109c21489fc815f00644328ba500ee2fcc039886718c621a461780af01b203a407885cf16ce042c5c3822919121d243a68c590f0a07d48498c708217177c1aa886910ca30bc0858c090eee00f444184ff14a602e44ce8c1d0206181c0d68c4c8217177c432886718c621a46178ce90c1e30746268e631c6a31dc4b78d491b720692057c5df003221945d2807717e60d54039886718c621a461785dd015e31640858c090c2e33ac5b38c1d02aa2e1c7c08a728437331444141558f160552085c86510ce318c2ef80af18b2042c5c38869185e17741148339037b1d340b1c0a1048505561148e110e96090c19c410b803221945d2807717e60d54039876b1106292c6a18869185e21e411d81ef0216335c1078c1d1b220e3c19a40af90d2219461785dd0d56177c00c8ba500ee2fcc1aa807315f62d0c4338c63155a1c9c6448b87015e40946c886131812307462687771106292c5288a531a3a35245228a231b46402c6a78947129e28ec0aa8c710ef236143a281630367379c3a44163955a2d0c4a78a3b0dae30fc32e8ea50fc505566a785891ca6364c37e866f0fc21fa43f581a712a502be432886718c632245c38869185e17742ef8019174a01dc5f9835500e621e40578c71071e1dcc4418a511a520554604877d1aae1d242bd90831bcd05565b38bf3170e0e3c174803d049a083c19a40af8ef236143a487450452379c1c7908280ef0554432886718c6058c1148b87041e01cc03b80af10d230bc3a787830ef2302462c810b0bbe18142ec80e916cd042e00c8865174a07bc1ac8869185e220c0858a4b16ce350c0748d9119ae30720aac01910ca2e944338c6302c608a45c38359045e08c4107807300ee02bc2208869185e21e46c2900101323d5c078841f16ce011c2ec85dd0666177c54381970dae313461f81b30156291c0de8c591f0207bc0aa810b183a33ac60441bd90ba18d424f84850a0e165c29c41b38bbe2e942df9157183a05cc32e83a91ff22f6c0f790f503a1058e0398077015e21944338c6310d230bc0688163036607fc404874c836721944338c63015e201c3a641638e9a201c404800c81a303c420f8338815f219457d8b4300322e944338c63155a21a461784d309a2132c60480d31bc22e1c1ac877701a2148419c919906e203640788a81148e2d9c08682f9039e36c43028ea905ba1de427f8a4b051631640578d431a9231ac0f78aed0f9624bc91240d389a6107c20e90bc81a321944338c6310d230bc2658c090eee00645d2835909a212e457d8b43155a083c118822f14fe1d043a18a471eae026c5b386051d5200f40858a4b14a203440f081eb03de34744f6890f1232316427184e518ee31342a18f25128e21744938489183901de432807718e2217442c80a598b2028e3e88c7680ef21946388073183a028c069844110ca219c6318869185e029407480f116ce058c5c3822906de378420e8ddf15021dfc269807718b1058e3b98154814b1104432886718c621a46178321170e1dcc0aa8b6706e2499419a8fd3014a2f6a0aac01910ca2e941ac8b4310ce318c5568869185e02e42fe88831496294c67c8d49133a16cc2da908d1b72390c2a48163054a31644a5894913c226040aa8c0909fe367c0bf81b30cde215c63b415598b2136c265877d092e384423a8a4681a701cc4328afb168600645d2886718c62ab44348c2f013603bc1908b8706b21dcc0698b67008e02e42fe8883149633e46a485b30b6a033c8468db91c86416c2a48163090e31341528c59128e249c2448c090996183c3be850881a703bc19085ad0156004c008902506e249947ab804b088a047453d81bc819f2bec5a180d28147219460e8c7100e62bec5a18019174a219c6318869185e02b40678c4d0bea028c04d80ef06422e1c1ac87731106292c67c8d4901a716cc2da8319062e19bc0b1802303a1028e0568865183a01cc4338c6310d230bc00c80d301aa03a48128371029e30243b88589014617742688d81148d028e4328869185e03a49328bdb01f617d42208afb168600645d2886718c62ab43558155170e0d644418a4b14a633e46a48a230b66)) (q (ReplayFast.packedGroup 6 0x196c2438729186a1d3c26f8c4f0c9e2ffc39b860f03f61754241803484bb238405c85fd10ce19bc2d98ff9140a33e40ef895d1496040444187c100761d3c62d88c904d6347c6f3418581721b2c36e86d5188629ac61a82250cba16cc7fc8a0503be257471a810117d200ec1b782f504c9044e4338869184a03a45ae80b90bfa03c406c80731d0a2fa40898bd107660c5c4d9893b133a16cc71a80ff0cb6310c0d090fd230e23e421887210ade39ea089c86700e63a145f480b90bfa21a4612842b21fa4634621831f1c6a25bc4ce8cf91a92294c2da8e431106121c0ef874f0e6e31f206fc86910ce0554612807301be2ffc2fc81850026148415d84d704ba1b742bc8c61118247fc7428cc911962f444648be918ba0ff41d987711106292c6a4898702250aee93786df019d0976433815500e621a461280df17fe17e40c2825d188619bc47180130b4a21e426b855d0dba15e42eb91ff0c6a2f448fb83bd1caa0ff42108a6114b6299c5f489ff135e24fc49e8ddb201a453c1cb900f08920aec6e2425d80261b2c93785d709ae2ce4309857916ba461c8ff8c6117a243d461a864f0e1e23020c2c86702aa037c5ff85f910d230942d2807310f2061421986df0cbe283c2ee847f0bae01dc19991f704a60dbc12e8b5d0c6a2fa405c90fd18c223941e383171a921cdc5258c4f0ed6220a32fc22100ed0616433815501be2ffc2fc8869184a01cc0c286cb105e283c1108d1906722fa4215843117a2197c006487b83f6313a417c86910ce055461280730aca1fae218829b844a0ce20c2c86910ce30942d2807310f2310c14d8a0f0aca10c41128185066e2fa41ba88f116ba18d42eb86ab0daa393c32e8c348acb003c266905e8537088468c8339066a2fa41fe842b06ea23c45e8908516b9037e434886702aa3094039829b01be283c1108d1900ee0ce419a8be9085610c41ba8bd1001a2d741d986dd098e17f405c83170bb633cc4d9860f186a24ec7ce8c4281bf21a44338155184a01cc29085650dbe175c3078c43086621a44338155184a01cc36f817b013608ec43591f715fa2d741b785fd17d223c40d68e6318c2463462e80df0cb619748208c3481bf02e47f78a0519f2257450e80ff2342037c4b289408acb002c26380ce8a4310c41129198853721a44338c2500e6130c2ec85dd20be33cc30b860f0d56061461a8b5d18862fa432e88f11c9d05560398869045205543c58491092e159440d8f2908660ce4039886902aa1244114878b092e159440d8f290866201461488671f3e0a6c06c819b01ca2d543a48dad17c21f046168e9b10d223e461085210b5b215c6114565845205543c587468a4317f471a8e63133a30b452988f71a0e30a224bc819244112461148ce482ab01cc434815511960a6c24884971185138e2e98338892f08a40b18338892308a42188421086635ec78a80cf054a1d3440c800f06430db447780168537232c14d8431084210cc1e88f2910321b3c460429b84520a6c1528c288537232c11488e111de23b46168be118423a1468c88c30da235f20aac22900e621a40aa8bf70bf20a6c5f0832108660ce40c980e516aa02e4248432182aa21a45fb829b17c217e4114823b00e60c8419c83310aca2d5407a80b9015212461528c290ee2220c5258d49062e0ec41d98d5f179111162bb88c8864321a414d8be1045201cc1fe842b08622f2479483b3103217e443482a50e9a1d1c61484b90e9e1dfc4418c2314a2295424989ed127a1384417844885c310cc15ec0e5066d0a964028e708537378c0394243a472308a0aac07302aa08a403b81bd9af610c440d874d0672174c8be41a589a200e20b1c0f11af90556114807300ee02fc2188f1519122d0406787490e9a1e1440c800f0263283489b8a40819f49bc36e800a817f01dc19c91991afa053401a40af8bfa17e45a8407788662a12039c01910ca2e944338c6310d230bc03b8bf306aa02bc06780e901e203bc5b38073041e08c4114822f14fe02645c38047148e17542bd86d30d921d147ba86ab187e31343a7881d05c219746048c1d007a02fa039c0cf10ca219c6318869185e03a40578077003221e40398c09099633942ea874d071e058c1984073819e21944338c6310d230bc07780e916ce03c40578019174a01dc5f9807310f21814098815509a6134473d8a4706620e3c6468c71034a1d1c0fa9195249d069639e82630efe0b7462c828b212505564328869185e219c6318019174a01cc03b8bf3015e033c098886510ce318c4348c2f019e03c43a6810d18e207d463580e900ee006443c8331071e32248f5413181de03c41aa832b1bbe1d3c4418a4b1a9204c40de85d48263134c26881a5148d033e057801910ca2e9403b8bf306aa01cc57d886718c62ab44348c2f0bb2175c26984d109963024067833506720ff40ce816302aa26c44d58d49197224fc4e88a4b0486220c75485f90bfe2d9c60e8c4d06ea48045c38c3f0536030c52381cf001a1d1c21382d317b607741d990a903be0e642258c71025a05f40988779036231644bf8aed124d0a6e0e88859034231dc1e3844a84871d3c3a3415590d2219461780af0bae219c63185d909a2033c19c819d07fa0cd42658c0909a600645d2807717e60d540398879034a3c545238427059a05545ed89c1130e0ecc6708d3d13a2) (ReplayFast.packedGroup 6 0x42845ff44dd8bbe180c833429b81be00644338b9b01122df41ac8869184a01cc218829b1422262469e8a1d09ba2d747f18c130bea220c3b98c5d101a232214dc431057218fc31e812905362f44839812f1192205c4068c5b18ba146428a87c51b890a6e21891b923fd037e00c8867173602245be835910d2309403986ab0d961b7c36e86d5188629ac61a82b90862037c63088e30cc20a744e88a1d149613745ae80e91faa2fa41e38ea514c2296c4d789851b460c5c18a863f0c7a027c0a981e10252137c5e8829b075d137e5978ae71536403c26f85170a2240f226fcb2f15ce2a6c4ab8dc50a2624ba26ec6030df21bd444181ad0afe1d3c3b98be918ba203448282f910950a7668e89891142395431f83b117a204a46af40df80e6219c4348c250dba1b7c535843101b6317406f88fb1c2e0a7462d431f8cba3fba15fc0e904bb0dc419b40df90ce01cc4348c250daa30d43658c4301be097214dc2d10671036e40680da84bb219c4348c2500e61b2c6218be911e21b7436f8a6b05721b5461a86ab00322e6c0448b7d06b2216460985f504ba220c42b876084bb292c5298cf91a92262451185af1b46402c31f863d0df21bd42a0817d0abe37120f4cc4f0347217460940df8cba033e42c8c12811301cc00c886710d208ec04480df1736309454d8b2f1826033c35586cb0dbe1b7436a8c4314d630d4218822523ee13745ae8be909be23c41e38661057e2282067c86910ce022406f8c13184a01cc0d180cf17fe182429085d701e229ac42c8c611192219c40b880d1661033e0f4886910ce037c61284db019e020c078917e819f219c06f80891826136c0f48073019e135c535822509ba216406f886710d230940448c1324de068c03988790535033e0d1886701be21a46128089182601cc68f8c5b019e181c87e85d518c215e446389031659033e0d18073063e219c06f8c4300e6068c68f8c5b010a21a461281e910f209745e891ff118a15e440580cf18ba283c11084dd124a0a7642b91fa84bb037c43380730346347c62d8019173621a4612808918263f8c5ae823b04ba317414e8be91d0a1f04630429d86b61dc47548a4b1a9236fc52a893d10ce347c62d855d035a338483a900f1bea10043e18dc484bb1574302835b10ce2cbc54d8869184a202c6648ef9118e318461a8905077a19846788be90d4a29845328a67057e06b491b89af144624f435984011b7e1bfc6fa85851b89068e00c886701be2e6c4348c250112304c7f18b5d06b608ec03983fd085610c4210843317a229ac5f483b30a422ffc30281a30c0e310c47881ad20ea274c4e889d7135e34f44c38a23062a36fc441839703a609720d1c0df10ce21a4612808918263f8c5ae8073086610c4535852117fe1814024855d08422fa42158bd107fa00645cd835b03d22cbc5738a9b047617542eb8ccf01b203bc195832f141e073c14e8c43030a318447281a311061d3c3b5887b04d50a7630283b306b623c40d6907513a627444eb8971135e34f44c38a231bfe0c54441839704bb0a7412e45218c1237ca12ec8f110ce2cbc54d876b03e626348b3894e83d3219c04480df182621a46128019173601cc0f4825d07fa10ac218842117a23e3c82f8be907663f8c2ea832b065e0d545ae85df0c0e1824621804911e241d44e989af1a7a0c5444181df0e9e09aa12ec86701be0224609825d09bf2164630425d90ce037c0398869184a14845f4825d1f1e089426e425d90ce01cc06f8869184a137c00c8b9b0112304c2908be90cbe44e4621825d16ba0d6c0f480130bba23242ea80f123d2182462e8bff0ee23aa45258d1d11421f0433087d118b630d45608c4e8cbf44e41b7825d002a0ec442c8c61077a2f446c190fb1ac60ea411280f11dee3e3c00784691192205417d82928a43219c06f80891826216429042bf835a23c4301835b14c2299453389af1a7a288c49e8317062a220c83586fd1bea114405a894f106226a415f45218882037c433807310d230940448c1304ba2d740f4801300322e6c43c8c6109be0f1c14d86ab0d961b546218c350c0606b4821429b8bba232446285d501e2181c8f4892483d311d4433808901be304c5978ae7153621a46128019173601cc26684c317fe099412e8b5d06b6217442c8c4f18c21dac26f8ea905c2292c5e88d490fb61f747918947053623242908be9078e439c0f483148a430dbc6d68d6301e2379a14dc4cd04ca174c14d8f8e89bf232c4718f2718850b861de876b06b63aa45258d490fb61f746df8cd921ce32b20f4c1e9124d09962188433001d09760748fe306ea3e3c0fdc225066d06f61ba82e0830b1b3c8c340df80e6022406f8869181621646168229054a30a443381850efe492a0c2d2331ac1037e1148077037a037a0aaceff1821037e1148077017e10c478a874d08623c540b188bf0bb9022600c808910ce42945cd408980e621a406f833b06aa0d6c0aa8229011213745f040898452378c0448b4e82ab037c1ad835500e6219c4348c2517d22d7421091f681bf01cc433886902aa309406f80d901d203c40778b5d0bfa06140898c6103f6310c7318be908420dbc6ea825d18b907ee433807302aa21a461280df01d22d742fe80d901e206140898c61017203bc89c8be911ca0f1c18b89b31a9224ec4ce8a4b0b6616d488981011106)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c794407980760224039801910d601e210dc6671d4907a65e980df8f822f5203cc0790dba037c45e88b91b9a058e1188339017e174c7be40df80f21b7436f80df118610c44fe411384363e5a06fc0790dba206c45f8dcc80f3044c06f88c1100a01e2089c01124de044c21884331e29044e93788c90e86466206fc0df1192058c21c81a50bb9037e2188433117635ec78a89fd00fe1594067c32f0e9901e603c8d5b1b2e231446082651f320ff421584310866450c0b18ccf237a35ec005836d0bb627cc00b90a90bbe1dcc73540799196356c6cb88c5118209942188433100a35ec0058320807701cc43380df00f2318401d88cb11ca365c5f4403b90ce033c62e807918c200ec06f8869184a0224039801910f2044c8fa88c9118a310c406880b120a19bc5358c1301e23f8c0d1c38f0665044e06f803b0cb6219c0398869184a01e463080cf18ba044c61a8653025200645cd889f0c9e02245be835907fa10ac218842108662f445f48a6b073215c44e089870baa26bc69e89d10bbe0c547ec8882822719843338c431826240c8fa8d15118210cc07791e8819f219c03c8c61007621a46128073019e2fa489c8c430cde137c60940cf90ce01cc00c8b9b01122df41ac807918c2238406788290076037c5978a9b10d2309443c8441078e0ba408989d3089211443e087d90302057462d854d1a3e252446488c51302205c4928a6b0dd203c40d8833301f60e3a089c01910ce2e6c03c8c61078e23840448b7d0ee600ec1ac89af1a7a0c5c5648883189e16a40d140cf87fa10ac218842108662f445f48a6b077a3f144e889870f820e5c62d8271102a1eda03cc03b01be00644338b9b01122df41ac80731d0a2fa40898c5d0ee623bc03c83fd08562f441d98fc513a626bc69e8317110616a4067407990ce037c0398e8517d202245be811318ba0ba44778773007600645cd8359165e2a6c4348c2521fa232462187e509ba220c5258a5114aa3524522893d1b46364c2a286f10b1211445ff83c510b2252442b8c131286313c0f78db900f100ee06f807310ce0904630803b18ba044e8c684310a2d00ee01d886701be01cc1208c611d0a2fa40f48c43053a21a461284dd00322e6c0448b7d06b21dcc174888314a62954511893d156611242288b5d03023f8416286171ca62ffa01dc86701be01cc1208c611d0a2fa44348c25007630d400c8b9b01122df41ac83b114ea0ecc5e891ff1e62051453585790aea177432781130d12304a120c86700e6037c0f48c43053a21a461284dd007630d400c8b9b01122df41ac824117d210846cb890518ba1dcc4418a4b1a3a395445087c117a20ec462d83a91e62347c0a28a6a8483219c03980df03d2090462141e980e6219c01d8c3501be00645cd808916fa21a4612920122722d745f4824d053631841e38ea514c226bc564908d03d10a6e87e8683230e45ec218864f0aea29aa126c31107bd00ee06f886710d23094039829b188600ec1888c6111ca0932188d0fd1d0a10c45f4851711de317201dc8670536310c06f8019173602245be835910d23094039803b18c243f447c8e8507fa10ac218851117d22f4428b8b5d0766317485489d310b20c4201dc8670536310c4348c2500322e6c039803b14963474752824da2722fa201dc8670536310c06f8019173602245be835910d23094039851318ba1dcc44185df0a822d740748511120e2fa41e38ea505d22984533899b135e24f418b844908a202b41fe81a10672047c107803b049915065cd8b7d06b2220c2ef887901f617f47548c1317fe34542ea84c701e229ac8618431066244e41c7451381be00644338b9b01122df44348c2500e6240c89c8be9078e3a9453089af1592313c2888b5d211a068a288c0e90c26176c79388c10866333a188c9af211a304a14dc0df0032219c5cd808916fa0d644348c2500e6137414e829b0d660b141888be90842144452588830ee6150462e451190ce01cc06f829d05361acc162831117d210844348c2500322e6c7ea8b5d19f20c7c6098d97120a317426fc7d110ba313a188c86700e6037c120c29d10d2309426e8019173602245be8359078e3a945308a67135e34f449e83151106090455984df16b90b16433807301be0a744348c2509ba00645cd808916fa0d645738a9b18c23a145f482c5057210c48c688c918ba1f943b982e91106292c5288a551a92291449e8da31b263e2c37783c508a10b1643380df00e631847428be9053a21a461284dd00322e6c0448b7d06b2145c62e87731106295449e82c5119247fc1fe8fc517a10b161ac886718ba1dcc4418a4b1a92368c52a893d14a234a45228cf905d22cbc5738a9b10d230943f28d930b0e1bbc2c48451089e2ffc1e28f8b129e0b1451d824703de0c443f085b30f52304c2908820853b238c4788c611d0a2fa214dc86710d2309406f84dd00322e6c0448b7d06b201cc14d851116ba144c441877318ba145c630829d143a1be40d68be90842150648288c48a2f4634664843314d5144e5258a53053a288c63086f91d0a06b45f4451190ce21a461280df09ba00645cd808916fa0d645978ae7153601cc7f18c1309be220c5258a5319f235244c4829d144616cc81a85af0c7e18f463086f90dea054c2a1812902fa11e47428be914ea368c81e894712f204ca26fcb7d0eee) (ReplayFast.packedGroup 6 0xec402824104660b440ad424190d600644328bc1069e20146858bbf054600ec0ed815b8f6e3e1a089c86b00320d3c4328bc11a162efc1e882a302b600ec5da8edb022620145618b0b15061e1411184dd19822e9c26f80ed0bba175c25c84cb049a177c5d58b89110609045298b4b05c2122c7c3906508f9137e0d2874489bb0a8c00c834f0446089c3c2886b10ca2f046858bbf00763b6c78a90011f0d0f46151801910d600ec5da834f1db621945e0874f0eda1dac5b58bab044e132c8008bb902be342c3e38bbe82bf1b7c0af42a390d600641518b8902b600ec5da834f1db621945e08113100a40c4152874717562dac3a781ef07a22ecc2ff88831496350c6a48cd7062a2eb41e3832087a31b2c4818d0b149a0f7a151c86510d600645e0834f100a3b6c15183d117661b2c03942a380320d3c76d886510d62f04402815b00762ed408982a317661b2c4818d0b149a2efc3e38bb8854700641a7874d003221ac5da8edb069e132c5d5876b0bfe220c5258cf91c3e0a8a1efcf87177d0f461e88bb10daa342c5df866f05450f4632e8661175a0c8642c8bbe849b006476d815b10d600ec5da834f10ca2f0408984cb17561dac12686ab0d961b542e98bb3176217fc4418a4b13120c8440e863f169604a406080aa86431974151c8611759093600c886b00762ed43b5815b069e3b6c4328bc10226342c5df8241169618147548a4b19f221845d684930b5e3e1c526866f12062eca120c76b00323b6c43580e30bae177c306861311062eb45d98a4b09261a820adc86510d600645e0834f100a0d7c5b5878502b61d1a0afc6dd0131056e00c886b06be2dac1a78223044e1e141aa8b8908820d24440803b176a3b6c4328bc102262014818874517563c540d286df1982039c0608d0b174e175c0558bbf076e18343098143175a39e460084931c9100ee4358019069e3b6c4328bc1022600ec1aa8088822723944788bbf176601e63658d0a807700641a78edb0ef23614432886b178220143a3905d17562b0c5858a83007601e435586cb0dbe1b545d989fd091a2ec42ff82b901b6220c5df8a4b14a6198468e8a230df222840d382a902b501e600c834f1db61de46c2886510d62f04402874700f212344644079803221ac03c808990be2e2203cc0191db621944358bc1069e201482e8cc1174e342c5df803b10ba2eac5d685f91106230452589031a3a44845d9403b80323b6c1a7886510d62f0440287791b0a41745d5877716d6323474886df10be2e2401d8bb300e7240c460403b90d600644328bc1069e201476d87791b0a32347488cc1174e1b7c6858bbf076e1d1426887470446297c01d89af14c222846aa865b20462ec201dc86b003221945e0834f100a3b6c3bc8d85191a3a446608ba70dbe342c5df83b70e8a13443a3822314be0c5c05688c901da0654055401990d200640398089007601e45c98a8f163e2dd41ac824102be20a4402824d0d5647845f08113118623dc4818c2d18420f1c1518c230ef21d1c3a282310aee3ca436d8c1f0cc23a945308a5b14ca26bc69e89851446368c18b863d0642220c37a87770a7e157c84a432190f2217463d42a390d2006403c8b9300e6057c01d880523c22f840448b750482093408988c311ee30b41e3890306b221e43b681ef159226c46a489af0f8e32e45258a61184e1cb444188a1090e177c6428af518f6196c65980c30b8d044e4028359085610c42198bc91e5215dc36782a30e8a3ddc3bc8c850226308a188c90511850b169268c26849b21a403c80730076057c40288c9086210cc79488c1120630848ff8bc91a1630b4120808916ea00645c98359049a308c0f787c70d4a309c3308f3f183d0936434808900f22dd401d807302be2014464843108663ca41518019172647fc5e48d0b185a0ef4460890517c20ff4481824106b21de49208745190a133c4418a55127a112416f8ed482bf21a4039803b00f209040448b7500322e4c1ac8c290ee60934162815f119247fc1fe8431084210cc5e48a9917c20ecc4e982e924b234f40f7888318464904642415f858a093403c8869185200ec0448073003221e41888c230fa21efc6168c270f6e1ed42b9815f0dc23ca4299823108623c44145807d06720cc4070838e82bf01e44348c290622308c12687d1185a00645c9808916ea07bc3b9835900e610cc36d819b1186307c47d8be105d2057c123820f0671057e01d807910d230a41888c230f7e309c12687b50a1e1f5400c8b9301122dd40f786ab058a30843b9807304820d6458f8a8f133234a46a18d49131229443968319062a489431e8645110646442d3815f12c2411a188c6ab10d201e41628c21049a30a4039803b048200645c9887910ae30b43e08c270f6a143c2b983110462026421986db0336065c4618c1f124a198469a863d1792256c5328e54858b0934434808900f22dd461480730076090400c8b93053a0b143678f29046210c446188f9185a0c463e087d1184e308c5a087b50e8e120c92242c5918223248ff9187120e0ff45e48c2d17c23f141de89d1130e1f04928429d88661b44464424d90d201e4614807310d201e44338f9f0f820934616429b832e0ebc23b82af052509363df85ac8483232c1208819103620147948c29086623b446286d11841090646588c3118210c4210843307a2)) (q (ReplayFast.packedGroup 6 0x2a407c43f980c601941fc44df83de0d441254355923245320ffc00d03fd0d3e48c90da869315542ac87248643107423842e195b239a432b403b98ea006600c886b0075061640088031cf5056e424884305920aac3c8830281ff35b45f788d318e902262cd8d948077056c01d8865069e3b6c5dd8bc1030a0c841708bbf011203fc21283548113056c76d8865178206140448bad00762eec1708bbf06420d3c5d98d1503320d52170c32102b63b6c4328bc1030a02245d6834f1ee60b8407f81991a2a2eca190c03b17763b6c0ad8865178206141a78089175a3a4426983210baa177407f860d1ee61514173d08f177d061636e86df1d2102260ad8edb069e06142698e9110ca2f0426f842501fe2ecc01d8bbb175223bc2178ba7032a02242658bab0bf21dc42eb86130692220c5258d1d05ce2ed428885171a59137e1a7803b177621945e082e106aa2efa170c86517823b6c170834e8113056c76d834f030a134c7488865178206640448bbf05c343f47b980ff176502260ad8edb069e06142698e9101ce2d2c07684d10ba2276c06c84cb175617e401d8bbb0ee221945e088e10fa22ed404484ff16d6088c17084dc81132d2c05c8088830b3b6c2ea803b17763b6c4328bc1069e06147b98bbf09be423a28bc65b0cce194c5d844df80762eec76d886517820d3c0c28f73177e16940ad88790a2e15042a2842505c2417426f88c68a8b03cc6be80110e8a1d343bf82328a830d3c2ef803b177623844328bc11db6056c5618b0b1506039c30986171afa2ecc5d587450e9a19bc3b8877f0466073c42f8b89069a220c5258cf91a3a16bc6ed90351e4a1f648e745178bba3b6a26fc9070c690d5646482e1901e0b820c2cedb030a137c1aa8bb50bba00ec5dd80ff17663b6c3078bab0ee2184c1a48ba911de2d2c7548a4b1a3a21945e080f3166a066487e8bbf0a2e2ec463c88c48a2f2ea43338dcb0111137e2ea8eda86ab21ac00c80ff05ce2eca190c0191db621944358bc117661b2c93685d485cf006476d886510d62f04365803b17760d3c3df8bb90fa2203c8c38bbe830b006476d886510d62f0407f8bb30d9600ec5dd815b069e00441aa85dd1d2235f40c28bbf0e9a1d14119877f211d03fe435801900762eec4328bc11db60d3c07f8bab05ce1e2c1908bb90f7e1f042888bb486ab03b42ee4321901e355a173c86b00320d3c76d88651782056c07f8bab099600ec5dd82e7176a0c8411981db0f7e2a2c5dc432190d6006401d8bbb10ca2f041a78b4121810b9e82e880f17721f0428840ff803221ac1908bb500762eec374815b10ca2f0476d834f10f203fc2698e910dbe215c5df8925149a0b8207fc5ff177616243b886e9175223bc5618b0b150621e41aa8e9102f61b7c2ee80d901ce064c0cc8b4b069223240d688830fca203c5288a53177229144ce8a230f8620cc07f86ff0dfa0b9c17181610cb625243298c970d5e2ec21aac8190dba23242ee8eb710ae399a190c01910d62ea4190835517120064435803b17761f4442d8bbe864321ac00c803b1776137c24983211759144e2ea85d709a6039c73d43218fa20c8226fc86b003200ec5dd8771175223bc2ff888314aa24f45298a2314a227b4393858909b6056c5858a8310ca2f0476d834f10f21efc27084e70fa21f4c3ea8bb909722efc4078b410e8a057c3d388c904760ff4126844b0dfe0ec432d8545176243848bd8434849b06ac0d691d082b721ac00c803b177621945e08edb069e206c0ad8ef91762137c11384dd176a1d940898bab049a2ea44778513176616242ff88c90d56145c5df85411106294c51186f50a8b197442c8bac8a832ea41aa885b1711145e4358019069e21945e0881b09be089c01d8bbb09ba423a126c86b003200ec5dd834f10ca2f0440d84df044e13745da8edb1ee6093226fc86510d600645e0834f103600ec5dd8edb0a262ecc28b8ba91ee62efc3e88bb520ba137c5d5451790d600640ad886517820d3c40d88c310d6006401d84410a2621945e08edb069e21e449285171772206c3db82d10e8e1d3426588570f4d145e432886b00322f041a7881b02b62324355803b17762dac1af8513176623b43b98edb1df22ec415c8ac316162a0c28b8bb520ba2eac2c485ff11061f0c3e28a5114a629145118d931ca61bf43f486632381145e435801900761efc5dd451390d600640ad886517820d3c40d8edb0d96232226fc01910d621945e08edb069e206c0ad8ef91762198401d8bbb11921aac7298a1d13121f0431e90651771097e5dd824d8fa22efa0adc86510d600645e0834f103600ec5dd8edb05ae0b4c12f815b09be0934288c857177d0936435801900762eec3e0824c89bf21e43d3874682b7132c82e8b4102b5097e00c886b10ca2f041a7881b05ae13745da82d310d6006401d825f177513763bf8746891704b47da43d18d962302170c7c117710a8e477835f1fad097e3df824d8f6e2ee20adcbb90f7e2ed2089c4cb04bd00ee43580191db621945e0834f00762ea47b98bbf120a044c8788d99149a10947488d850ef23e1a089c86b00323b6c4328bc1069e201401d8ba9120a1b7c36e8ed31d2100ee432886b00322f041a788051db600ec15181130dbe1b740af848d05a2036c0ad8bbe84830b5c1194113822621ac00c834f10ca2f046858bbf0546) (ReplayFast.packedGroup 6 0x29e2688cd11114d297e52f86629d531e248d54e718016005a6ffc5f3184129662c28a5894bf02846438e711bfe0fd44db87970f0212cc52f800e9ce337fc1fa89b71ce13a9e007800b026139c673883f11d33002c2d34e7187ea193a6ffc3f5136e329c6fe4c878542148416d82d7085a109c3a68cb2990332045de833d17dd32066408c868cab1b0476f42a187ea26dc05082a10caa39c46ff8add0c9e1b4c4278da2993f327c63688d7188d3a566388c4d11da31d2738c3f5136e329c735cadd0cad19561fa89b70caa37fc6958add0c9e1b4c1f88e498f0e26a26ffc3f50cad19561fa8ca715ba19546fec00f001637767c48dea95bb003c0058add096937563c089a89ba7310c6e5c87318410fc63698da285430a8442783f50cae0a8432783f105ae0b6c63e85210e99368e00c8dcb18e92a363c18c7c87e3020421188bd114e216c1f88169151a12d2150c3f50cae368c3314167854231d44678c6c814f029c0b34dcb90de30aa6e0cc6f17e223cc6254dad91c231ca6d1c0811a561e5c56c4d95925e31dc63788db1895364e5398d7b90da304c5be8c4f17fe2e6c6218d4d16b934ae25984b700262b7268cc4fb0aaa12da399c55510911486276847f09650286290917b001a34ac3998ce701411cce3998d18814302844298d7a9b2331dc63788dd17e136065f383c7173135ee0508d6d90b22b62695c52122f60034169848d1a561ccc0ee4d5d90e630b2466cbbb10ee30a2150c8cd054135564398c2a9aa7173426a4d2b99ce34aa69ec2e917cd34ae050808105ae0b4c69581dd00220b840a4806110b22184106879b0cc5227644e8a5510da1f1c62d4d2b8102005400884b100c6052417046a18076194600c88711779028629080150d42028439983a11a3200340a2819d0ca239a4295828f095e1edc3be878f1049346616b8957851207721d0c42d085e0032050c6a10a42005425a83f50966019472884ed0c9e0674050800d091a0a242168f7d07421e743cb895710b63a9a672c8cf12590e860ce800d085a105c144848d19ca216c0ee820d0f3626a4360865712460e844534d118742195a672ce5115b12a0e636907918a91a862908a8309da13f467287330efa1e4c3508e6919ce00340ce8ce7001a06642ed8b2c9a0b0d344414ce785b63872350c6a11a0a06746734d078daa1bc2682c6510272339e006848d05a60772672c015096a0fd403186a099c331dc662cc2518b132ce7b68f62984b1f446384c019232212256cc01915152a0e00a84af00c61544350c6a1136f06740ca86508d43004435045218a422a0c6008c2509fa13b425589b70a621ed4050864e936f020c042843f00222b640a48061052a21844db878b1d6526de4db85d5135132163e88bd482cf059c0a44c258e5e30922f4cc85180a30ac2f48c48995b1e3463e4a9d94a231d454e8c76992b00646394c7d8032317c4368c74984b020c2908015002212c4031814915b1300654186d91952193c291857110b2300427e84ab0baa214c59687830cc5300600a872f09612ede2ea8b2c965f1f046394123824604940b680d4965b006454d8c2a95eb1f046224ac1884224e2558c4fd155b13b42ea4a9d91c63132541c72f15052a6e00c8a9990e6317a3f0c7e118212a0e290808307ea004400a84b500c61a860a486568cab1b6432a45218e5e1a8400a85210f2e1e042588551194e297e4db864e94ab21b462748318e5a1f1c5ce81ef16fd148652f88590d422a0c29086d30ae6394453988310f0a25fa418ca5f0a4215cc72886a115061b4c361856d0af6295442c8085002a20c403284b10f062a62528ca9b14a231ca54dc8cd11ae312a290c6a114be2a0c00a864f0a4614c42588783002a12c442c852114e92a6642c8a74952b03fc8db4a8b98ce3154542c7c718e52a0e00a86d9194e148c2b884b109fa1754540c42b0de1297e350801514be1e5c3c684b294bf1cbc350801507ea12cc3c18a5e94eb25fc539cf6718ed297e32786d30db225fc01d4a55882a3b7a528c8d1189120c6181891f10911a8641888530d4127e669b898e93c321cc62749df98c221d45df486b8fa221ac61149d798e230a435a8c468d431cbc35049b78da626a64bf895d185d263e616887318c125764398c628d4320c4350801507ea12cc3c3895c92ff21b476c495d9ca22572497c92f18e22344623492f919e24ba4b2cc4d183a1784617495d909e255e69b889e925f239c626492d98e2234c5f64881910230ba418c72f106123868638c6c913f31dc44ec86d18c122066268b11183921ee4368c5c906320c443d853110ff2164331487d98561ad4624487b906221643b948318d420fd4418486b8d6a3102418ce510c9e195c36986c30742198c4538923082a1bc23f0c66f18811a8600a86d90fc21a82417c8e911ce2f9240ec81d105e2d4c2f68c0e905f17842f38b58903b308460585f716a91fa654a8baf10e62eda3f0c64f0a4617e2350c72f0d411f165df87c390ee30b23bbd145173d1dce72886628ec347546378c7311da312a378c019177a1bbe43b8c2a8d431b6432785310cc734dc582465f98d21efc62b464598aa17fe63687d118e517e642c85d18e5e12d22d6c555095d16a603e807b00fe169e00c90448b0b44a4506454580ce150629587b48a2f06640c983ae8a230b5c21e44ff8326))) (q (q (ReplayFast.packedGroup 6 0x23964728bef11d63122472c8e311ca2f92833c6d50ba92a460508da71b561df45488c7ca0cb339c143905b8f6e1eec2988824a08f0e9432c5043833239ea548c0a11b4e36ac3be843f152240fe21587e895231b54548443f8e5e10fa81ec2991a72067400750338c8e1ed42bd882492ef3d2c4bb4aad97ae39545d04299802614cc14c4a919b562a445565023970e2e948468b669fbf1a140334777833a1b4c246800f05b61d320f4c77703d13f5e63e8d918daa2cb2496c92d1b212cc677a8c1c8eef39543bb40df97a6037c5ec45118ef6227c3bd851110da2cc2656c77919593f3e16d88c09f7b077403e45e58bfa17945aa4eab989231b44798bee8b7316e48e98c6d11d22fba2dccbf118e623bc637443f814210fc755819d0c8e3ef42dc8c8f1f3315ec00745b9887e028475586471f7a06747cc868b1e9219fc2dc855909623f3c7eb86e51e7e26a27ebc689033a1b647844fcf8f2e169a7cccda71a72003a7a4c2851e9200327c7c199032a02ac03d4eab814217047554f89801a3c227bac3bd12ef39544bb83969e970ef41db8b8c9e1337ac00585849d570fd46d380130531392e7cc8f0917dd338e5e78d2d17cd16e621f80a10ab243142dc819d0c8e1b4c7de800f1cf612d467184b08b7302842ac90c50b7213f42ea45b98ab212dc2dc85d4887f02842e0843e9a770b6c7554a939526312c46f8bf09527234c4688be494bf16e44dbc5d51b4522fe8488c4a90cb37ac007800d00163e222d3c78316590a6614c8658893b020c0ca8e690cb110fe05083f50a42369c0098299087e1964427849d033a169c76d44a585fe3a2224ec19d117e1b5436c8265091a1d343f4443f8142156425b8da71a3214841fa843f094a0674432800f093a0fc2432c49d0b4f0b5c16d874d18f91296050855907ea148468c8da7096e13f424e85d5087e368a24ec7970cc510fe00982990cb2067445e88bf0db2297c007429982d606540a440a18e5e26dc252917b087e169c7eb8fb50532028469d84fd093a392c4328a929c973ed44ed4d3ba13e195c1d287ba936f45ec21f85a71fae3ed414c80a1085622fc36a86d91d22323c43b8a928b4f10fc14c80a122d232f432780350072427c27e85db1526169c432c86f148d169e0508299087e32f48b48039006a13f42ed803708562d043f444a5887e0a6405083f5136e452432784a50f6a22fc2bd800f096601fc2d385bd8f2e1e1c41244a585b6323c03e443f887e16f425280a122f60a6467388651a72002c69d8a471d321dec7c74d3b8b7a45ec14c843f19ce028425288651a72002c01c848d0daa34ea432cce70ca6193c73581490a6201848dd87b71e96291c4328a490f1a392a7a5ce6b006a00dc01c864f0a6233cc69dcb411fb22a4a2dec299087e339c0508d3b033a34e400785bd0f26067474c4d3b853210fc67380a122d216f43c9916f1cd616a2151cd3b054539ae7a5800a8b7b3e2c7e784ae887f3f5c05082991cd645ec7ef88530b7a10fc8118d39001510fe21f8f751b45408e7eb80a1053239ac8bd8fdf204613f424e8f8700fe291c817c86f1e51408e84f8657029201848df4fdf9fae028414c917b19521234007800b1cf600e46798b411fbb3ca47ecc87314d53f5e67382989cd70fd44db8fbd243a0fd47354fcf80ca46fa7dec2db0f690a6639782989bfb32f46fe864e9f6b002c2b991489f3f1de463e4f9d8bba175430c8b349f1f21b45354f63904627f246acf631839059e0b38c7718e6235463749f993f231f27c5c551090212ba7c1c39917ad24b64968ce511d22fca7b1cc090bc630ba77fc7c118d93a9e6058873182537761d9839893f31de4491c0191b59144663587c118e10b864368be88543021421a429981420a848bd829905c2051c09f88591bfa193c2888417082a106c4918da31dfe1b9453c857b0aee15b425080671d52221486a89f892471b4c6ee451185420a6405082e1028e37f4327885922f63a9c7b1843d2396144404282cd00fa11fc24e8edf0d821d344918853123e21243cf4f63885a329c6ee4ea7884e10ac7534eff8d8637760078ddc9d4f214c6d186d30b4d37f6734848100fd0a6615088590532198a32acf8317150a6614c917b1dfe37f421f86551d4d3bfe77f829922f637f421f808505b60b344918849122a1a826feceff05320a848bd80a11ec637f46ea8da29bfb10743698dfc9f0f1b4c7c0c00f0016276a7b1c85322f6368c20e8f6318f93dd62eb85d51cf603bc7b9c4cd00713d8e78a902e9dff3bfc3314f5989da344277fc2a122f60a6421d8ea7059a0b6c0428eff0d823754150917b053210ec16d82cd1d4e021477f8f238d82368a77fc9231092214c48f4ed9a246316a753c0851cd2193a688c47f09a9321e3c28c7c85330284170819505321b6445f88bd0d8a248c6fe8a5f859a2124331482f905e2fb44758c46924713ec2aa859c85330a8417080a10c9e39a42a8857509020214258807f053204f403388611182198c41f879b120a08241f982b685430fd41508a5f1a22221415083f514be193c68888bd190e26dc0508ed9124610544888657028e3a9c00786d30de13a9e2598a7909fa276a491c64f1a2222f44db89230d863a9a76cc2a107ea297c3278d11117a321c4db80a1121a3b6476dc3f1001d3b661fa84b309fa195c0a38eb393b6) (ReplayFast.packedGroup 6 0x12c4032820d251d13b63c1909f2292348c65388050daa23dc7ac84ed10c904c6397887f0e5e0c2c3b984b509660fd429080650f164524837864f041a4a34098928f87e2255e4ab822d00194a3636c813112ae1cfc27d528b85060772523c86d148d095612a82dca18f431c5c252898f7e2902943c07d00fe01ec7b1526da4da305a941c28f075d1dce4308772a4f32f9c3e38bea8ee71dcc3978da68ee71dcc27e872f09651dce18592792292216c39784b325061e5c3b952858cde3052941c72f09660c2c93c914910b64a0c3c18772a50731f4397852121411dce3b98a5892af255c00652818ffe151293fc7b5244a209293cc72f07e90c2e185884f0616214c93c527d81d232ca93dc231066149e639783f9061612cc3cb878719c2227c6f7c86d1bdd39b6912921d1cd949de1de908ca3131dec4d443f9a3120fe293ac85309654626427830a87f30c2c42983f8a10f07bc3524defa10e317267bc87517690fe6050830b2306121c3a7872f096a12cc290806300ca13f43cb879d20ce33dc4808855118a230c1fc86db231211ac2378387038d33de8c18cf710aa3bb445f8dc11bde315c5c28c2d174607bc7e34def9e9629844ff8ecf1bdd22fe45f8c469f8f17845164cf7a306491442a8eed24da22fc3378c57170a2fc45d181ef19ee3e5a6e0c82f1b8137fe7e38bf71bfe302a917d22f182549ce56e8c2ca4e321d45d9526d98de19bc623522fa45e31828c1c8ff23053d2e4508f4b179a2e2c7648bc2a4a3419c77c857909ad46fe7a591bf1715493e0728e7a86171cbc185524d813239ec19b524b815200d2813d02717b549165ec8bcd0cde2f1a91acbd1080a2fa243ec87d18e94876298921c85e30bc415b5233a49217c290dc035006e34927dec531243517c63db8de71f7a20922f2c6530cae1b647344395872a24fc4f3439b873630ac60c85e716c50e6e2f28c0b0be22d4a13ec39b07320b0413e51c3801604f490851bf878e2f0a799c1691e6545163bc8b2ca187238c6f54fb3a40e248a7afcfb3164d34f662f887517792b76610866f181529ee56e8bac8eef34f45bd44fb93fa13b67be890a8617470c861830b010641bc734852b0bf10c2e8e18859061613b427d91bf18f913b618591c314f61ddc3cf84fd09da216486183f50c9e36447af4add87fe2f7a3bbc30b238621648df430ba386430c8a28fd72386216418591c3218612d425983f50a42018c27e86571d3e17646d1430ba386430c8a28a7b01421b6436a8e690cae21647ac84b509662b74032878b1e22206c1858f7d0eed48be3378c4284bf097c5da52258f6a0b543dd435b86860d6c5a5522190e22ed227dd0950d8a32a4870864f0ca613f427d852b0e3a062c0b290bd242347ec0334f5f9b4e12d41fa806300ca195c8378e9f1ed200442ec8f5f0dca1ee40428290a3d3205c7c951d3902e46ac03e51c3a3a647a48e1921118f948560fb81dca42329ec8e991e9238647f685a879ea3f7205c140c2810f6d47e60a1807aa3d737ac2c2c00d0b09470e3c58f3f237e427c25890e10f6a470c0318813032e42f28f4d1d314f61e9c3d084fd09da46fc8f480a123d6368c79f823f0db622e45a087b705a227f28f5d1d314f61e9c3d084fd09da46fc8f480a11e06368a8f4cf3f0baa33ac36b8e7b03ea1edc3a68281167946fe79f8da7096a0fd403287bb20de49248df51d394f6198a8e8c81b044e1d328e7c5c11b4d46e646491b90c9d47066498c40a37315d47344f09978610245d34d098376342253dcf09190e29ea8dbc3bd073546ae92487b694f73c2453d8a8d2321457e09c814322be019a8d0c8711d214536327914d0cad464684f87a30ffa1ed28afd01100f53c260508a7b22be42d40508a7b1e12457e3c1823f213e29728abc333066200d41158e7aa29b065c05351458c9e450e42c83f49d97202417c8c00976f08c419c4a7b976e3b2c0508a8d213e12c4259806323863a7c0cb8c870d421e8c19c823114f6368a89fcc4916c617dc60c513190e22efa894c6071a8d43ce5e7840517cd2ede870878309da13f45db50e1a13e12c42ac864ea1b72f642028bf0a18f07bc5d150c38d12369a860c2f91091219636c86db10c942f60058148a12b19fc6d34ecb81423b2c84a90b589fa13b4850d067165942560508ecb1e13427c25885591b22193a765c783100a427c25884b311863be4464806300ca470c41f86db0db20524008800b0eef0a5c16e849d84621bc221fcce311421f1c76540a18e5e02842e0843f1e121ddc24e80a10ab212dc3cb8f99909e198a79ec6c30af93c263978f990142156424e8a91087e431425a84b10d121a2c27d878720ca10b42178f3d1e113e663978f98a0d7495484a85d89f3302842ac849d15223e6425a4a918f1a1e5c258449d8e5e10fc54887770142428424e8f998d12198a3bbc4810f76339c64783a50cb206747cc449d8142156425b84fd1a322a4423f8481087e127483590b51b461ddc2ea50b5885a003c36c88190af942a65da8343173141ae8358c7ca14302842e090a0a14b0a1c3dd50a18142156425b8783087e2a44240847f1a3231f4216842f001e1b64405857c9e931e443cd84b09e133d2478450958da639ea24ec19d0939424e11e8662a12323946258c7311e22fc2548c0a10b822a42835d06715013cf636c88151e79)) (q (ReplayFast.packedGroup 6 0x2fbc1e38ba09ed73dac8134ff7803234f27ebcc0f0b122fd27decb2d1e4e1c3c8334f698e2611ba635cc6b173a2d145f54f5990e637b2740cf231881176e01c80350bb517463bd8787096d169e4398c428a231e343cb84b687f3169c09886470ba20fe436a86d30a221e4c3c3927f1f31144674083f90da61b542d385d10262191c2ac84b70ef649fc42785109d0304c434485a707f2174432385590e5e43146658e809e930f5c1d543f98b4e213c1fc4c9f90e6316a1fccc9f0db61b642e881310c8e15641fc872f096a332c00743f98ba2327c39781310d161b6c36c80a10c92191c88183f9001e47a43314e49a14a198a64fc5a7026215647a48689193e392425b4f49993e174474acce11f5621bc91c8c28999748943314c9fa312169a2e8c5a7026215643c6879710a612da2d3c5d10b4e1cbc6fe4a8d993e3a522f2c8ed17d90f861f08cca8b4f04c42ac85c10b4e1b542f28a8d096d17962d386d51f3d169e09885590b8245142d384b68b83170409845d18ba204c432392251db63ef400786db1b45174609880a1061615642e882098c92440c345413182621204104884f0bca193a791c7c7188929d653a8ba29db71b4c36b800e9d031b5c305906a9bab15ec4114d2b8d861b1c0074a939882239c6294a75980e306c5c28c57189635345b247338f0e012a29ec53d17f9179609884810e661eec2f249f9976619bc5d648d9a50a311246bc3a7059211aa399c13109021ccc10487970f1a004c46c84b700c63da432b47338412213c3994773952631dc62688eb17e51cce104878d0f2e236425b80650262120483788d70cae04fc05087731baa1b4c007888510aa1ccc1fd83a690cb29544ef87c710c91dce10487810f1a04c424087bb11b241bc46b8d190142245453a86d3001e0be444688491bce1dca46cc8530411235e36c85c5001d20f65fe8c110bf62d6a104c13104121204327483586020dbc23443f19a26368a177c83d0e390826098848100260824177865720de1eec02d88a710b21cbc83786571a5637f447b8a8c85df04c424087bb12460bbc36c8131090241bc00786d508fe45142d3880d07e21e1459643f187e21e8a177c13109021eec4fc8ad884ab095463a8bef11be312212ac25511b2235c5f24255989a23c45f942098262120432b813f04121cbc837847f014220d436c86d5001e095440d83f084ab036c3cf87a10936019c1f082ef114e22e412a48358262120439787bb106a37f600c8a8295230a4c16882d50e9920d60988a9100ca1204104872f10b234643dd906f08fe00540508c7d106a3b6c404874d059622944244ca7972207bc5b94835914e20d48d3874c952304c42408657027e082483780a100ce0f8454883a6907f2e7460a8beb188a38d45af4209826212043dd872f0412198a250d1d10f4d0826098848104121b5483786d9001e11fc4068b2d07e312743a64209826212043dd82090bc90bc61ea827f05e1082609884810f7641bc32b83f118fa082425083d3107d12863bc84a107ae20fe791891e841331f43c287830ef220fc41a813f08fe00540508209074e329c032829305a21d32204cbbd08122fba653c861096d082625080150412019c15b8a9184fe3b6a431c22505b9095613f8255056d0fc609884810f76195c09f906f08fe028463e878507e2218c85883db07a615546fe800f0606283a431c3a710c61cce164873290c70054548829287e331f43c281310902195c8378f9f027e028443183f1001e202465380650aaa43041fd4ca798fa04c4240906f0cae04fc7cf87850142218c1f8800f10120e8c03382b305ba08c43504863802a08246538067094312844314dfd90122124165874c994f2a441798733056d2a460078a0f05560e9a523c7c70fc1283e2b6857b109121964388bb88e6709fc16a873300cd1eee837921d244a003a2d4c8e7002d04c6098884f0b511dce1988cb28be3295462c45c591fa3b1a2d4c5a90b8a179639786628b8b04c43c6879724e916f67fb8b988b5304c418580a10bca16a465e864f0ca6496c0a283a3056a16f444288c48b7b15445488531061616f44ab92328b7b1544548853100fa16f43db45a98262213c050830b043e1714050830b043e1cbc2d4872f0262214c1fa45c58bca04c4185878d0f2e427c32b83a30f721ffc2e245e582620c2c050884f0bca193c2a892268b7b20942de877b213d17962f280a106163bec39785a90c9a0ea22f2c0a106163bec09885c511fa1ffc46145c582621e341858797213e45243c08a47141d16a68a48a58843f394432692828263087c0988fd68a43195c1d187ba89db1b6c0a391c91f69087e10f813106160284327865324b617142a88531050e1cbc2768f49074e0a1c0a28cbd056a17c40a290f71f1113b6397821f026202843d08e8118f9087e0988c7d09da1cbc18580a10bca051429085a90f36427c653800d101a0a2410f82f705b916a63978131216a1e8a290c72f026247f2276c30b1bfa400c2904131861602840988f3f047a1cbc2d484ed051e00342fcc145075d16a63c18785232113b6397830b09da16a48a191488b8b193c2a885f88a4345242d444ed82621cbc185823d09da16a40a391491f6a0fd40cd85c5015513b665e8a58896346840ff41318e5e0c2c098878321c2427c83787730f0a452405084ed0b52) (ReplayFast.packedGroup 6 0x34f42c292c88393006462a8d9118da41e487e81c9003231f440a88171a321094966923391f6231287ec0191b222a0c966885b00322fbc0e48c7d102e205468c92cd17422cb40e48d910f3e00645eb8c7d257a48cc8a180e721fa1a240788b63189230645de92ab87fe42120e4c01918aa364463681c920f14a3605d928c839331f49678ca9003231f47fb81c925554b3e9668c7d11462302966c01918aa36442ff52cb8846109468c52c995820a74955d2ab11914b1e2ba8536a30f461c34188f90c9e15d470288c48543020c15052c588622322280c6830a02461c40a88170316194a12dc1390286019c12d807aa58723ec46052998af215d4242807ea4a3241c6cb51e7920e3d424ecc57923cd02a605489d90cb2154c32940ed9d46450c73d819301da03c401a8659046e1ecc0ee43e789fa0f9a584cb0910ca13f4327865303264a62584cc7d10ca4a6c1f384d716124942960d1ab238601f28a7cef9229e4a6c211914310c92b0656088c884cb231416d8264a53b231416d929c8b0b20547a2426584ca10cc2c252bf902a198a95ec2db2536450c66791e71cf54aee0c781990249338e67192b991423a843e883b717d948ce32981932285096e0fb81dd04b648ca95ac423084a37aa957c52b22bd16160058584a29f108c94d8e7aa0ef029c2e3500b983630b485b8ba29b2341dc63e8d9118fa4ad463e92b1003231f47fb92bb00324abc2e88c670aba4ae463e890517de31cc5eb8c19120631243c78c050be61e445c18b3b15e62a9490383fd2016217c5d0500b8cde34b4533893d14b624fc53089af13fe430481a83512016403c8a7827904f624aa95dd2bb240e10cc68c52bb8862481a95cc85d255d4ade2178e9500f541de83b8c7c8317062c0b290bca3a3154c32c42099d16203421691d1041213b2957cc7d255e4ad647b92b0a56723dc94952b1a5422cb2957c01918fa3fdc59686d5240e2a2c21984310ba23462956c3b7130e4162955c4311a314aa67cb92a790c22e82930c42b24c247ba951c00d001e2832950c6d525464a8246cc8d918d14a967cb8b72a5474a448a1906b240e203482152a18daa4a448359207101a4a6c432529f8862230a94ec4331bd54a6e36a8199032a4a6432c443f887e1f843e388d8a533450c52f529783821c8294acf7b00f94a4e3ff88c08f7714cc3dd52918daa2302939cc2d24e62f846968bc8a2df1b6c8b7528f81c600d20c1c7f11056060c64b528d8166008a301c3b1114d17f630185fd181d4a2e0a3807e8a0b16842824a179fc235fc7e986d30dae123233ec053142e19f274bcc5d1d2e313a8e5d1cb0f69165634085950e354a161648848a2db45b409f927f85a60ea2290c27f074d110e2e88443114e195c8378521244a0fac85e44438a56110a87cc00f21f13e4e4018f929b130ff4202840d17de2ef42f7836f1b1149d61eb9226a4ab01fc29b5239a47200321f3c01507cd48e640191aaa46707dc14282b6a43b2f446968be895d314ac72849f79d2a2ba4005458b93ee162a8fec145220642828e8cf7b1c4e2922823d0470f71469e0a38e951a4e0ebc36b828d0015468621484271a31162e64b858b034e1bea751c5331d45129e2958597094e1a1c2ad5049801641221e4c4bb24b50b9617283c89caf0f3c72b519d83561bfa8c8c3d9114d186e33f861a8c0b03bc2618038815f02bc5a9860517e946268ce8332a2ff1664033436186be0d845a35149a4022de28a2c6790cee251a862c0e10069416e70390c50456416a8a1c5dd09ea175a87bcb9106862eb2862c1db1c0d43061de8396a16b0d641b18b48946728cc18b4409881231d2850c68b0ca54116217842d0016411283bd0771b22481a504ca091d91427e5fa866f17f54116216842f14d6219c822507788563fda835c6d921a5419e40588c69fbf10a4213800c9f7b14cc24287b50af249fa7d9ce51051e077429887b705b22092751c4c30909149e329864f027e149c0334e95828e32f488183a90cb21a2c65881770aa61aa2002d103000939261ea8f052515001600283a88a031c84280871e9a33002c8224cb18d023f7a584c5dd01ce18d2558d0770409297e59c85dc936f200c8bc4865801e39ec8bf45d18a6220043da425d882a09722e0c52d001d13f60328ea287f30cfc10b8b0886171f3c4aa4283856a0fea098c659028e0a0c13f8039099a0fc2050c1310ab21444185877b07f217443448781014213f4781866289fb144418581310ab217443bd83f9218a495434487811d290fd63bd866286170fe409880a10616231445180a10a220fe41858f031f650fc600781450cb10c2e098830b0d120fe42ac872f218a12dc27e89b686170fe409885590e5e43141fa830b0026120432c816b07e10fd609885590e5e43141fc8a5f0e5e04c42ac851107f20fd425b87831c910fc674f83f1029114461fc80a10a22219465883f90b8204c42ac872f096e2ac44d448658b821cbc0988559096e13f486290a118f914462e0872f07f202847de851123063992288d0670b8204c42ac872f096e3ef43ce8511096a005400984fd1a320fd41fc80a11cca19643428e9f0292020c040818b24fe08d4391889314e60cdc43250678b8204c42ac872f1f7a14441fa83f91c9339943428e4900cd3ef62e0872f0262156486283f9014239947de8c7ca007)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6e040829aa0ab246482a502b922a40aa6e6c6dd1b992abe3388aae805317ec01441d183a2048271ac5f71c69080e46882029fcf19747f351e38daa478a829c91920a5479e3c19218903f1ba440f4a1786d6285a221c90f0885467e40b9294a2c71b448f344ed89da32f27dacfb519790a6614c91689fe3184c7f850058c1a458a7b5c59b200929fe1188a7e94fb0e447b5498f8882263a477c6c114f9179647785e499030c346404ce5915233926a9c5771aa525fe042919e890322a44bf41e38902078a95cc08d011e114235bc6b72563069c37c52a38fde325a13ec09f04f90c264278308a267175c89985dc8c0b18542eb86050ba9280e5018ba4a54321347a0859ca02b2eb45c48bb3202a2d2a94dcc0f11a23072934c8fd1965402e8a1926917b2402c60d5269a4a2450e8a18c1c95eb2bd4623525190da373a8a1cbf3174a450c63b52359bce09b290ec58921113a6e3138cf78712225a4c7d1db068e2d22184c85106111ece5308f4a8be30a84464417182e2067a184c3090be21ecc53e889e8113244c2cd8089112d1ece4c785f1861233dc53e87b30be129f630885d71eaa23fc74d47b38f6629f467b83090f662c747915095922e189c1c388969eb30ef41a0910c99ef49ac3d98a7d1eb21ece1848913243a33dc1b9902b0f661fa267bd21d0612244c0768cf70c22175c3d9859b01130224391871b02e206340e24cf78fd233dc18440899226166c044871b0232443c285847f21291c56180826d04de075c902871508e5487618480ed1226225c30887e901da244c44b861119ef26a448991831af233348358431086633da8edc33d06822d3a74bca67127a3a4a5cccb991cc62d6a184cb01061133de005800f1d6a4b1c03185530292194a184ccf706123c8a67bce9706130c24621886d18990c2667b88551352476c6308c1317d22e6c7318308a3b726a442a8cf7113e32cc4369037183a2fcc6bd8ba499ef33dc8a7c373196533de67b89a901da245444b86150ca6193c87e8b390bba03c474f8f33083a39ec2ba8569108533de32d8cf7119624544d4889f196640dc42a8f4b14c227fc6e7886d183a31345b38fef174933de42a8ad519ee26a444f8cb3206e373c4368c1d17e6450e6268d7b9cc62d9a67bcad510aa03b44d48cb3206e0dcc44b8fc70c2a0c046bd8c1d189a33dc62c51238ee62f446308c6318862fa491a8b5d243a47946e44fc79f8e05dc0b884729f8f1aa4771c55710993816785811c83931d8c5bd40ed81da213c0e44d5d81de447267bcc09170e35345b34c5b97ce2f3c5cc8c59182231045ad84052109224e5d28c091d822e1a3cec87117650726076885103910c26659903716b907260e483091d2d1cc619f83571695099673d800b02450726076885101da214c702830901da3f1c0e482650e621e748a186150baa3a6c47f890113be448c67b47319dc603b2132c7e903933f1c0768e05061223c40e48c5b11fe230413292bf2539099669b8e0d04c9072607681c92286185407780f10baa131c2618e9b1cf6176c449843120c5072607681c90e6222444628e171c1e10cc4324c5b98b63574934879d22471f446e08bd5170249b45cf8bed03de0d443524c5b9aba316c93450fd8ca6193c59c8f9ca1b731bc3f68c76a0f32f6460d8c772017312c5b28bf11746436c8424fdda0162d92501cc1d185e280c5b34fc786123c8e44f886d1989141601c807f0a090726076873111220722738c00d1ce13b8e3988891118a0724460929b1c1e0b6c4324ecf892630226f6cc0f11ce305a632c00b2545316e6f68ee30fa23704601926d188e124c95c8d651d9d23c64808d968f1b1f1c632430981da1e5c1848d7918b623c4076878d061235e463187990f2e38144d487b30e6218646bd48f1861203b46bc879711e2316e62d89a891e303b41848d790f2e23c4076878d061235e44368c590f2e302460e849318ee2f6c3cc8b870e9e31343378e05174a0ef40f78d4d1c763f1c5b3833f185e40dc5e04e0590aa03b262dc60b0e611e7e0eb80368e631e7c2eb430981da1e3418480ed0f1a1cc44368a729613234c5f34831892620c2478c9a90f6718446a3879f8baa2ce415b473181da23f4460880d118a41ac95087e908663f72280c8731e510c2662d912318c103b663e80ed11961cc418492b30e3214043cf4719a5661c646368c4911e62fbc9619233102a4b2a38cd2b311de17949619233102e2054212800d0016003c38c8a568f430ac415a846e861331f407683090ec216e49288ff68e631cc43d9830910ae1e823d9c0ed119631f43d9879b03922cb2477c8ef11e2311a2f2c5e517c91ece39883090f3f215c3cf41c99182072446247a5999234623cacf2318951cc600c83091b59144619f8ba0861331f407688cb256107264ec8e0481db364400c8c6d01da319c0e48b2e856f193c8ed86588393215c0e4425b84020ada076c1c910ae07246c88c7d0612096c3d28b2d102e2054288873101d9096e12d8c7d00320c2440a88171a3210940e48b2d18fa21743ca90ef16110c2612d8c7d165a3d148a7425b839200646c88c7d20f2205440b8d1921fa45a4329864f028604e429587b31492019c0fe885f07e6096c18450fd98fa006483c8815102e346459680191b2231f494d88c5124a1c3c6a380f11a7941e600c8d9118fa) (q (ReplayFast.packedGroup 6 0x358c078841515fa0cc47918e3d1936026490d852d099a1964327813f109e1aa42ab85590afa2af4351891506021e64426421f9966213c42a92e9043e0c2436b86d31cda3dcc8a1886d04413dce0748379261a3f4a736c84f0ee62154974821f06121b5c36983771cda089419a80e9201539b621d924c94eb0bdc112826c84432fa45be8b5d245e0d74891421f9966213c4288855043e29d4974861504423f7c7368f8714e539b64db8e6d22393b6e93f83ac94eb32cc427877310a22154110821f25d23f7c53a8edb24f22154428884f14ea2b541e388d914c248147b98e80a40b215456a90cd16a6329c5274f739cc62d7a76dc855109e4ba47b986d30dae26dc7368edb001a002c447930aa2a3213442182cf060544ce4388baa913b21b45ae4221a5d222741108cb2a23b26dc6f985d725f639ea110c61506ee3c8c1108e3d1be6291e0788e7a913b215410f884f113a214453992e91ee626dc2e886d703fd227644e8cb291b3228452388d8a01f3e7432c4f73936e403a44ec851043e4ba41bb8e3d109e2154791900f1139088679183771c321774899833304421964214848d028e3dca791c3771c7a3c8c736500f8ba24bec4324f8790da304c6218be916ba2e6c7318c609e470ddc71e8f8696bf2d7c3e38b5a9b9f077c1344aa395462fd42fb8b50954717cc3008b52847317542eb8b390471087e10f8cb2942f2f346078be516b22e5c1d98dc2868f2f7c5a98347175913de1d985f313a6287c80784491a9e2a8c544421fa5d2213c490821f223a215444f84f71b9e214479144f78c2a03a41bc8a170bb213dc44b511da5d2454430c884f10aa44728a8c21f0096213c9748855142e44768a19251113d087e42792e9043e0c2436b86d306ee21447c48663044a339c1984a17942e03a41bc8d5d02453fae32c8feb0ca5087e10f90fd909e438e4288662a0b70ddc77e4f878da61b5c2e780991c3139b636986d7001a3e1a71ec4271c7935461008736966b0ddc65948259aa238d211ccb350cb1087e42a823910a24adc44c92e9104a18548a8931514b2447410f91510bae37cc90280e71cf63ecc871820d856a0832412c23910a24adc44c92e9261e39b49888a59111e087c9748fb3104a083427e90fc904b0a3c82d8e510f6e0cc429882db10494c4697492b7261e22648d381471a4e223c9898cb2a61f214495b889925d24c549879310a62f175459c864ea62b214473692b684734adc44c892110a24ba411c86151e1a3bf41bb8e6d22a2276c902821f8da61b5c0068ce7043d48162eb8df325f603ca8a8d1a7028e349c8a886d719ce002a8a8c1471a4e175c65e92fb1e9e438c73d444f889e2fca11cd2b710a222649749151009239b411c9205111e222c14780111f6639443db879f0a622094167826ca40b4c3c974423994b24c448d381471a4e223c445931304722ad49029158a62703bc213842901320cd2736c8991cd94c4652c91a7028e349c26b85d50bb21b5c6738e7aa2a34adc44c885125d218647369151261f0a3c72887b70a622ce441282db043e17528a8d15114b144769748e6d223a0a3c7d98e510f6e08342988825056a438a88ec61514b218147c38427234d3f7e81b80e906f23f4c3698fdf22394c362468334a61700d401b8334a56f213c44f515181c6051c2ec8d2709ad44c6238846b02de071a3cac79518812ba614789b70f6e20040068145075a2ba48585033a33e00341d092b69f7b44c463b4e6d8a6639b47de9225206639927e6c75b22a1397e04c8e7b1cbe3a426bdd1030525113e6bd8c76880f0f1c7e642e3880e0b8c22753098b122a2441949419282251c02081eb049d4c1e36d842f118946768ce8948a60b10bc95b519fa33e051c8e452b7828a4a0c04086db256e4c0e29983f0a33f205c146919f260314cc3de50478db2485c2988815208d4bfe23b91031c5602aa711c3331c460ce24b2cc1d12ca31343378cfd16862bec4ff89af11024bf69468314a5f702040a286530cb2154c7a784fd0d520eb40ba89f725f214dc00a8292a5f314cc147807aa5ef189c89552d3920a4bdc8358e8b25964b4a97bc905118a41ac96546f78afe1bda11cc26f04d60b2c11c52f58c8e47a425d52f3922a210a978c7d117b14bbe43a8ba8a5db21dc5da52eb88624b52974d2d7165907ee1ba81fa9ddf0e1477752e78f3233da882c6232209441e02391068e2b0e1438a805ea5cb2fcc6e18b669b0f244c3cb859b1b0d3d0e5f38dc316b53c6648a838506023d0c372819d1e314b8e4378bda9c17108c70552e1870e18a48d752dfa16e2d9a96ec87717814b6e1b9842124994b6621192d4a59f002c00792cea5af2c044d452d591fa4b4e40688c2a5a3002c007800d14494b3e0068a70a59b0ecc6e18f97168d4b261598848a57f2d644758b4ea57b2f7c4758c0e9317251c4a58927131602cc18b831b06a207ca201c4031bb9380e05d8e02a38702ec2d943c18fb20f021fbc5e107ed41f60a191c292ef0c344bb4d5d802235727c3c6d71f0d0936046824c82c710c40b1429b833a0a6a46ec8dd20f9445e407823f1ab6230436f9116a52b203c47f923791821b3c461819d222f339c4fe40a7814e445a38ac9190e2927de0a389f6a43323ac91b4505806614128e1c5852385235e20b88d69f13003c7c4424d803609320b1c81b02c5) (ReplayFast.packedGroup 6 0x18148714c6b9022334a52cc5750ae2384a302cf3f011115e68e88e82874b03cc1d285790832105c0064579909e0224302877b0cc60e9442780890af21652302c0f3109e02242fcc327083215e642a92fa874b03cc04485790832105c19383a51ec515e642780890bf21dec33183a581121e1c3bd884f01e618140a28147074a32bc2bc460581121e1c3bd884f01e6196432985530a661aa4673817513ee01ec2bcca190af117e642780f301120c9c42a8e6c864f08e42468ccf0e8d03ce04480f30f0217e46c283268bf303cc4278e9501121e042fc8083010a201c0c28a310e8a133c2b5807f04464bcc3c092351da917e60448781064f0c9c52c8915109e3a540448781036600dc2fc84fd0c0a003c584c2f915232024422432781121e041938a599b6200344efc14500090c9e4278e9501121e040d980370bf20c9c24183f10cb2202409f87470d520b2c2ab8846806f00dc01c87488bf3193c32981450472120c01c4327909e13f404487810e921d144048de70526051442a8f4f075503ce0448327109e3a542fc89df0106134c2ea85dd0c3203cc1b9833110a2222c1178e6525321d124efc84f0bf221443318a59011117e6044884f0bf220c642889de8d47133c64e45f98bf243f217ac385044e0bd413345f98112213c74a90630bf206cc11e8787106117e6427877b03650c9e04488510bf21a8c4278e951cca2a4404184d31e7e17542ee83270c3203cc4458e10952302242fc884f1d2a214473286a314b20c9c42a92fb1e9e39cc7b1432789fa4a1c0d284850aa61aa4548832694b33a54831823d11df003c0068a188d4732f432786530d46134c47785751f3a384c50c46a3997a194c42a884f027e051452c8f63245e0e9c1418957034a175444586a294b3194c09f81450c9e32f48b4852b1432489c14189568bf317e44288089109e277e79f866291df021404185c10c9d219660e8c09174a2e1c5b3802918b117e6044884f10aa3a5497d88650f0e17e47a781b3074e3d8c351828919dd2196427885110c917e642785f883673a54831823d001e003401c81b290cb198c74a88510112418c11e8831801e15e2351c7490e8a0b6441145f990a2198c74a88510112418c8b485790f0e06cc01c85959ef6204c00641b3836613ea2bcc4d509f6204c8f543098e8e08b40ed85f9243d0bc61bb8ee084731d246f3874482631e2426a8cd1026107162ba85710e8906163a385790e9104c626a80370e91022611080890d8a0c24477903f23050226110808925ae1b04184408990a22154427822113521b043088f550bae07140448917026237cc81585951cf6105c17841318d82175c0e2931716721a0465883d702620e9c20a8417047221940e1856b0e45022611089a90d8218442eb8851030a1a8c3cb80888d4726a411086c110a2215442786a30cc6419489846a38d821a8a0e2c145033200120c2c9a904421b047aa86110bae214442a8ad5109e4c5c59c865b196219640988145038a08e452c8fb3030a277c41883c718d520c67b388311e01296632c81450cc6472c52c41c5844226a43608f55167219640a28611262e32c409886850cb6175c428885515aa213c81b81c51c92244c0c287230b26219470c8427074e0ec444f8b0917be30749028a6116892c264188c0917e6316430f8b86906307245848a6112ea2954418886d17fd392611089a90d823d5459c8659028a21444278e49199e1ed43314e49909e1b0442888550d47296433142f187ae001474a8e49074e051409f86a305e1392655a92749c33392470c507f8bc628b270cce7b1c313ece48987991d3539261bb8e3c94b32ad40028e95027e489c89182831f66296255ac0650d02496a0c2c1850f71130648b86231dde425488342f1956a019c72482f114b213047c44f3da29e2d922c7c00b20fd13062c784c10b823cf2977c877175136763639062839336740e48bfc8e2b244c3cc87151d3601220e4c1c9189d4ade489884498d74bbc5f44b0998d622843e38b08a4ff0b2c42252519836315c6038ba3170a00a45b2524d954e412463292d1259e00a4825523586060aac15983a68a43148403345279962149a917ccbd051209fc293807ca4374bc45ea5197859e0b243db5157870e070c97b4e1986ee38642468332a29f422c5b051319962496a891c53322d24294658511d867a37c2831d00b028a3a54941807aa0170204041930284432c041104fdf883623127c3d19f0cc539b604192fa953f0be44224221a5d2088418486d70da6087c7368a9f19653c8e48a838500be0c043cc8619108a012491a4a9f922a0dcc7b98a9f1d6702648cb4e6d90a2213c974822106121b5c369821f229e3e243318cb3083a2bf4198915705a20b649804e07a4e2310a6c9ce91166721d45354aeb81720c6a54fc2f9083a44c252bca9f15d62ccc4aa4a25952e2b8c5958954943300e401a85dc942714cc91249f39d66186453889f3144a283452b8a131a9a2862110c2211965326e1a08e428c0b020c040814500f60fc414985531e91088642a821f082a213c97483731ac603c41988fd310a20884369924d1bce0b2c168917919350886110821f082a213c428837325d23f4c6b180f10c0a0cc47038d928c0b18543028df320c60032703d2750a5639447034c9b875e3bdc23889150cc50886974821f06e6))) (q (q (ReplayFast.packedGroup 6 0x18414b4a4b97ba2eac5628b7083d307a46028c4918da31cc5eb921d174107a66828a4b14a6347451181e918de312c7298c069b3b3674407919f1ce63d14781842f13f939ce36c86db13f9367643f88591b3a1de44298ad890ff217443f4d9d90a6367437884ef064a47fc215881923fa397a6cec8530db21b6c42e887f100a367447b8ad89cdb0bcc724c59d108d386611384dc9c0b0adc29b8feb00c63a7a2e6c6d90db617326f9c8050cc536c6113874a9b3b3b1490f45f1903217c26bdc805199935be21892428b833ad42e08a5924a934ae1a88b4699df02b46f84cd38db21b6c0074cb1878e4472584cbed1f622fc2418c7d110612ad647e866294f31b6436d8f8893e7310c4758be893bf1b646ac49579fb20c263c083089097240436d8f508d47204c7c245cd89aa08e22e2c22906ee16566ef8ee08b1f0714241823887eb204c3de413181e604c436d842f13bd0e860a2842f096504c6079808902621e0447e85c520d60c26402921e826303cc04481310daa1b64184877b0f0e116c1fa83a10015116e00a800d09aa206c7be43f581e604c404483090ef61b642ca83a1885a467c92188f50cc50c2607981310db2022418483f5001610b46954309801a0e8440d830887eb214407981310db2022422d88f507ea10b4921445b81e604c436c80891f0e0fd6007803682ef206c03e84c50e8904c609880f3011213bc0bb83f50ef6163c22d800c8b1f02243bd813102ee022407984ef0b1e165600789fd18ca005c40792888b1f03cc044881900fe1a8c7148e6482ef022407984ef0022051c65e800b0cb2206429885231c5205da277c42d22f90fd642883f5001a0224079845b903238a422d43f581e6022401b83f5064e45f400743f59032133c3a2413181e6022494a88ff0d8a460c6ac884f085a0e846f5800f0b1d03e6181884681e703e409880f30dae0fd2259c08118d504c604480f302621e0439e84b3096f36c400644b381f202240988781122a03cc39e823909661b9442884cb1e4613441938855196234ac4f944b38e7a2c24006884a826303cc09886d701f20fd673e8ede85eb156425b425d85560a4a098c08901e603e4098884f04ba0bd43bd823d1e7e3e2217ac73d064e08e437284d10b9a469c2ca89da84bb022442a86c10d860bd43c4877b0f0e08f402580991cf6493412e915685eb1b0c19382390b2a1b0c53c884a8263213c04483f5011203cc39e83271ec618146b782cf047203e442a82f5002a255c11683af074e2144324864d07ae08341c2826d09de04c425986c10b46156a17ac08901e61cf41938f630c0a35bc11c803919de13141d3808901f2425442a83d510a2082c17a8d3724a103e6079808901f21e0439e8ab51b62003436b819d033610e476f4ab5811203cc07c87810e7a213c42a8ab50ffa40048b28545027e35ec6698e27006d35ee1938a79243d2ad604480f301f20a6c3c0873d064e2ad401b800b1a5718146b74ab58f021cf4009800f19de202416792b68e7b15dc2bd874481f3213c079873d10a203e40a2819d2506198a07cc08901f21cf4428909300191cf6044885501f203cc55a877b1a5608f47c4814519a601ec29987b501421cf455e4d2b956a0fd40444ab590a22ad2677c6e5034a08e255acab501f203cc044866319de1b9411c8327234e0692677c663156a022442a80f3028a067466980370a6641bc7a783a899a7066c0ce92fe99a322843e88d8099631b9478a823898d735ec1d74ab5811203e407986c704720c9c42590e314f3204c14687bd1ade14cc01c484b8d8e34ac0058036859f0b3c16587468c0b0b4416a874681f3213c04480f30af615dc7df80f908b7181433140f98112215407985770af61d1479f86d30d86021404180a10d4629e47da84fd1e9e0a4c8ac40f381e6022407c845b0f02244c403923c90634bb461145f9a5ba30ba2cfcc5316c22e040148c028af3134c7aa4527a12a245c311850b1dde011a22dc84f011220c407c443d983a4b7c61741b39e86304207cc0f3011206cc3c0843d01f200546d8800d07e305147f540f981e602240d98781087a03e401b85270af2167c1f8848308b5167e3c0808104fe0c9c1d3445b8af202240d9878101e610f407c83a50472051422d83a88af302240d9878101e610f407c80370a4e0e9448982b3108a2024007814508b6001221ec7fd22ca44c21d2c1a51ea906ce87e808901e60e940d98787109e10f4442888b21fe063c2ca445b88523b7a21ed0630b2906ce1d2828f01e6213c044913103660c9c2148145075a1edc15a81dd0e863d5476f43a581120e943c3877b01e6213c55a859f087a116c11e800a88b711644098f8888b3389c485443da262018442a884f0102402c6ce807b13ee063c06b88850c4e1c8a1d2c0f3109e0224898885500c210f4040900b1b3a01ec4fb819901ae0e9430c8d46874b0224079884f1dbe0e9421ec32703650e962148d9c81f3051c2bc8cbc81e702241d2878101e631ac00880151b6217e404188071b0a06145188745044608bc0ed8109009610f407c8855122a212c22d845908a6225c1d68e050c59327664e8c1a995f018c7a64c9d989617846164c6b81120e943c085f9100e07143a28659099e4a2a2fcc3a5109e03cc04487810bf105de27e86a9052605dc8ac46058a6231aa1d2c84f074a) (ReplayFast.packedGroup 6 0x28421688c3124a181445283a6814310b405089251185028621688c31ee20284062855b0c9a229476d40c5a47e1482039c073018a032c36289030c35032e06284ff0ffe032c46581a30c6623020d1c4ff0196232c42c88531c164242065c0c509fe1ffc03988530b1e140c34580cb120a068a065c5030d16031427f87ff2022389c0658073094e072c22c807b22be031c05581991191072e281868b018a13fc3ff90111c4e196c0e580cb10a601cc2c788590412116403d801911920ff40c784331d6e16fc31080c303d9116627f885300e603142c780cb0396140c3ff868b0c8e40447138d190016286422c46478b2214c476a4209818a1ffc42c88530b0a4c14104450389fe32a442981cb019603143ff8f011a3239ac8b4800d1cf600e4679845990d23ca2104d21f1e69072e065885300e603142c784ff0ffe4b147fb8179810202141938f028197214c27f80cb02f234120d1c2ff108905e606289051c15032e43080cb10a63412065c0c509fe032c42986d50ffe116459640cb90a6031427f80cb0d16191c7c98d048197214c68280c500e613fc25392110db613fc06581cb018a01cc42c820907e61b54429817901ea140c0d18ff682f304f40bc40cb818a01cc31085c7019647ec940420990a6031427f8019041118ce36d86d910b2214c72546099b3a4b4a2edc5911085170e48288c08b7f31245d08bd718e62fbc5b18aad23ca41d224bc229092d16ee73686588b4310bc464458f8f0636422a4c2311b19068e21881a28a0b201466e422b886208ac19c41ed824207b4022838c83471fac0d145039b1a1e0c116817689f72c1c80e8b0289db0bdc43140c590fe0314362867f0c9e14ac6878ca90a0604f4276814309f642f2281c87f018a1b14687867f195245a428188531d3206540c98f031a2a2cb2281c08123a513ee83e91fb214113d63b68b8088b302840a4c6050f6d031603980c509563d52062c87f018a05242c786890d0e01cc22c85bb0b8613d4009854901da13ec40a85a10016140c87684d889f721fc429893911923d14212800a89eb214c43f80c50292163c2dd84590d121a1c03984f509f6141475185db0bae00340788ff68a931614982800a8a0b214c43f80c50292163c59644fb810614c475a44f590fe01cc2c29033260a152222cc87f0d12214c40b8633119105264308073018a194c0a490610b8e1824429887f08b22cb20a4c0730ca621643278e6f10fe14ac8b48ca90c4205242e38505019640cc74f84590bae03b426c8502818b217442c80c50c8e1a2c43f91e914f10d6e6408c831741031636a80c51d8903de1ad914716910316039887f101e39cc52e8a530db61b6436a885310ba3824572864d0a5603dc2e3890b018a484207bc5bf09f602ac07b9069046213d2572d14d0f7a171c16886050f162b9252ec53314b938260a48e090a66242e8d5890a94a7216436d86d910fe214c8cf90331d16334c04c800b00722d0443f919f14a539b62b884831fd5152600785048a8715242a186f49c1345342e38a5d09f701f427d822d09eb13d43a34a5d898a1212290d16d0a41052606186210b8d01ce27f8a5d1ec61ffc0398e09029101ce27f8f630ffe2974039414990ba214c00c84ff14ba3d8c9598c730ffe3d3c5eb814901da315473680831e02218432d868b0d0e2e84556859d14c2210c42389af120a0bf45f78ed39f2e2e0a736c853003213fc52e8f63256631cc3ff8f4f17ae05240768ed30cb61a2c3438e6d0a6221843dc8ba104e24b4c90b83fd12ed39b67368d189da7214c00c84ff14ba3d8c3ff8f4f029203b46548ed31a313df62118817118d3d8e42e8f5590a6006442c86449e9f006427f8853233e161442c8f4da60a3462780d1691e013cd682288c89e4745a432984d7032633ca780c64f255e194a49cc85912713b563dc82ab108d3b4e91287b720a20b244234eab98ce3aac6394ec590a62cb2755d2d31dfd3a5617d8f349d0720347694e4b9d16367686190f894bb214c36a8149165907ee21881fa8bcb17947554a5390ce29aa0a4c85d029213fc88b8a5d120a174448186d525663c0c52982991196203c4298d9d0cb61a2c343859d0f6e404467382ab143227f442388610866063c3c2838d200a392c00c8c5518e62e0c5eb9087174136762e88f030532203c32786530a56065496089fc94bb217427f81490daa3c0c529829921c2116433f91291a1e181c0cc907694a7203c36a84ef1e8a33044fe45c18daa021426985f124de17022e6c1431fd5052627f81490cfe1b146878ca922d23c0c0ca84d5091a2d020a4c85d09fe203c6ce81491e060a6422c85d109aa2d043a2848d05ae1e140ca84330f6e4284142823288b311642c7c80f11823c0c42986891e8a294c492842513f91166781880f1952194c2c7819513f9052627f880f1b3a214c36c86db1ce62b3422c8d6d191a0fd40a485cc87eb203c1fa853309aa3b9c5a043f587ea2974169823e88b31b6436d845b09fe203c73988530942135400984588943128411c47718ee22ff2729c76718a9294e40d917d0c67230421189248b1f214c40d917d1182108c42c892489ff217452941498096004c2c787450e8e453432b847f0462171c0a484ff10c20e343198165023935b64828ef09a0b00647454a5390a635b214bc01309061d0432b82dd0292)) (q (ReplayFast.packedGroup 6 0x48b22a4ccf91a924bf42d743c18fb245141e0452191924454462450783b608ca281cc0f17be2e4483a8b5289ff3c0c407843313f90f861f08d19085e464c2d044f3864a10ac90b90631cbd0f8640a853107920a1c3dc4277803209dc1f08eaa89bb20142e14277965a015402d807318f60f8400c8c4917de31cc60c866f09ea09dc26e8bd71a5a29844ff85af0de210cc68c88191582217c21991e702ed09de02a83e109ea0ff40398c7b003230ac6248bef183231cc337805b09e6287435b8c6716762bcc5528ba11d4a298452d89ff127e380c81a84dd17ae1bc421990c11a3209e413d82770aba40b227ac8c9118a201449244dd80aa137440291ff0de113ce6398c6700e630643378d1d1d4a1f1c91444dd87c2249402a8d5900b64c1c74c44a7a3fe10ac8c68820855b0ab414944a191ee4c1c3d243e1965a015468583e1003212766338857215d06f6644822908b606f466a445b8452137222cc24d09cd0f8600c8c6c86fb088c0c24263841231b427a8c5284133d4c8678b8282ff05e46368c530ed6300a0bcc2091ca630120bbcc0509263152053cc0f1942310202dc05500e6029c044917d19ce029c02a817700e60224040881b026245f416b805b1182021470288870bad05de02a808100e6029c044881b026245f416b805b010a05dc0bc912d168105de0428073014e022440d805522fa0b5c040813100b6491c7148ccd0cc5029e02a8019014e05dc21192d31192205c6d64177814e01540bb843100322fbc03980a718323124639866f00aa05dc2168bd71a5a296c49f83b707fa0e640948ce7085a0b5c16d8081010a3fac02d8ff682ef2314464880d1249029e02a80a7084648ca053c01906fa2f5c02a817f02ee30ac0398c19189202040428bef014e4b1421888171036379c07691991d6a098c7378e69090633cc2ea80d901d22d8c31a8507008e1c5c5d083b3104a370a053c01902ee30ac05388171c3a3be2053c01906fa2ef402a817f02ee30ac54180a710ea317a053c081010a01cc8be881b07c20b5c02d84dd1c0a3fac42f838d0096175c053863487eb12e473f43e1810202148be881b09960b5c679805b1c090df602a842d118a232416a837d114a43ea1bec05509de3fda14bc3b72035098e0428e05045601f20bfcd0b02fd08263b2877082ef17240bb8b2c82ff20346c888f71d76203447b88c682ef172402a917d08621bc202dc0130e9a120c75a40558db61b6402a800d19a6002c01c805b00e602240a4c09d18ca02645a08a41061244da04ec77b0471026e3ff884280b7341402ac6d500e6016c40b809d0112026c02a8dff0f0e052204dc0730112205c36c86d5046241a43a387871426135202ac05b013a01cc0448107019608fc47a890125aa467c36a82631dba026c5f09273175e30a45ba83b700a9026e13180730d561b5402d919f013a022406592d5047e24041048edd25de3f041db80730112041c40b82b902fe19bc6968a6114ca299c4ff8a0b144624f45888f5f0d6e444437a86f9090e292c2bf858323da06b43c384b902ee172c04d8877005a25aa0bfcbb316f20ffc0bf837c84c7016c04e80730112032c11f88f50daa1f12104c05b013a01cc04480cb047e23d496a8817182e306c10482310e8e1dec772420980e60274044805b019608fc4808bdf25aa305c0838b73233e2f1c47a8c1b076e205c5d68a7b158a05fe95689d0820f1e2435140cb80e6022440b86db0db21b5416b82d3064e2d043de87872099027636a92e900e6016c06581070daa31ec40b919f05721aac6b6801915e62cec6248c2b183231b4639866f1a0e0c9483484b90412298453289ff1416288c2d985cb0dea1be404e817f01fa160c4b5420997ae3954088c7d12451041e47d8e0a81971b5459686d500b6205c36c80cb0de2152411883f50e8d032e02d80cb124a339c11f40cb80b6205c065874f0291032e039801918321b546158c6d00b6467c5eb8bef18922cec55288170db21aac68382310e9a4bd43a380cb18aa041c5c187a705d2136c42d8ba1155e0ecc8558f9703de26c46a48d2913a21f4c1278ab31629041e02d8231102e1d3425c87470862467c5eb807318321b546158c4918f61b64355810702221e2c5d089e913ce27b43158c0509aa0ecc6a48a07144216242998dc30b961bf48a68b6301b206840e841118d46089c26e878b18aa39fc60240cba2e61eec26a405b80e6016c065808912023bc2065c6d5165a1b5402d8d6d1e22032c0884177903636bc0bb40cb80b63c446b688691b59016e039805b101a032c04492d511fa1e0475d40cb8daa032c59641e98cde3d2a065c6d500b620340f48779019507b6279884683d3016c683843101b62b620e5c01917ad016e02d88511f32016a0d1c2272335016e02d885f1bf9016e36a8b2d00b61b5440d801918ce31b43df8c55093a45ca050c78b1b61016e36a92e9014201cc36a8c7b0db61b64355881b00b6196c6fe8857124a230c6b782d7064e13743a781e8818b3f5c60b405b8daa016c4928d6f0de1016e05081a3018a22f442b86d90daa1b6c25084d50906004c32b805b114d068e36a881b019712743a340c590ae1b6436a86db08b6206c05087a7044e1d3426a829704c6374437840a18daa028440d8b2c814310b436a88c3124a03140508b2c818b12ec32483e08143) (ReplayFast.packedGroup 6 0x16c15b86f0872b2d342f58b8a865710ac4624277801e002c0068a4082870ecc806898a81970154362805b00ee2cb47e78f2680ef206c460405b80aa240c47c892280ab01cc02a88cb00ee016c044823f101e23040658e7280b701dc02a88cb00b6205c948832a80b701dc02a88cb00b61d8413b929280b701dc02a87190db21b6c745805b0286110c3ff8acc8657015446580771c2e1bc203bc055119601cc03b86d51182231416d85c30b42276483581310836179203bc055119601cc03b832b0112277c1ca83a10db6212c6bd8dc08743002c007800d21f20c242d48dea872b232c778924310360b346e0878110890cae03b805511961d8484886f1056e0a64835860884ef015436c86db1c9501de02a88cb00e609dc15b80770112277c6b783090016003c00690f9002e23cc96d836c80ef09dc1958e8500ee4ba2195c05511960adc2f2906b0532016a15bc6db1d790a66406929e84ef213c37841438db61b6402a8cd312d101de36d86d900aa3c446698d190016003487c88ed002e20144fe405b9a32350487c405580ee0154039808904ee203c46089011e06050c098805b056e446475b82990ca6175c19588910e8d0a6603980770262016c02a808904ee3c0c40788c11202050c15b843505321e1c3a3916f065713f459e87b6856f3cfc27f429980e601dc02a808904ee203c0988f030532016c15b84d516821d1475482bb83b61eda13bc07710a209da15bc073026202244ef89010be109de03b814300e6022402a82771be62302150c48309a909de0a18ab500ed050e427807681db21dc5f0407780b601cc13b8019189230641d08bd700ee31cc33780ed0b0a34640a18cf301e2039c5de8b63054209dc03b80ed00b600642c28d19028633cc0cc8ef90ffe19120a1c14301da00646248073183201dc639866f07422f5c13b805b00aa346415b80f1086614846b38ba1077a0f9c5b180b91be20cec19942b780b6006468c814301da31240398c1900ee31cc33783a117ae09dc02a8bbd056e0aec96987ff1e022fbc290903d1a5a135c5338633127a3a4c5b142bb803201dc32242b780320e845eb805b1a32050c0768c4900e6306403b8c730cde09dc02a83e716c60a8642f8ba1077a0d040fcc0b91be1050e0768019189201cc60c807718e619bc1d08bd704ee0154781880f09a60ff49658bef1a5a0edc52d893f20b103b600c8c4900e6306403b8c730cde0e845eb827700b60154633814313b23be41fe82b719e6478c296839501da1f0463692d317de0a8469683b7057603a4195832f14ce29245b185bf127a06b46e4844d06ba0b7c5c181f904cd0e5600c807718e6319c02a827702860e8415b91e30a46020c1ca85c0856f09dc02a83a10286276477c801918ce01dc639805b0ae236b432c92d30f8e446415b8c54828700646338077074201cc13b805b00aa34642e183e1177a03c467985d707e203b42508c550c4213f431584c309d63fac39b81430c35128603b801915090f8613b805500b6006468c85c31df231240398c1900ee31cc33783a117ae128467980e716c60f8441092d317de3a5c69643e187c2319a250c01907422f5c13b805500b634642e18ef9189201cc60c807718e619bc1f8882125a62fbc69683b707fe296c49f8399025216ea1f8c27700aa016c00c8d190b86319c03b83e198e613d41cac4dd1dfd01de00c83a117ae01cc60c8c4904ee015444c83e1256631b403b9217102a14c4693885b07fa4b0c8f1812917422fbc25c84c70f720ecc9168c0504e20e5473f407787c20e8400c8c4904ee016c02a8d1907e213fc42b84331df21f940788cf30972317c7428bef25662f5c0398c1918aa31fc250863316c6216c03b83331742083c19d83b3017228cc39d44a181e233cc25c8c5f189201cc60c881f256631b46028f230b12196c3a843f19fee34649598c6d00e63064781819922f6163c67985d70cb61c9c25c84cb0bbe05dc6028e331cfd0f8600c83a117ae01cc60c8c4904ee01541f089d91df223041fe88fb17de0a841f88cf301d22d8c842849d90b62e821f8c9d9118215c432343e18032015413b805b1a32170c8c6849d18d90e8600c827700b601541f891ff07c231cc2798c670742202c77f43a180aa016c1f8827700320f8427983a087c310ac46291ff07c212842ba8646894347fc68c84a707cb0f9403b43f18032016c02a84a107e219347a643f1899a1c9c00c8c4900e630642508c730cde09dc02d80550cfe4b4c5f783a110163be41fe885f2452400c6408ea514ce24f422482df07e219247fb43f187e215ac6c888468cff128449144cd8942006402d84cd208e3d32266c01909422a2a1d0c01900b601541d08d188943006402d80550942215c1f08a8287e3134c26883f11a310ade02a89d91df210842c2867f01da016c03984c70ae213342b5864f056e13f46d588470e6e0c0c1308251066919fe04184d30b82148c8f1464d902a174473346498ef21d12150c9d905423be2323c8a30c9d17f62fe8b530bea2d621f3d30500e6039c3198cf31e460f9c26b463381ce4612315c0731ae2135c31a885f0e6e00548fb82048c4303c467985c3208246e483787370906186e3cf80768b8706640ca85bb19e5168600588ee874305141d080151fd509de13b92e91e7e09dc02a92e900b613fc378458f9132)))) (q (q (ReplayFast.packedGroup 6 0xfda10bc045132505260d686010dfd02762a185ae81330aac13440398cba3fe2019c00b1d31003e48888a6801b0c0448c8d448017002c53580170a01002e005803303fd002e007800d001600e40a44033a05e005e006800b001e00cc00b80390132085c7488265013a28343df827716820e02132cd93042f142430890f9001a002c0078033002e39ec04c821711e6236c1b681ff06e6345a10bc00d001e002c98585090c322a9c006800f001609945388e7b0132337c82580b90c2243e401980170c2a4b442c48217138a26fc1b9837706da41240d682e9007a1dd46cf897312e229144f689d3143e456c2728ab321461bf48b382a9058e0f148754509801a3e021f0c06522a100ce0198e9107c20c2459944b18f3234321f0c4b10067003c006800b00660dcc985403380160034007803304ca3ca44ab800b001a003c01982650bea3ca2132c60b13b500ce006800f001629c41f08eb306ee39ec04c8cdf2096099455380b9007200cc3a98f290d46022428484ab0c2a1b8c2ea4509801a003c0058a71209239ec04c8cdf2096085c9688d030a111a8e824904b154e0034007800b14e202e410b803901321a8c66d8a0d1a064b423a9c00d001e002c53883e10beb21bc0ff44ab8c4617d21f0ce7b0132337c825836d04ca2a9c1a98217001e0034005805511fa49844f191b113b90996007800d00160de49854217842e214c74c42179d32177c006800f001600cc53884ab1e52179c553821710aa09921c0c87103fd085e006800b001e00cc01c85df1d3229c42558f290bc243e42f192d10bea005c2f38aa707c20cec1c3837907020e241b68e912096412417487530f261e1c5068a6b03de085c12389990eb3350c6a48e388ea73a64006800f001629c42558f29006600e42ef85e325a2214459045f58f2e4422255c00f0bbe002c00689da87c3177c006800f001600e4019874f095629ac2fa8d190ea61d7c3ac83e08beb17d496885df001a003c005803900661d3c4288853164117d62558a6b0eaa14264288c648957002c04c800d001e00e43a7874887c30f8463292d10a12142c255859b14e217d487c49358c1e34fa485cc1d0cde31da477c6db0b5d207e422881f1085038e07380e3096e00d2476c2cf152122e62e9819b0471229630a84cb0f0e175439e823903361762448c3b1231521fe3e88c3c90d347143a4410da04240c4073810c806f322426882290efe061422d9199006e10e48ca8a4690c7245c3118eee909701545d88be3187230dc3ff91e0904b2c8c02a8b4290431ad43568bc100aa2ec240fc59d00ca0c0a3ddcffd143d1e962b985848f3f21dc610477188fe454a3b6cbb110ee307a3b5c87117611d9660780a70b7e16ba3a8c86f14e51cee16788448e33409c53e8f088e2f2f0c4698bd88dcb30cc61e86e18f8e30da36dcc070926315a36ccb55184239145f046d597e2199c5ef46c5985a234c5f046b7859e3692351c649100e0272345c6cd0c22175a082d113012b0254082467f90de3082310d1031c560ea230dc3b3202624d2304cb4b175235dc5d344a1807627fc60e84db00e618843048c4d0b5e19bc25046098c56136c0398c59061a186c3048bf318c61c543c0909510c9193663886478fa21282310c6210c57213c6704621983a17ec5b385f3189a136c0398c590c3618245f98c630f02425230dc61b078e128230dc4db183a316422089750c363ecc5c381ef1b42335a30dc9af25c9182660e89ff12ea1d5466b81ef170e3ecc5b385f1817217ec2da45c38f264272004c0091831170673c8c3d1896197460d45bf95462fec2fd8b588b773f8419a83330d9a1b2424645a98f1217122d0c1c50a6d16160cd84f48a5b3584644841f199d148661e84ff986613f63e88c3889eb1b8402a86e489e7015463e44e7861a2b52266c30305920b341d3424d940233e44f68a1d09ce093437f44c38bae039c2d044a7889a225c428884f18b231dc25389131849129e226808915aa03cc5ed884f18ee17145e0885118b2225c253805f1849129e63b83bd183a232c626866f1caa29844d785eb16ce299c49e8bf312420cf488e8935191a259405681a11b0a048407381fe889b0e241c2837f089a0ddc1c284a701e62fcc1bf8ba5178230741c48b6717b60ecc6e18877185e26cc49d808901721b048538c090bf616d44288072894f0dfc5d28c1d06ee2f041c48b6701720e145f9833b187e129c626884f18ee0f1c3338dc3140644744d9892d127621442db8cb3090e01cc2658f6a894f30745d28bf316ce398c250c84f18ed1136427914288872ce491243f1878e0ba447491cd08910ade45c88bb033d032e429808880e730747678c5880b705dc60c405580aa016c362807301124a544278d7b21c5016e02d85850032032c02a86c500b6293446088c5102e34642198d3c8197015402d86c507e20adc06592e887e33fdc221805511f20fc4483805b0d8a3c0c88c8eb70de231e46a3444380aa016c40b86c519ce23221f8c01900b6467c7a643e795f221121f0c00f1ce1032e02a86c507420adc06580f10b410e8640b92c4856f3c0c21884fe819701543628d4719e6183c387916909ad016e00c805b056e31b483580ca856f006463380cb00b620a459789df00aa1b148c340cb8032032c02a86c51a32016c15b85c31e4d0ade00c80cb1a32) (q (ReplayFast.packedGroup 6 0x2a60448789109e015442a8f9901520e1448a8301191a044c11388631e323f1c329864f1dee366c23881950065089e02f87150c59044e0448c8d0b520c0448a838500be1e2430886151b0a3f1c0248033108a12c436b87431f3a194a054cf99011238ac11380a92102044c36b88088153022442a8e2b0b523e643c480a905ee10fc054804908e609847cc82f700aa03cc17e8295044e0772054c049044e21540448e2b0b523e643c4826d015200541be84b70dae0154079888f1c0a175a054c0890c1218443608d47074a15e40544609867601540798719109e237c8a142278112215471585a91f321e241118227087d11ce04488551c5616a47cc878905ee18241358223087f022402a80f3109e11cc6c281a50066344c52580d90bbe18443b98c5b20f210fc53089710f8e20fa304cf9900aa03cc04488551c5616a43c4884f04a2466c41d889715aa18443b9914320f210fc5338795127a21c43044e2b811201542e6c5a91dbd11ce008847300663c5439e85cc88e71b5c23945cd838a403a239c01301061732012c47308d6063c0124bab90e22eac5da4e2789a21d1203bc8c51ab201dc70ec42f006508de16b82369c1b07bc2f98ebe84bf21c412f4a2b931228aa704ce791d6137f65bc8029188137ae5e38b4d178a2db40148bce9bab1a8c31f4dd195463fbc2d7827716b536c63e892209a57063c87f4cb593a223722c6c58d0cd232d44b74b6996d22d3c6958b4896d32da41ab835316dd2da65c6835d16d136be36e90d29b4b39648c54d9d97be2f947f78b4e9b272fc45b28bbf1746312c60d92ab17b1364640a88170065363e09b83ae87f32d5c61a8c0d17f22e545d883f916ed35ce6b98148931f263c8ed8b8c9aef2f2c5e38b4d063e2e2a0afc15f1ba907a65f88bdf17ca1dcc0f44d6d8a3248ea69cc23f149a067469c84f48be32d1c24985f097ff3e6c31e4b7d989e2df45ff4d4b86660cc47ad80110469350634b85ee866f0be4744410f821e0cda686cecd00652e6e6868bf296fb2e6c5be802916b92eae5c48b6b175a2d2c0148baa9a6334c45d84d3f90ea30d2698cc3317f22ddc5ca8b5713b63032693cb9117be303c5b98bc716a63e5c6a58d7691bf21c446f4d0f90de25a64b48b929a1b21bc5f04d0783de00e2679d16b19e60a641b64d05969e2e340148bde99eb2f8c2028bca815702ac03d48df97522ecc5d388df202933ce06d8b3323190e565d38395178d337e461819d118103ae5a78b6f00522f7201ac0eb0069337616c927e99b718543c384cb210233562bd8a4a99a724043794ccf918a10940194cbd838624642394ca985321b3a232c84708ca210a5bfcb7f0f8e2dea650cb3911850c8617c83208d9f365c8b186ce9907335c5e2427784ee2d4a434c8690e891b3e367803298f3383c70b8c659d1a00ca61bcb931f461ad402a8ba4947b067427a488385620c0a151c2a311051f8e51e87e28b5b13a42d64b338d9e2cca605c77522b52ce62bd84f496671b4401949c392b6270a597c5771643066c0194b158b2a0ddc01d459584521e142ca42bd86ea0af2401c85118b1200640088030065021e1a8808695f3063c0c6833895cb30c44688c3e959b20447a34ac59182230c763819d00652ad61e38eae95670dbc6b14aa7884e475a3b4c2e90ed2091a21dc083010a10ea548c85318392a1e4398c3490ff21fc6194a858fa60932541c86d186929f66018ec318a510b6217842d006527de6ad88c524861b7c0194621902e14020a4c8f30b1205222a2c3d9074d080e7858620818b30746078c0d018a080a1e4c5d1136e45943da87b70066151497c8cbd079205d44fb4a7992324a5a22ac425084600ca0fbc455194902660fb8099242908b6019822d2492204c16e4a7189a229ae2ea86c91497176445c85d48e3b063438e45fd8bfa44fa2ffc0af0bbe292c1cd85d50bb2066c5358a5d0032315442d85fe94d71e0c11c4a5d8efa08e639e823894a721bc5aa4a4b8736132c057c0af16c630642fd8c049493316462086b1186529066b285b69467204440980329047106401941858e8e06144114a218bba175c26586348fcf0674743407f8fce31b203ec7850602099a03dc07b00fe01f40194a1980e62202509c7fd108e153c3da4a0da47a00ca4fec5991085279e3fe884493c71e1477949df87ae106423749dd84521e1486e49db83de0cfc7218cf5235927661c38619112d271630c80e90bb23f942eb49bf8b4a2264626890b110228144ff89b514c239544658a9d1b2a26a461783bd061a04245b390231eb216a45e041098f024b844288f670ffa40043da8843090604224c9cc190cce30ea404c809100e00ca4c5c7210e3e166c3184973950e17724b5c4c91eed25a65aa8b7517ee302c0148c2292cb1e14119495798ae1da45c24939987230a45cf8b61188e31bc2f686ad035a198472e4911920e3bc2182c2ab06091e4e1b58fd28ebf240c36588c68ea71e0c6c746fd97e601545f14497886210cc24b80328d47261452d45f5808a3f840748e31032238b22a1c45b006e08a46448ccf03320cd2284c0550f6e1ed48dd80652349140636f86dd00650e0e1c18d3089cb00cc3678e0c86f70dec1fbc917112d0e066e185eb17510db6219803283670c341d9831503664b3465342c797c62ddc7cb8c3284ef124c5a842658b12) (ReplayFast.packedGroup 6 0x184458e884f14e22f6c5ec866717961b046a385791eca2f4407780f1045e12dc3a381f501bd35de4278bd90cce2f2c02a92e2999b089c5e441238c32048a40bc4e5102d2f465e88b01223d32165e2801917ae1c9c6668c851795333602a826117b627747b24c8594c200645eb89ff0cc23b0c641c853178d2ca60e1837108e1268626985d4911f213c5ec487b86de11aa38bc87b174e0a6459988c50e2e2302113c87b174e213c4288bcf044e23fc90d92eb1666231466687178866202c8de4227844e26845d38853178e213c5ec8667179602242d4865b10f6244c3c0871706f2189c44b47178f02244c56a885310a2011c6f584ab0c46166c88284c90e361adc0c891bc844f2f6c2e48853178e213c5ec8ad510a2215443d8ba70e2e2d3485b89ff14c22d147508bc306e601741138dea8e2f213c5ec8bdb10a62f1c4288bcf15aa215443d8ba706f2189c4478bc30e2e3a9453089751342244c7d988970caa1d3c3cb8c829343213c5ec88f190a23a82447cbcf190a42543a78bcf25c23ecc5e28655092641fa43dcba71c9600645eb889910a649145e38851179e2b545e6887b1792223c5ed86e310da2d345e88a7d0b5228145b689b51b7121ee4288bcf15aa21bc4398bdb17a201544d085a917962db443d8bc3120223c41b988c31cfa35f4199488f80aa2b544298855111e10846eb8bc30dba3b2453089ff206e35da447c851179e2ca472e8333111e22242eb86df23dd397607891bd25d63212371c85306f20ed430c80e91fa602242ec8fe10aee06743714e598efe14b46f04b21853247841b784211b2e202c5908332935b124c4d645f586ea185c2fa431981660c62729c8f909ca385c59988c49c972f6442781ca9c8b0c945e18e4517b6213c5ec88eb179a2c7476e4e4588821c5c42791b48313061c0c48f829c73183c5354e338c263f82718c8f51185025604a85b29c5b312c2c48c6e89ef23cc27b48d591e64c22449c8d51125048e1da81228b1b02dc2c641b3888206ca715c7fd1e890fc61a883f08c370cf430d4771802a1dc26c4c84f1b11344e6898760956b0d4c55a44a780aa129a702c80f146112ce0a084b2981723cc605421f80aa087a0a3c0551351031e40787b480f7031c03d413b827601ea0a0c14100f503be077807a8187030c03d40c1818201ea06ac14700f5004e00980d48297004c0a540118022052a07ac01101e937665a98b5723162d926cdcb770cce2dca36ac6d517c535a632e92b09acb021404084f50741357648386ce9a27232c0b386cf9c2e1b3a67fcc3d18961ab4616493992aa24e266dc3530d492b264aa8b6095472d445ac8ac91fe516fe55185bf181d002e4808e0b1956383c36f800a9957240470588c1118a2054212800a991706842284c5b98962fc40d68b649273370449c8bec89cb385c21984e4902f23fc46288c3102e2cca57ecc1b181a2f1c5a98bdf2432303a564cb590d622d5a485c90b189929f63378fee827b04f403d49d780662044518478d8b921ba4356878d13ad255604b8b0101c1048e07483790096357442a81228b7703a41c385ba8ff703a42dd478d80aa30e2239c12f12a90d161a28afc80e301bc03887fa812f038404b8472888b4a54331409798b6025c44c844510a2198c11f92950842370204bc899012e4a548714097888a025c5f6885118a6316c210823f0f19025e623809718b5263e3148787112d025e02a8c390cc2214c60b898f0c52214453e885513fe025c5cf498f888a214c60b837900aa30e4330885510a2225c5cf87871d4a359453e4445959223d447f8c6f131e316c1bc8d8308561114428873f066623242c285731bb1316e56488cc888b360c2158231066603946be8e7b088a1d124c7c98f00aa30e447a8c6f12022fb447f8c470cc2232c5ea8c5b1d4a29844d78ac91f2e2e042d488cc98b721545cf4afd83de0baa564c84f01c22b2442891170cc52b2642a8b9f18de229407080551872232c48088ff17da311c3308ea514c227fc428885314fa305a4c7c85118a5237e6b4831485d70bac75240e1803231b4638886d10de21c462e8c29177603841dac3790c323f8464583b5034b2bf40d243b58c32322c2698fe1033a3dca197c0d3083e1d2411c832f0769038600c8c6d10aa263c00c8c6d18e203845cf88df182e21c45dd886d18ba16a42cf498f8032214463648df8032214c63641a5834a174c21c4821833a0c9a070c0e1104231c2070c01918da0384580487b8cc220fe1e38ec919222b22070c0e1003231b43c385a903162332070c01918da1e1c02a8c391702213c428885315aa062c6378c53182e30a44668667134203845b08db919fe42da070c78706f20ccc07080e51afa32aa41dc8a51601208600c8c6d10da21bc62e88a518511e56638887b0e3321442d4884f04bd18264288089052a3e6479f81070065170e0ef90e888e7213c637443f8b8631c2105c20b00ca4a821d2c98f16962e241a98ba886fb2ecc4108bae84c3214c0d1c0890f1209840d18d6101121e241be80331f3201546c28ede86fb01541be80a884c302a404480551f322024130837d9dbe0a5630c80e7234509861c480e524bd03ce054884f01e6186402f86628317336c6ab40f3909e02a433180890f1242541c4805501e624541808fc71e32193c3298c8d1b36062c01981950705))) (q (q (ReplayFast.packedGroup 6 0x226456c8d37101207b416280f1076a21545af85bd0d163a04054822708520ccc19c83730e8649e42ec8e630c1605520f6c899059a34da0f0c74b046225ca072cd3701ca201c4b5853c81cb14f40f682c51a6e1e0c44c80e5098a1372072c53d03c2226469b80e515b2244c504c379131d03960728d370f063a044f0885506f216f419980a9064e10a411349e191322b620f0c53d11322d7c0f08ad903da0b1474088550b7a214c05482271a6e22640aa866f14fa27fc530886f1d9229cc379927883c307840238d371132166c4f080191516361c311891310a600cc8878191069212d24f0cd3703c2011c44c8ad90b36188c4898853149103960f6889903c234dc3c189e1097213242628a2924f203945af8047139a006454588550b7a28246c386230b36244c4298b2f1493443c6d3871a9413036416288991d0216142f68feb0dca1ab43308a090b95039607284b7218928a64f084c903da0b1444c8d370f062f245248bd3033628a2524c2c51a6e22642c28a29a1e21d424f0c1ed058a226469b878309bb1d14166c8050ea107b669b8783099638440f680f1179907b644c84cb0bb2185456c41e1913234dc050837715b1028611492230f063b8492f8199006620241668a7503da02820e4c6d70da600ca0a1c8451e82209a054c85302aa34dc0a187810f2e14f444c80a903922dfc1de8e3b17b1050e0a19279113202a40e481e116be137402a86e5193e321429e44dd8152050c93c81e116be22640e483bd14e623444298155043f19bc0fc41e19a6e245444c89d9058a1d4469b891513b20b144f084dd145220149314143913202a40e48b7f077a1ba469b88eb043e1b943308cf111be298452d801f054e07bc0f089af130a31445718b2b0f9a2f6442981550286146c31e86ab1af6292210fc89900aa29cc4378871058a0f7c42984410dd2055410f8e63076a2d7a054c899194629cc43782c5015249e45f582610dc902a644c8ca314e621bc16288d11a6e1e64180891500be276442688530bbe15fc0aa80a90cde1b943589088994734dc47e8799194649e477988051601328e44c80550dca2fac162887707be16a45804beb97d6328c1a98b5e9947333429e8beb16be321630090f519452fae69b88990c322fac9738c8507bd333669b87990cc20ef430a8c9f24f223ac6f8885302aa02e45af8f0d17d6223c9344c9f9a6e4b844298b5f02aa17dc87a49e193c21f1c64f4ca390a60552184c78111fa35bc4028d7b1a46210c219856d0611321647e8c8390e229ca5f5cfb325ce23f43714bd9989e22644368bd5960229ca5e9c919101248f45144bcf91321a2c56c4425884a43c25e6c8091c4e03ba54fc9190d921b34514c809153e00ca331c4d109a603c425b80ee8aaf0dd451442398bb21754073823886c7155c2ce40e389a2134c071435f8f9e1f1c51241c995b2139c5e68b7f06be0d8c33185bd067e0d641ef8a8b122a07243c08f571012210c88087450ad600ca0e4cbcd06c60d7c3318b7f0b7a0d645458915067e0f7c429815525c214f40258bd103920224372866717a6308c2f18bce97a71f1c0f7849320fe309a5e7cbcf140232e46fb926a979f16bc249926a979b0d7c1b1866318ae2e145e68ba3218e0cfc1ac83df15164b8448a804b180e214c3b78c1b0db6335c517893b179e2f4671b9029076a2c044e24bcf98360cec61685e30b5e16d4056918f0b8221bc02a8c76979b215456c4bc9883a107c019435f86be2e145e48bf086bf2dfc5e68be706be0d449144bcd96fe1f1c5f58bc986be0d445e44363979a2d7c1b18b7e979b2e145b2836386ae0d8c5e4cad515152f1e48c925d08da11ac0e082ff00cd2f1659988c689bb241440288430ada13725e1c78115b1176e3c185da8de7241440286f2934326840c980109343492c0c9814a8fdf181c4d045b18dea1be42a385b083071fbc415919d03052e9e6ef83308397089c0e54b8b920a1ffc46188c10f6a15cc22a4b6d8ffa2d3686e83e716792b1e3c283011de6211c48c913a947b070c48c838291e32464710488f9aae132c66a8ca28e2f132c71c46558b36246435b88091461170e05c8e0887ef445c69c439586e60fda1a2c5731479089e44788f101bf214406f88551715037e1ca8bd10f02089c5a685c31c8a2f3c5e1884f17b2214c5e380df161e2b1c1e3833d068a3a9465888df16da29849468fb313fe2f345888c8503162f222e1cbd1174e0ed46664227872a2f0c113884f17b22f443c080df17aa21544898b8b112e170c5d3871706ee2f6c32a91711689170e4298bc7072a2f0c42a8b8b0172213c5ec80df1c8a32c21cac22717a21e044298bc701be215448a805f1716225c4288b6d0caa0e1c1b98bcf169a2e9c64d89db13662f1449d88a5216e2f22113c3950c2a089a1cac3950c32089e5e48877044d0e564278bd910a62f1c06f8bd1169a01245e988550c222e2c5e490b7140a26d44288deb0e2a2f0c8df8ab50b860e525e9cb4d178a2f545e18853178e2f443c08855171602e448a884f17b2320c5008cb910a22f3c3e38bd30ffa3bcc8d68b6c9907214c5e380df202e21445e74bd5979a213c5ec8853178e21547318b8a9797066407a40df81be320a2bcc1d70409037e2d280df0dd2213c92240df97a2037c3bd8bcf0f022f543e8888e81bf2f345e88d771792) (ReplayFast.packedGroup 6 0x2c0c3c485a91d36425458588cb0c362c4a3d9c5a501120d5c344c9f9160616a4585434980aa2b6a089c06500c21a9a051c055014631c44ef8348814701540518bc10126277c32d884f0f3231dc4298c1d10aa04c42538ba517b6044c31386290c32286403989bf13fe1dcc3d9411380aa2e944278c7702622f6c1de80930f32129c60e8b6701720d0432a8a03022618443b940a380aa024c0518b150195028e0518055012616a404440a393be01546388c590d12028a4efc05510a200ea4dbc77909e5255e2e889b70066106423b906291ff160c35786f491271acc6b44865931a07ca35bc0e9067208c435b8032900749ec92783328d6f184c331437b8c460dea175cb7f188d024e4288092823307bc1a882ea81272e1c62c8855174a0464626809317e6213c63b8853121620fa049c6b718b2024c970864c81272e1c62c8855174a07bc08c8c4d16ce0d5c427885318ee024c60e4777a46a211a084cc77021225723b8c84f0ee518ae3158c708ec7302442884a08d6f2a4442886b68ebb21545d246b7970e36842d28119109e242c0398c59189a30242f98855225e2e9232ac2270c8f0ef46f8462b8fa2200a08cc853170e18ac63889130c8e195456a885118b21e0444b833b0232215460e884f18ee30244329095227a2fca32acc1d109e31dc08c8c63011230fc33388550caa200c6048b870ec6224c60e465590aa191c08c885110ca32cc1bc87fa8c8f0464313885510a22192315c647100512d6073868a887f06ec4ef41198232244c638885118b22424051411982321e5c427843f18ed046625a8c630c4604641ca8f60896b2144023862a8693191c62c40478f0e188c1f0859b25c2214429380470caa131428691cf1a11046608c857f0c460f84222884f10a20d2425a888f095112d6427892d15aa2144429887901123bb479e80b919c22c2425a8c6f170a328c916895705d220cc0438a42896b0f1c25a8b8118a630e40f7918b19222ad225ac3c70fa2313c5bd877718661fb43ae918b1dd220ca1a4c4450c46225c1bc8cb30c46225c1bc8445069112ae1d38429084e00ca254c7511a6d046608c8623112e11142549257069223fa254c6230a1a142c23f84b48233188c44b84450232143492b8cb3088a188c1a4c88f1dbd04660318623112e0f8425485590aa20d2438d8fcb023206e47c68033109e332a1f0c4ab0c461e5c48988970b360f84882871b023206e47c684dd9b0e00ca1f0c3e10c461e5c489889709560de42228851239e1dc465943e190a612ac31187971226225c2cd884f1ed6443c08c87250e4615dc1f08db30d6e00cc36384dc9b671e5c489859b0c46225c255910f02321c941f08853109e022426ec6a700c24542255c59b12261e5c31180470956143423f84dd096b214442984b4892f18a444786e319650bc624b82f09b4f021404084f509dd35de71488211c6135be4278d369ac324046abc8c3217223026a3c5771c5134e63a284d30bae23240cc83269a6f21446704d2b8d561bea693c90123bd24de1e3893699ab25542cf4ccd8f0e2c02651d0db18c11ef62b987bc93f30ef42f547e194c229944ff8a230b6603120aac6110c1639e442a86150c32327c0988227213e27e40aa8c0f16b22de45cb885106ae0ef471d87e093f322644fc890a993f39e41108899121616a44fcc87113f107263c481070ffa36140e48f0100650556308860b1cf2088430c85a910aa226448588510cde22642e0813104421f8478b8d270f0224540aa8c8596da320e3fe87b698a31e2c6d94beb8d9200ca5cdc42106e2070c594846d0566499c198482f84fa16e237ec6ad0d6a1bf213ec899125a11144174001817a000413e4a73861a22a45cd8871175216a45b783b5114a214c5394bd990a604c25eac60520da211a52ed0210c2e039c52e85d4979f2b545e6c01917412f0e59986d096ff30e4564831f173d2d7e4678c52963b36c43a048ff9966111642884448fe31fc49514817810634aa3f4c3b1077a0e9c1134445909e11143f48df316011fa658e88ff102e1fa25a5c2db20851fa694a87e8888b11145804b4991824a7c5994a739a0a2f72222ca73109e23fc46090b90f021112539c8ff118529265a5887716a923a633388e91a590d2e3988b4906962e22514c0b92225278642880de8ea31d0445480750fa23ea23a5c7891ac11d0645480e08da3387446246638d9a37922ded14b1141137603185990ab23f2a06fc89900322a2c03b80df17a90f7e431871481bf21b4054c0771db1005e96c8daf1eba005a03bc89901be0f7c69b8077100a320a03bc89901be0f7c6418d3711320064545878111fa210c26e8e81015223f403b856d1589137669b889900322a2c3c088fd108a0b3c162442592063b1c162cb3311810396368842481bf226406f82c501ca1d420f6c5770ae2193a072cd370612278206fc4dd01be16f4078833904521d04199808109a607b407284db1a6e27841b9868b1112207a2dec0df09ba34dc44c8a7f06722f0c33140df81be1374069889909a616f40198433085207b407284db1a6e1d2c1148a291d02207c054891e945303c45e7474b83da1d1a2dec1ed04621d1c06fcd3711322f0a054c85501be02a42de453d8d921b3401941e19c26389c07781e089bb34dc0f6889900322a2c3c08744859b1e14114874a83db)) (q (ReplayFast.packedGroup 6 0x186c4c381ed18ce1f34226855d0a920ff48608d7504f204b4097830a8a93202c188444da596231469188c3101a47c459641ed814607fc47188992122475446581ec887b217462a43819876238c61842eb803230ea0f6c7ff1186261c3ff80a3259636bc0f6427d803231220ffc055014634741de88a100323e420f6c1ff1181028e4298097814621440378d1d077a025c0f68c59012630fc60e918b11961f4463882618f32113444b41ed812e028c42889871a92347467c8899061a11142e08e5501be232c0f682610ffe230c1fe90572181098654987d105d507b62228ded257a30443ff805f23c22dcc5d6833f15a1025e051885100de347467c889903da11142e08e5501be232c04b8ded257a35e43ff800b24c63de427a409799f201bc42880a303da34741de8899088a170406f8e551196352404b800b0c3231e41c092be812f0ef430d806f10a233e405181ed113211142e08d1d1caa037c04b88cb0bbe261c18685af014e239c5bf8d790ffe07fe46183fd033a430427a82710f79025e46584450bbe33e418686290b66330c05c88e7257e2d8455b8b5b0ffe1e5c2a48d271de6025a0f6c5df187e307413e8667189a3fbc2d78b670c5201ca051c85100de35241de80550126032c3c48853094e3074662805501260984083878901462c543fe9001178207b42f581ff16ce41bc78086290a66354a1a5c73d10410b1e61488e7184109f630e86110c4e3074333843c812f0c341a58b6b06822d1a037c8531a3a025c2e2806f0c7203ce33788d11ca901be04b806f115234743e8827d122a347445480970fa203cc13ec89924da365472a40f3877a352413e80890b8a34743e882c70e4e025c037860911a21b545bc80f30602279a36acd4919f20ef4568908d06762d6444b92e10bbe2fec44d8e1e8c130ef444c8391190a23622e2c09700de09f404488a91a3a0ef444c83912536433439387d111b2305c2ddc7fd122a1e045a687b6812f025c866809700de09f40448d49061a1c9c3e88c170f0242541ef81e996a6280c1ab8b72812f01bc48b827d011235241de809703d21f441639095112e18445298d49012e245c1de82c7112e188c2ef885119f20c3405c89f9211a16ec2e28715177516ee7008b70858f1e043c48ac9211a2e020f4c06f04fa02246a4809710a20ef40f487810f122dec8468fa916b6480458e41e9922e21441de9095112e2d6c31189f915d642340248bb503be43a45bd4097877a0cec1c28387062e280c05c885116b501be13e808900de22a46a48d1d19f20ef444c830d072207a45ef82c70fa22fb43c089130b76225c19d831715a202e45b78097169d16ee31186110c4e2f745f089ad169d0b1e4288be684fb01bc4548d1d11320c341c885bb058e1b545f181e917be3954374827d11d201bc53942c78b7601bc4548d1d19f2226430485c1058e3954468929b125e1e04474872700ee21c443790011766308426589c50ec918262dd8d491a3a0ef4304896113be0cec1c28a0310a21f7a501c3bd062e33641868ad11fda329a4efcd1d0b7618244b08917077a0c3442887df0fa21d0402e87810e2a225c4e7c6111a1d1f7e68e8c1123161f7c5af4961877a42543c08955119e462c3e890cc8c133524304909510a21e0427f4609981a0ef45ab89f9211a2ec42d48b76858f22642e082c68b7716ec30448e9877a21446208be70fbf34748c588cb1a9233e418687df176a0dcc02e8bfd0e2a2dec025908d16b6189c5e890d9184602b42f191128fbf17ac5ad838725c23ecc0258b7b231e0cfc787460990da214462745bb80de22a468e83bd061a1c9c4368c13186a2fa43e8918b18ba234462189a9196618441b985bb00be01745be42c795ca3952037c98711a61014860827100de182439380df058e320c4298ef4858f11046a48d1d077a16948908dc323160b1c6418088858f352468e83bd11320b1c6188fb31bb1182603788291a3a2d144c384051aea055c2a683bf0c3635243048ced129e28ec3ef88658f522782304c06f219a11046a48d1d077a4484304886510a23d0a432cfb30c732144620460986a221445bd406f9a3a2d144c384051aea055c2a690c1077e1104454861b1a920ef41868865003a027c4a7894b128e26344d2896112f2214c31c87d100de0c541a88353017a23a4890886f0c12366c78f8b6922922dd2304c60910a23eaa304c85116b61824619406f83a601bc0f94639982e370c564406f968a055c20288d30e821f047e290d1139e01bc3fa8a69026a18e46dd4865862e0c6c1a88353003e074c564894f0fa2219230dc61b163600644298b3a937f239c46788259686111459347338fa22cda30dc61b0d13006459d461b9a3a1ccc72a8cf9061a186c3448b2711ce29f44758b7f15fe2c4c9708b171d861eca344c06d00d601a4028804d009e11145a1868910da3712344cd1d0e6639542228b43119e2cdc5a28b131a920ef43c0909515fe4234344461b9a3a1ccc72a85a51a9218dc0448825168a23444678b13164e2cdc30d87810172425457f47338b4a35243378667164e2c8c00c8b3b0112186c05680b915fe1ccc3d9c85116551cce3138d49012e2c0c5688f9706760cfc5898b0b231e1ccc1ca40979f661f4404b461b8b4a0224036806b00d20144046804d009e0ef418b831b0f662bfc4288a2503de) (ReplayFast.packedGroup 6 0x1cc42980a1109e31dc31181090c5501ce428809302ae214c0398c1d0142213c63b80a518e23ecc42a8109162a2d9c5d287150c222f041a08bf3185e0f1c886415798b2214c050895d185e184432681098142024c489826081ff162476187d5150902866b780a1189a024c427805f10a6307407f875d10a602840498799109e242c02f8bf318ee31347648a61021221442508497181104265328a2314c227fc05080930f32214c2538c3f183a017c3b8884f18ee313461788811fce121c2bf821710a22862050c853014103fe2278ad48143028430a89a9012616a42fc40a181fe186461780a11ade213c48a810881ff213c02480a110a231dc0498c59184a02f61c2891506021e64258885504de075c10540a195aa1dc45f9876314c2213c63b890b1d49000605181ed0076006405080a3058231b468e81ed000222643508c7d101203fc62480f3183202f45c1845b13ba2a2a07fc0a101460b0463681ed18fa20243508da303fe078453f87468143000468e80a303da028407f83bd114215344c38bef080a0a9c30d801f1aea055c499897d1a9205ec0cc8b6306a6439c6e18135183218dc4378f911856181c33186a08333000468e80a303da066462480f3183221c405e8bbd1706368c2ab8c7c8333020c05181ed0332368c35086b718f9066668e83bd014607b405080ff1142261c5f784051aea055c00081b901020b0486081d318da22641c88ed1086e06640e8872703de158c54541d18002347415383bd1142153430d801f129e26340f680a31a9207cc1a883171b4631f40568613126a0742050c0a30582006463680a1000207b41c181ef18aa368c3508c7d0ef20f061978fd48707000405182c118da077c0f6838281430b040f680e10032347405180a10002077c0f68c4901e6306405e8383970601f63508c7d06de08a403e40bd83de10f2050c001014635241de801916c602840f7908d0b8a3152050c0a300320e0c0508b83078224641b780bc8783028c3284383803207fe051800103da07fc6438b8283ff07bc27940a19232164c05080190782028c2ae808303da226c1c18c3b095a04b40ff87db09e73e7c62a44ad9312261c1de8399115e18fa0ffc001054e028c579801f0582186c0ff43c181462bcc2ae80830002007c160861b1a3a0ef4450854d054e0e0c61d866b03ff3edc0ff8c6715e220040f7884906022e0a1c1c9b709e63cfc06f40a18032164c48c80a31a920ef45b180a1183242341c140a18146028400043839c422e0a050c5931232077c0508b8303de3154312859312323d0439b82ff095a1a5453c80668143164c478400183da028c6a483bd11320c5419d83c10002232c07f8a9d003202841c18b6306820d5c5de8b8306021e44304438383da028c1de8d49062a0c6c05680010032226454e80ff07062e0c19f861d17791b3e2c986258af6210a1c1c89903da028c0008a9d01fe070c05083c1003231d446583010f220e0c7a08bc90ca102860f680a3003231d432880a303da0ef46a48315063602b4000801918aa226454e80ff01422e0c1ab8b630c3b3fc46d14121823a0484312804a814307b405183bd1a920c541e0800111322a7407f88cb06760c040508c870c133d0405ec301179211c40dd800d0066012453a40a1814607b400080ff07820c0411d8325077a352418a831b0032110444c8a9d1196261c6a180fb0c120d941fe8bc9137235d47a0895f02a6027c3a7879b017a335c6024001803207b40518c750ca2028c1de8d4906360004050861d16c602e42e2c85d183102860f680a318ea2bcc30d82c11a3a0ef4450854d1a920c6c00e80010e4e05842e28af1128e0f0418a833b130e10141a890c11aea21b45c1827b013e317c39a8791124e02842a184751f8518760f680a3077a352400083c1062a0cec5f78da318fa1de46c28bc91fa5171600c85c48c130c0448c8b288b8b35241de8987077e0ff418a833b03da028c63a840d177a17145b18fd31b4517161e080a30f9e319c4c383bf03da31d42068bbd1a920ef418a83570ac72e0c4ee8c7c889b03bc05540019a3a037c3d48d49077a0c6c45081610a9a0f0400e831503da028c30d89871a8600646d186a118fa31544ee91750fba2e0c6028933129e0d5c3b78963134a335c00043c1858207b407042c18582028c3e8801908790b0668e83bd014607b444c882902ce228432d87c10c36261c6a4844d00322a9463a8c3b183203cc1e08c491346368c32886c12402194c5b1812905822baa226cd1d077a028c0f688991052059c45086370032264a0f6c01903d90b061de8399236e0b0486841ed9a3a0ef42268899014607b42dc88a100aa264c63687d108790e064838e0b0b8907b6051844d003231b40f6890707021b2c3e08c671efa158a1c0c0a3089a006463687c1003207b448380a318ce1b3c1c045eb920e203c16245c5920e0b148b188150065158e4838e0f22c600ca2a4cc110cce30ca226c1ed01461134402880b101a00cc5968ff7086647d2239caf3154a3262167c843108a1d1c3a285930b360b3c2b18232889b07b4481844c858b0b14461444d87a22d241c0c0a30de103960728bd2858b108c162430b8ffe1eda0f6c0a303da09f20ffc0a3154a2bcc30d8987218235d413c812d08e507b6051805503fe0e044718aa515e6226484891d51196))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2402f90010e8a0384408803300d2062c52586110c32022c03686d71cca2af2034c5a900a23b7a02fc0510b523b7c02f81070f121344269818b00660124034806d0d9a18443459009031a088c87f88891ad501b62d48051109e215442980e1125a1e240c58049074a2b544288073020e022c098806d1b2646fc1118099193e237c1838dce811716fc49685c11f7a334453287e11446031405c8aa280db40241d2813123f2364c8df80ab193e33ba034c107006616a4429884f00a21e243fe90dd04464024345806902621b5c0e491f9086e15040b886a880d3213c804868b0ee61ff40c58855074a214c2e08fbd00d2175c44391410f6901a6429885515aa213c85c8197015602b4101865480bf16a402881070f120e2403487470446017c76f8f150c320a5407385d70322049412c87b514264692035c85315aa34740518b45044e2f6473c405f9dbe017c78a40698ffa20440198edf00bf213c30c80e7112e1a2c4904051820e1e24407874b00a2017c035806901f601b456488510f8a090c43b908e80db23f46ab406b8f12203c4658d5680d31e24407805f020e1d2c02887c50f12203c3a5810700a201543b68069088a1e244078d610e96041c028806b06fa2ea45d98baf0cc206b42f686f9143a262431e850f018d01ae3c4880f020e358402880ed088a1e2408380510f3e01a42228789101e35843a28747020e088c028866110ee01ac03686d90d563c0c6bd8c2902922fdc4eb842f0a1101b63308877143a34747528855172501ae429881c80d31e24407874b020e0144524405f8e8a351c6bb4051901e140488b88871a71013e2808512809b19dc7d24043802e006c84b8042802f07b4034806b009e01b402680511b8a092400c8b3b02ae022c5818019167602341bf8b0707122bfc19d805f1626005c1e382c113a626bc6e1820a811b006459d8853014a2c9c02f8b1303da006459d8b1b01122c8c0468b1703c21eca046cb1b00322cec0f6808916460294593865d00be2c4c00b808d0122213c56a8b3f078e3b241af8a651686288c6958fe8814b074400c8b3b00d201ac027806d009a01444848913167e029459b41d180be2c4c00c8b3b00d201ac027806d009a01440f6808b16063bf44288853162e289458d8089164607845938611112e1e640e841e1892601a4035804f00da013402881ed1b8a1d5400b808b012219742f9824d1d85017e00c8b3b00d201ac027806d009a01440458b0303c22cfc02f861108c9017e0f08b3f01162c0c00c8b3b03e62cdc3cc805f122a276430a8851009202f20f9c019042e2cea00bc0191676055c46580191676022c58181f3137e2c4c59b826f164e23445a18017163e2c8443b8b0a84df006459d808b160607cc58989bf166e017c0f684450c2226a20f6c26f00322cec0458b030b5207b2232c85100be1ccc512426f80322cec0ab8b4300322cec0458b030f1209bc227c8fd03fd09be00c826f1675111e2658a5c887b0c0477192a0873f1a441a7438392061094763880b178504ee09d806686bf023404886b10cc2426c450408f8f2236da045c08b167601a4035804f00da0134028808f10ce3712045c08b02ad029642880a486b302e42fd8d9e85830f1c95c408b811609be59b82178fa21eca045c06900d6013c036804d00a2023c6e2823b0116023410b8b1310a22b5442a8853144a2c6c04481ef0eae2c8c333826f162e4b8457f8357017213ec04a89990bbe35248d78c9b06e62c2a137c06900d6013c036804d00a2023c6e2875703de08ec26d84930052335c760804b15fe28bc2f9838712762c9c2db80ad231d098600580de849321cc58f421795aa07cc034806b009e01b40268051011e371411d830d06a20f1c95c89d313362144512875709f508163d08204811f1a240478157909e2cfa047c04f00da0144035804d00d2023c0ab8a5683ff20146ab41f391d6234c412415780da01ac0348051009a21441af408f8d1221540f08b3f00da01ac0348051009a013c0478b3703e602963e88a24811f055c0f080a504761ff46418217011e2cac39b885d22ee400430287b5191e076c2a885ad234a211c5ea895705fe0a42047c21719062c1c3fe81e1167e029411d90dd0c0a083c0ed823303fe092458983c7011d09260f08b3f014a437410781ff1332186c5878415037e006459d8bd906e624546b182459e662682047cd2913aa023c04683512572111c46588d307fa230c5a142179906055c58380a5047601b4035806900a201340278245042e2892122c7fd0e6e21748008c8f0b5a11945ea4217855e0ec4052808f011a43741078b3d03fe0e7c69489d5042e2d0c4e48d231626232c1a88450842f02940f08b3f0762437410781ff133234743fe801916762f645918217119623444698b27162627f41eb4217a316082e4298b1a83ff07bc047808b048a09241a8835906ae1dbc5898b3b15fe4b8458b4157847601b4035806900a201340278aab03e628940ab8c83166d055e0f0815683e700644288b3a83db21c458541e1909e1a220e9c7fd0f6e1ed4422884307ce0b242b4854f060600cc2f78067114e05ac65d8b6c814b013c028806900d601b402680a5144a1a243c081d1909e055c59b419981e207d20abc7d1167d042639585b4814b1dec34440a1a3b21be201dc0730075024e14383ac80e7) (q (ReplayFast.packedGroup 6 0x14840398851183e1b940288a868a4321441c28b570b9a182c29092e70c323eb22e6c38516ae179c61c88fd0c4a30d430e8bf9005a173230ec60b187a179c61c891517c623f40398855172a2d1453089ff0c3a30c44288ec3186518962f38c3911fa18222f3c60b0bcd1876427838516ae3ecc2fdcc390bcf214443f4385870a2b521efc05101bd0e164288c33070a17ec2f385f717f2307c6188445109e01cc61e88711762416c48984fc870b213c61e861b07be0ec41de8227070a30f44288c3301be1f4461c879906022454779846b083220021efc84f187a186c05c830d10a230cc74e834117620f7c53089ff216e405c60f8bf920b6240448a87d10f290f7e2208851186622843e387d11872212c1ef8ae48c3702e45f1861b14c22d1403984451d9230c230dc9ff0b6513fe42884fe8c1b2aac558460b90f201b2304c86d00e517e660f886f00e517b621588c30af64bac930819b032e388a1a2c8c3068a1ed22f0c085010213d22d8cd5b23e24b2c462458b949a08fc965857d8ae6031a007c5ef001d158e8188ce919d61e0c40388b88a870c84019454186da22ec45e857c81f3021440580f88a7f24b42228dc08a531e3461445138c1a013a288c4f500663f3c4624389835a3dbc37c853f0abe180410183888a130cb4055436d88620db227dcd8510124404019405380a61f8a151c1a707d1082643c8b7b04120a8a03fd0fd00fd13de8588eda8687319c5ce8343177101fe03f8c6683f703a40fd91f089e7241474744e58f9e1f340f944df989230ac43e86ad00aa30ea1a6c34d170614445de44d58a521ed225dc25f03e512c612181f288e72e044678b84802f005c23944ad802e2bc20c1c0171f4d00ae00b802b0305129e01580170b61128601580170fe1126e00b802b1ad9125e00b802b2075122e0158017224911de015801709ed1196015801711a9000e015800287d7005c4a043e98056005c54443a5802e19f21c4c02b002e162a1bfc02b002e122a1bdc02b002e46a21afc01723e5008e015801700450d2600b8ed6867f005c7ff4307802e00ac80c4305802e00ac7db42c1802e19ea14ac02b1b8d0a460158017125509be015893084cb005c0158fc884bf00ac49342498056005c64b4243802e00ac4a942238056005c4a64217802e24ca029c01700a5082e00b894a8407005c4a441f3802e251a0f6c02b002e36f20f0cbe50dfa2f820dcc1b91226189c0928897106e066c39141d38f8e074a03bcd4300ee074e62b8c1b0db61cb20e8c80d0ebd05264248d3b0605041e19a8bcb066103b63ff8e1709ca2f12062c417075502964828daf014902a61648304814b3664019406b86de150a018cf57005f2024066402d8f16132c30b823880570524016803100d62b5c0158a07005e2b7c4298ad30bc203b2017c06b018a2b5a015c1d115ce041c567878700d62b5c015802d12da00bc56580a510c60dec3118853212a2aec55f839515a62adc39880b90bce0402052c02f159627ec0e88ae7020e2b3c56f80a500aa21544808adb157e214c569831f156e0e1c4c740a580d602a456b402f80d62b5c0178877158500be22081d115ce041c567802f109e16a457b83e110a20294577402f95be2b544298ad3132e27ec0358ad703a22b9c017802b10a22b8c2d4884f15762bdc26f87291621041e429806b15ae041c569885115c6124c0358ad70bc600b4018884f15ee2c444fd8a0701db172c43780ed06922bea083cadf018b1114054c86f15f501ae0e88ae710a201ac427805f01522bda035cabb03a22b9c4528acf10a22b8c3b7806b156e215455f8357020d01ae0e88ae700d62294567885115c60ed430c885515862afc0628abb067e1dbc083d0bb03de26644298d4319ae2b4a062c78919ed01ae427810715be2144571806b0c16186455b8af715a61f44577891510aa2b2c7318abe80d72bdc0e88ae7018a2bbc47e8afb00d62aec2d481d280d7214457181d115ce1e04035876f111e2b3a035c8fd15f62454565885115c6215455f8107005e00ac26f806b1331031642880c4820f214457189131212041a0e9c8711585074639c814910da2c0457d41c98dba419a0b8c8c11186339c28041578d9238ca0a4c01915e5041e57b87d115dd03b635e86ad00e6111456f40c595ee02963e88ae2812300640484099986e2e5a048c42f07520e9c0468efb028204dc3da8477118a23e447a88cb0ffe0a1c03381931e060154040808318da30ec62f8c491146215c42c8c551832024423f849b20be30141328c2a8123156c2d184f11aa902361478287028204dc294806681170234487808b0ffa1ed404888a70aa6026479f84bb0d06167486a40998ffa1ed44878091114e154c427808b158e2e0c3db8c050b1e216c5d08859183246943a6802903b60b445b182331eae34642978569218a43549328b3c8123022c3fe87b5158e012c4278b830f6e30142c7890f10b62e8442c8c1907b217bc1f483eb167a14a4292854f10921d3417c845d08c600a426a829100662d8c53b80e702390236427808c81171ff4045408d971631f2045c90f0f063bcc0e9406d909e30ea02fc0510b523b7c02f884f00a216a442880730f1201b44ec891504bd01b6028885110aa017c3c4818b009201a438c807280d31c5405e405f909e014442985a910aa2b544288073020e) (ReplayFast.packedGroup 6 0x1cc33f88710dc62eca25dc41904f9073632e8d731d8505b60b681cc892b11142e642bb888a26a211dc5f116e101d6427802a808f218c023402b80ea00ac45282ba810f28542d5808682a305041d4403f892a42b2015c151007e2e1401585a9113d00fe4288853047600ac0a88c77007e227c1da885524a10b1e1bd81f2857700ac44f415180563ef203ac07500572c0415d802b058e18a444781511859114e407874707f31edc1cac2d10a0d0b1e42a8b6517460e544808bf1058e0aec015844518960154429818b0b82306c67f913518590e5615d88511aae203c4028b04858f2c044658395177e2154015844500aa214c45285c114123f7467c8a1d058e0dcc693842110324a742c28332858f111402a88cb0056229467f8853193a17041638c4a872b21d4630802b114a1f0a163c53f18b61bdc3a942bb999a00ae0158b01052323f4126c78103fd051e6c2874711da211412b881e8057051c630885300550886864846c805731bc603802b10a2315c3b3844518962d943008e2d00aa170460d88ef0db628044f687bf200e31a40288b84805731bc0158bf11202051c630885118ae1efc6348cab047e15f495a41478e722c02015cc6f180e11146258055155223cc0a38c6110a6170460d85f30442214462b88ef0faa33e43e98a1d005508860a38c61180e11146258c6f00aa214c60d85c11c5a214460385f30eb623cc62b88ef0db61f5450087d3148a302c126414790a631bc0a38b8510a2014432f4147980e11146258c1b0be601542e08c6f11e638b402e823b0eea051c8c086f5185a1aac1da885118ae23bc36d8a01148a27b43df8c0b09c231a43f284b916823c0c15d8240828f287c4ff885111dd026642880df10a61aac04c8cab1f2a088409885bb028d07863c08c84828f214404c86ab195601cc435814682b31f5c10141478a52311a051c1691341026604c80a310a22c92051c09900ba028c7ca88fd028e1ab464941478132028c6f48f94819702cc05d84ba8133015476f81e100aa01cc5ec8227080a028c44c8921058e1aac0658453028e1e0442a8e2b0ffa026488080331e02196c4bb82711905032e065885502b1032e42985a90441028e355839510ca114c6bc8f9501462f6411340a390ca114c1ca86ab1af2078476f86ab1af201cc2028f9510aa026405189d101960fe41a889a9238e0b7c33e40cb93ba032a0acc85307f207841638055026201cc11391bf080a21bc7d78a8f18422e4c56e80f30d761ae405183510caa16f44bb8a6113a20b940ac80b30dda09e413d89ff05211336869845586da23121fccb7907f22dd2229cc4507f2309a1cac39506f910663e88638872b14a43e8839507f31ad4356807300aa01721cac85118450df644c8851117d0b1e1ca82c703c223ac61086ab06fa21cc4f9437d91321dcc6bd882e858f0e5416388ad00e50b1e46586ab06fa0b1c1eec8c51182202c22a437d86fa1aac1ee90f1072a015402e86ad19562bd21eec39500aa017435685a686fb108443b837c873f1e1c51843958032137a1c2c36f04520f72136c79b0b2e1432135c26b056209b2175cf8d0b0a13d40c8812483730bac02ec1b909fe214442786e5070a2ddc42a8b95072a2f8c4288c33109e30f402e88fd088a30c43ff8d7911860e7c1138ac5085615b45d888430f0234fa1cfc35111d607bc35288531e390e5602e882908820e5460f839f10ee212a1cfc8511866213c3264395909e30f402e88511866002c370406d8f02358202ec05d044e14846188073070a2ddc4288c3310f2179c61c806d122630f41ca83f917c633d41db8855172a07bc1a8925901be0b7c1cf43f98c3a179c4298c0d18721484618838516ee21446198609186a18ac02389b117f232e48d6439590a6215443c806d187a01cc4698be31872148461885f90c22182461a8781072a186a0dcc60b187901762908c3100e60e144288c33109e30f433584cd00ba1dac3e88c39122606e42148427100200cc2c992c9029106e64278c3d00e60174335838510a230cc2908c3110aa1f4461c8913099a1dac0dc839f8cfa2a0a0dcc2b3246a0fec0b48aa680bb2144619884f187a13f426683d70a4230c448b8855172a19ac0398419073e117402e89fd0f022a0a02ec38500ba012c5fc8b7710a230cc40081b910a62d5c0148c0c873f16643128917070a2ddc4288c33172a07bc600867d109a20043cb81bb1cee11c41c38895073e0fe220cc419082e114c400843e899b133433d443f9802164c2cc843f006513362908c310bf6244c1c2866b048a13342148427100200cc2c99165029113364898efb074e0ea4143828d099a19f411a83390326200469780328cfb1e044f3424586e6358c20a8245037d17ee42785fa8cf71dac039466b909e2144372464d8f8e30f2315c38516ee214461981ef10a61e04606909516ae0d5c7214625870a2ddc4288c330ede1d5c5fc8047186917de3f982488a43148403985f70ed5186e48a838510a222943c089d91a6117de2d286e9070a2ddc4288c330bf2213c61e85c10dc62d5c2fb8ad51a9a186c5fc83730c2a46bc27e4385909e189461a8853070a170422280730b521daa312c853070a170422286088c3b21545ca45cd90e201ca1c2c3850a43214c6064385870a2d5c2e6860b187a214461985210c324b9c27e45218c16))) (q (q (ReplayFast.packedGroup 6 0x3ac5d5400792ea27fc4d780a7047607bc08080b906ae16dc0038313063208541e6848a820307bc7fa8b5081fb025c2d2813101122144005844500e61f443a080df1226078204bcad510a2011c2d28b5b107a2dec05c809713fe26bc889805d026249dc113409790a22dec56a8b5b06ae011c5fe803d0b4a20f4005844500e6298407e8917012e2eaa07ec5a50016111456a8a611cae274c4e08851152e01cc5f3821b168a017433b80df02621ea411390f311ba0efc256409795aa02e442885a506e603f42a480890262089c04b896f01be040479f80d917920cca07ecad50b4a39544508227076204c412240eb80ba199c023800b088a01cc72a8b452316089c1d8824501d5011e428800b0c4611142d2829112261e5c44b804707c20ddc07e8ede82cb022402f81a281fb03f41484047a056011c36481648523002c2228073052222946f742e7919e0382148c8990016111425440478f2e166c023902b0a4e15dc26041658d9a137207ec00b114a111465986230f2e244c44b905b06e60f82053c021003a16da04cc8eb1a5901b64c2863e8017029c0058b00809f3b1c6d785010da1002e428800b01fa01b4053400b90aa214404c804f0b4a002c07e88990f021e1c466896910ee0b9a04cc85107be029a005c0a7001601444f0400b90a2029c13080a7009e2294148800b10aa214456a8fd10b3e1f445cc404f813203f40538851009e0594099c8fd1a45013e4288099014e18644fb804f110a206c30287b701bd026605380990c32013c042808110360b4c19387b70265026642880fd014e026447e81659062255204cc851014e0f7c0b285a51bfe026456a885101fa029c005866f00960c243c0888d1116255495d88e70a2244ac40c81a12132396c11383c719a63f42184c8510696293406f416590a203f4053878700db01b406f41338ef6037a07ec0a70266059407e88bd10a20fdc06f40fd82ca03f41bc81330612221439e88028613029c099823f13c1059609980fd06f2029c0b2881906da200a0b2c133014e0c241b68d59014e0c2421091ff0266494c005866f119623f42d4816514ca288c46580fd014e23f44aa800b02660ed404c866f1c8210cc21083fd073e2f745b883f110aa2e3a184c8c9014d03f609980a701fa0c240b1c1630a010c26053813301fa0bc618482f111910c2640c881b07ca00ca178d12706d905964288ce281fb139c053813302ca03f4178830900aa01748c5889912721f444288d8085e3059444c82910a7d03f62d280a702ca002c3378a6113fe03f44758d9d10aa2e3207ec0a702ca2144005866f013229945118133014e03f4148837c81fb002c3378a651446169440e80990db21bd42bf86f9014e29844ff85b30b5e121c50581330b12422c0d680fd17ba172c25c878705e247b2229c66f11ce3694720437d9592391c5f6416588420dcc4808147918a420c65041339602029a091c8fd0bda0caa053c5a506fa089c098805d15aa048c053800b00e62344337886d02660594731831f17d227fc48a8a611cea0912099c07310de2b544288123014e002c33785a9028e1b8c7d58b75107e29cc48a813303171dbc7064147814e16a4039886f0b4a0df4113813100ba2b54428800b028e3eac5aa8b7506ae341a0a3c1230f020df41138851014e13ec0c580f108520ccc4448373028e10663fe80de86fb2b544288123014e002c039866f0b4a03cc53089ff1fde21bc0b2878106fa37440c58b5486fb029c005866f15aa01cc0798a6113fe3fbc2d2812302ca16a443788510dc63eac5ba883f14e6245497081331bfe387a0b2c07310da12043718b5c8247002c053812314c227fc56a88510cde22647f781650dc63cf20b2c851095104ce039886f0dc60de44d4898f17ed048e03980e10b4a2b5407982270262017435888510cde234406f87a911420f341d88f2510aa33443e887d706e6358c20a81bf048a1fa40948f0b1342221c31f81651422262423489ff143a02a418f81231e722d6a05ec09f02a604ca053c851196602f4053837d122a1e0406f805f0ffa43744218cdd227608cc0ed87b886fb0df4039887113dd0df69108072817b002c05380bc826b04d44bd8248817b01cc337922122663b0c4ff8a6100e619bc43888550179048e5fe8a971c8212b2053c0a7196502f65c48ec91751029e4528ede8017214400591c080db0144229400b801601b430a8797111e310c9388855001601b42d287970c2a223c04480a719862d6473c8ad5017a232c48a893717c902f6005806d017a16943cb8615111e022473c885118822b5444c905b112e2de41b98be50ee6046205ec61511fa37e49758c64814f1e5c30a888f188621d45d983790dc623f444b406d9842169c00587970cfe113c626400b8b4a029c05e837d122a002c039806d01121e044ec867e80db002c03980a7017a01b44e2879c80db1064005c37d0246029c00587ff00da374a20cc67f00e5048e4288e80817b2b54053812310a202f2126ccd312020dcc19592311ac615ec70d41238976311a05ec04916b22fec05e8dfc814f169444c8be510aa2e5c0918b590b7e330c1268773083204c450b89b31276214405385b488331694704805c849b0d4c1e385a500aa39e467e41238b4a106462384e1024623f46e5824d1885048e47e82910c324b9c0918e0689c3) (ReplayFast.packedGroup 6 0x1332126c84f0056001c12686191d4d093647e884f0056001c028822710a24b9c9528c10826700ac0998007068d07660d582a2826700ac003800b00a2089c53d8afc8263058c178406f909e002c015800710a6303a005c44500e6002c18b81f480170144113844500e601d4003885317be2dcc42a8b91001601bc4e888dd182e244c3c0813116a6189c44b837903e904c603a800710a601441138bdf16e621545c8844500e601bc4e888dd182e002c07d8faf0f02244c30888970716198c27d407783b20ab2028c85100a2213c0994051862601dc0c08875109e00ac003885300a201dc0c08c130b9a203c669405190aa214c427802b000e093495e8bdf0262170403b818117220f1c19e88df1e6e014465390ca84830e5412083aa862701dc24a8180849b01cc03b81f590e2060203bc85300ed04ce06f802a8247076c0518f0480ef213c015800702462f7c126885115aa0c4c5b990cd10aa329c09983731ac6105493d9231041e08bc7d7802b000e0ed445280f101de2d4c5fa92cf06ae00f43b7824b133201dc0fa8eea824704cc42a8313109e00ac00390cd194e04c456a87d1182e048c3c0807311a60c645a9832709f603c4527868b14c2170475243198056001c1da8fae8267213c18c4123885604cc09143278056001c7d74313909e0ddc1898595063300ac00383130246182460943178b52002a189c02b000e2c32171c3e9067a114417183c309610c261138bd685eb01cc63a411784064552085c0e91fc21774268810b1fa60ce421c81170a12050453f42e788363c0a170cf110a010b4e47d8f111ab2333a167c229159a2f246f042cd811a1ed2052c905014a3a0c28040a5920a3d4405242c586ce0cc2161c90507b90aee0b480108187108447d8d170336059203dc0c300f60e3a154c1ef0ed10a9e4228709108d028e05183ae85430dc4401400f92323cbc007408f8602023a13bc91904ee17bc34b85990e42118c42442778276166448c9053001e21047b4413b923209da046c28d050e0234019852512fe04ea148c417104509de82a88a684df1f6c10140cf9c26033c4b94187920e24448b182c5103200ca09acb331249027e1d989d313a226bc4c38317072e37741618187013e054c09a424590660a9c2a38202847709bc4c14237a31a33241b6421580aa06e2106c80922ed07860cd871c83bb060400c8bbc8347001c03a418190a621e45d68007125105d631f863d013e146c28a849682cb32846cb41258226108421188cb024a16c47fb4125822610843784113a122216406dc2550bca232c089804f1502036a089c2550bca232c08986f1024a1ffc0b84125a12223942f28255022604943788bef17ae2e841d980db1fee319c5eb8bef177a0ffc02a8c3b183200246248aa51a161aac36f922d04ca479c4ff8ec31809049642d909081b7044c12a85e521222ef48c680db0a021bba089c2550bca232c14c81131b5e3192089c8e5245a095402a8c190012179484888cb18922cb46858d2302020db45c1856d0ea630140c5849c8203342c4028d23059a15dc1b640eb89961412070c8a11d720aa42a584ac814f11240c0845080bf183c02f401b8036007c127405f89961e0c7088a7101de1762005c00b00e901760068a3d0c61011e28a86650c79004e1b385990b262f245e3400b90a611140398ef5000f2784428885500ba002c2228073000e234c46788cb008e22642d280a700be040417086270112012c1c3918f212a070c09280eb033603840098bea8203002c2228073008e017400388cf014e017c4368b7c814f33545cf405f80be017400388cb008e002c22280730b4a1e0444b8627139d025e0e282a080bf0174005844500e6001c46780471132025c1c3837300be2e7c5b08c0318a62eec4ed847280bf025c02e87fd0f020dcc02f409780ba002c2228073000e234c02385a519ca2f745f38b6f012e0de468240978f021ff402fc3f921b9017602f800b088a2cd442a800b088a01cc00388cb008e226402e87150f32225c43786110d890176005844500e60b9c003c8550016001c313805d012e244c05381010f02225c1bc82cf012e040442884188203002c05382ba81fb1edc836884881d7049c1778723022605d48bf40e19226189c84a81c3070e049407080eb2576066c238884106a903ae1c381c31226150c8ab40e18c4e070c1c38125231e244c041859322ae0d5439285730aee0bd40ba848514ee4312053c00b000e1114053927d01c1004e0e180e905f232f4238820d02e608dc16981dd00264a3a070c0a70016001c25a8627088a175c3648f731965029e0058007096a025c48987811b0a202439d8032812f002c0038851088a01cc4aa8db1000e002c3138851088a01cc44c83790ff61d4202ec00b000e3ecc4aa87d100162144222809700e5001e428800b088a01cc003805d012f037c02f8a5480bb001c04b80a70b4a21440b2805d0cce2b54023800b0fa2038453089ff135e405c2db8c030e561c5455a8bdc81c3214406f805f0fa216940b2805d15aa011c005821b088a01cc070871505c1029e04b85a510a2001c0b2805d0cce2b54023800b04ee16dc4ff8a6104362d3c3e8871516c1025e56a80b910a2001c005844500e6037c02f889c800f2b5442880470b4a002c2228073012e03f402e8667000e29843e8859f1226)) (q (ReplayFast.packedGroup 6 0x1c9c02a885d0012306442b922903a63e6c7f7409b800e2a943ff87b50a1e0c2c39380550f5220a40d3878f10ba002460c81ab18f607a40eb809b18e6074c46589051422256c5f789ff14ca03842d741e9800e1ffc18587b5034e06ac615885d183231242878055037215fc42b81d3171626240898a1d1fcd06ae3c78055014a185c0d5854f0ad246940f190e50e6e217c55541ab8c2e211c16482ab06060114285850d098e078a0d3c00718921ffc3da8c050356069c2f985c48357001c61581ab1531075e18587ff11ee022c0ad41d3800e01540dc84df18e63e4431e41ab8c921de404b41a7800e1ffc185805500de02940b8811311ee31cc7c881a70a020b448bb8ff6834f1ffc3da88c9034e339c184842f1ef600cc2978571251e17720d3c0070ffe23240528cc718e62fbc1db83fd1142296c49f839704e20c2a037c007014a044c3ff8055180a31240748c7911ee31cc7c8806f11920db48d987b480df001c63c88f718e60c940528bef0ffe22a455286ab0a0222f40fd82b90f262e0c5d090031142396c1a8806f14c206ac0d389d1143a26bc33986f50b02090c11181f313960ee420982e482c7001c0768c490bbe074c2f48c0501d217cc2ec8c191fc614040b1844283a7177c3ff81d301d21764263836d11920ce4773850083a7001c2ef805503721ffc8f08bef01da312408984df18f6074c66388c9118231cc1b68f91076e33c42c88a5b130a18f4287854109922cb20e9c00701da074c42e87ff23c22fbc624811303ae0fdc59641d7800e2e0c62a8055037223dc63983b719e229844d792a883a70dd43cd804505d5002e0038ba111ee232c3ff91e118e6400c02a80ed1f22228452d898514c226bc0378a1d13a22fbc6248aa5105206e45b181d300160d4c0d68dbf0d56100446f8df5071218f2076c90301d901be00380551a3a0004184838300de3e4445041d3800e478402a81b9119247fc46083fd17ae240c00541b3800e2a2a0d1c0df00a1048e37987768147001c56c8007034643ec21580a306720b4403b8f051abe04a4199805110ba217c0d98383044e08a48ae837515661cdc2fe9091090e048c0e980192005068e21580a30672068c0ed82d1074631aa0d1c007124610ac1d783b101460ce4028805503d2092c11582270a02005421c81d70346481c39b80830bba175c27584d68457001c02788cb014a014405181e902d20e0c09483b108560ccc19c8055010a020411582d9059608c40a591ff0d56094c126878f09ae1764130836b13290986003805503720e3c7178e791baa2282126c8470e6e1554126859d09d21762129c31d0c1909362aa84f90b39092e1c1842b0672092c11382d90bc247fa125c007070610ac1d781290672015400a843903ae068c041819709b20cac90388cb0e6e121c42e8cb703a5089e11a88050c921de48ff85770536487a0f4c007070604a41d8842b06660ce43f5822922ba0dd455982530e6e4244243812315c221740e9c055037239e44508a6114b627fc4c285af1f4218fa091c5010bae47fc2ee84eb101635c2051c42b00aa048c05183a68247001c091842b00aa07a404282d505a20b248ff8cbf1b06074c1d48457036610942f080ef10be174c0748caf071e14e43c88485093e39220e9c00700aa10ac09181e905aa47fc164808524962684031853903a617842e98485093e1cbc2ce8847124507a6635829300c22682091c42b00aa07a4144812283d3145c0d141238246074e1c181b3800e248a091c051036647fc09180f10066202c00c81c9800e2382091c007085601540918d83036647fc1958b2d000e20146be8925032634ca0d9c007033614045978b391c262cb20d1c3a705760eba0aac2cd0f6d04d620d832523fe32fc6ae8d351b9a1e9203ac007118604d44644073800e08fc09a8f0280df001c21289c9212101a6146842709d901460038c9480571d7c0e4880d0065002e0038c4917de2d8c5d08c7306a64862003c85500de214c0d1800b109e24543c0802b000e01440ff807313b23eba028c85110a6213c01580070016068c3c0909516a601d40348b73007a2e441ab8051044e00044cc84db1822329c0f4876f049626c41078cb921ba074c60a406980ea136c00581a30f024254024885100d101ce429884f0056001c0d1800b122a2e4403981b310a230443c088972536014411383bd00ea136c0248b5300d218b40aa8ca716e60d5c46f41b38366002a110c22108e107d617082d283670dcc0fa41a38346214c753800b10a2213c01582610346214c598418191b6390203ac85300ea068c5fa4075801606cc222890100ea06041b981478842051c462808906620b64280407590a606cc41d8075000e3c6a0d9c85110a6213c01580071f5e01cc0d988a51ed906ce30a800b06e6213c8d7802b000e3bb2099c7d508b10226460929f0a01002e005806f909e00ac0038b18801701bc3c0844f00161dc4039806f109e00ac003885500a2089c438818110a62e445ef8faf000210141da89d10a0501be429884f0056001c42a800b00a2089c43c8b910112170495e8c1317be34b453089af10da0bd447e824d02662d4c1a9806f10a215840d9406f909e00ac0038bdf00de002c42a8b91257a02242e08051044e34b453089af10f2304c43682f5049a2d4c0d6813311fa46fc2ef8e5b0d56) (ReplayFast.packedGroup 6 0xf8636981b885a3148c0dc42458a6606e211fc52b0371005600a84d110d105d66b181bf08c2106c5598339075e076c1688235157208fc051401d803a05d200dc01b07d5007e00f824487bf1dbc760416588420592018c78300610f761b88d0c87a323ac20340cb803a032a1e6c19d102d0f264838b9a878f007c24b40218042122a001c02100050efe20e8cfa85432f2415043858f160e121dac36723110e8e40385da82bf0b640af439f900e25aa1cdc90519510e5632e8ec2871f1dfc296428f80be3cea046c28f01190e3600c81e2868b0d14175438b91ee33ca1c4d0a900a90e1e87b809a870711fc2d641f7831e07da1bec01903d109ae4048d00808b01143c5826a86f319640dc426b8452314413592091dc10896719853d044a0dca1bbc5dd0ad613c426b437381d20dd419a412582c6079c0348fcd01c1001e003812481b7001c06d4113800e044a02ec00700b901ee003807a8687001c1a1435b800e0d6a1a6c0070699098e003826286ab001c26f4351800e162a0fdc00703f501f6003807c868f001c5104017800e005a0c4c00703110d160038d12867b001c4c5417f800e05fa195c007196d0c9e00385fe815f001c057431d800e17f202dc00700b505de003817682f3001c0bc4319800e468218bc00715810c4e00392ca8617001c20442f1800e400a175c0070b710956003825485c3001c32842d3800e1a82166c0071901059e00381668577001c63e42b9800e1912156c0071b450aae0038a9c854b001c7c142a3800e36b214dc00715190a5e003839a8513001c556427d800e34f2139c0070de109b60038a9a84c3001c528425f800e1d8212cc0070bd1095e003873484a7001c8ea424b800e2a52119c007215508ae003838e8433001c48e41e9800e2e0a0f3c0071891078e0038aa483af001c5f741d3800e319a0d3c007071906460038bbc82c7001c636415b800e246a091c007123d03e60038c7281db001c49240e1800e301205bc007185502c60038c7a8143001c31a409b800e306204cc007174101be0038b6280d3001c62f4055800e3152027c0070f4d01360038c7e8017001c63e8bb70d41001600380091892306400580050be630148ba8c7c800b001c0058c4918e630640048441123e2a74026800700120bd435881b90d5619bc63e86a111661ff48ba8c05009e27ec4ff893f14c20a5c764830917421744574815523420012027c007001231f43fe8e1f18aa320c3bc83c916d901360038c190cde11040048c7d0ffa45d4602804d1142298453289ff1446387c37a8c550afe056c641404d800e00243508c7d13ba45d460287fd0cde11041e383b7061248a470f8cf9143a1bd42bf823d01f9002e0038da30013001c0918b2d0032001c07c812301c2026c07684412122002402a81b9105231cc62a8f91009e06ac63c806917ae0264005804d02c601ba034c0f90ffe47fc03485008133001c02780f902462f5c0d58c79001607ec7f1404f800e015404d80e118e63e440048c55189203e409180ed037220a40278bd7013229844ff80a1180a3b0c0eb40a1800e31cc7c8844121222184026c00709b631245eb809914ca288c53089ff14b6317c552844118323fdc2fa85fd16c6224c02685af222606b4723848f016e02c405086ff0d5e27d408b824304be09cc0f3821912a1013e00387ff009e1aac8ff81231fed013e00387ff009e015404d80e118e63e4409180ed088242440d38055037214040b8828d23920ec43dc81291142143c351864081f31ffc07c9179000e026c13e800703221ffc004809b01c203b409188c90d5606ac0e981e30f26230c00c8c7317ae02645328a2303d1078e0038bcd000e110484880511e9629844d7801918aa3b4c5eb41d3800e01540dc809b01c2074c3308c9483a7001c13e419199ce03e609187ff0a0223240c880f906da06ae0038ff681f3001c09180ed088200243ff84c70ae215ac3d187b9108e0aac07c4191800e1ffc28081230322069e8ff8ff683231ffc28088c901da11040c887ff1192038404d80ed00aa06e42ee83fd01d200640038b8316c60d740d541918fce10d2091c7ff04563dec11e81231982140478a81a723fe25945a04123800e1ffc1158f7b02aa08f4063850f01c2026c0768441212201540918097217e1e145a082331abe0ec400c8c731f22074c35188a08247001c115823d0ffe3dec06380ed0882038404d805512d636343c18f771c0a131421681e3234a05444648a13195e153c0918b2f0322096412b886104da18bc0608f06812f025c3a2422b818e143c3ff87b701c2026c076805504562cf416881db00ca469480087850466092c00c80070882424402a8c7317ae3e440e986a31a59092e280920b119108ae00380e1013603b42209091001201546c682a5003231246398c5517ae3e446028b831a5a29844ff89af1d863e5c9538c18844f131c1b6833883d3001c070809b01da11048488b630016391c0ebc861183106ae0038c4918e62f5c90c8b62834f08f46c2803282e3140445e8f1281db001c00c8bef014a1ffc8f086f081c323dc04d87ff198e05c41a2409b800e026a004c0070012026e48187ff07a203b437840098032001c3ff8009014a044c5f7809b02e2001c47b8c7316c61c9c02a81b910ba17f460c85c324510026003809b16c631243ff87b50a1e)))) (q (q (q (ReplayFast.packedGroup 6 0x69645482ba82fb21cc05b412985a60ab41b88e2f1fc6034c0d24109800e217402a40db81aa0eba036c06d13f5005e20a83a72462235c2358f0504b9002e2ef8fe10161001e00382bb0e4e06cc00b82070b4a074c00381e700160ab406d831d0be6038481282d281b70ab40f3865d05ea1ac418485a50f96078c08489fb19f229a44c28a1d0c7a18fc16987ab0a3204a455c80db03ae22dc20584a6821319741ca85b301c20b4c812806f017205f2005c007055a1c9c0d9885b001501f608580e9176e045a005c72700e6081c03181b3002e0c24003809900fa075c169800b00de09b408b802512de33e46a4810884db3234213823104560cc2005c2d3021603a408b8427001509961a282d280fb0264031890f07b204ac32d826501c201f41ef81e884cb40c41d188090522062e0a283a8821302e41a981091c8504ae487919080fb243c1ec82af1c4a229c403836280c716940f3831d0be6043407040258b4a079c037834701b238d200bc727040e074c00382f500e606cc3e587c903ce009435583550d621aec35c885b01320aec031801712ea27fc4d7807d05a5005e04c81d303c6270451b8017072e062c1dd82c6802f02641c885a503ce074c0f1827904f6092419f8203029e02ec1dd82a5025204ac2178379002e105c23a80670a6e4b1c2b484d3094a0cac0f68cfc80c71034031819083170e743d881290a1e0de2012c1d30e4e06cc0398007040e09b4012817d90b6026208bc41307c200ca012c2d305ea009413282ad0fca1f2c3e487bf03ce0bb408b8495121e0abc0f481ef02fa289c7fa903101c105f649f83971b720ec403788a70cb60d1208bc7f90fee1f940f189ab136624fc5118397073a22ac1d883b30776075c101890f055e092445381e902fa196c37d818b022d099601282d305ea0ab4176826505ea0a2c32d8317144e27ec4d5807d892a0cdc03e8557204a07a47fa80e0866f1c9c2d2806f063a02e42da8db902ee12440f4431794d224fc45b83971196180a145c73903ce0d140378fef13f628145348a35127e26d445b87b1092a36e4465850f03d2095c180828a84cb079c0f1865d068a01bc18f89fb140a27fc53489b504ca22dc24a8db90762232c0f488a70f0a124421e42ed8f96079c0f1840f0822018c32e834500de0bb418f849b17fd0bb632e8317142241ca031c40503ae0ff42d281e700c607a47ea806f1a9a03843c184fb08260876078834681970cec1ab8fd300dd009617a8025080a075c1c983fd04f609e416982ad00fa3f5420281d7064a1ce42d287cb0f7e079c0f1806f063a02e457589b11366122c694893b067e16d40318991134e1ca40f4821d05da0d5c123402584f61eb416987cb0f92079c15680cb07620ecc0eb890f00fa229c32d848b068a01bc6dc8e4303d20cec1808024842f409407040cb855a0c941c881e3019604a415289c112ea26bc24a844100fa40e418a8aeb0636085c03780b313764094010836501c21dbc39640cb855a0bd419b849500fa0c54575831b067601bc05680cb01d211d419a822f015512562d281e701b6075c8428f9700de155c0f4433783ce26ac53488b71196044c245865b0cba229c2f781b9085e15cc2a7841310120cdc019448b936624ec7f7837380de0d162ab902503d2062c070407d83be07bc03e81e8862f02ec4ff89af0b6e1cac81c42af921e278a0e3c35700dd018e1b78301121e0ff46c4847100c647dc19980f1038d0a2e1b7839d072e04a41d881b906e60092136c0070575082643780b6840f1c9c07581b283db026416682331a0207a20e5c405039629b445b87ad0f560e5c4e1863c8397261c4c481ed072d068e4388190800f1c9c0d9800701d7216404d40078e4e06cc03988f703ce169400380b10be608dc6d780e10346230c66f848d01d606aa0d1c237100a06aa003c727036601cc0038805039602dc11b81aa800f23dc00386ab1181001e47b81e71186230466f8007040e4ba413981a3004d081e10a865d11ee08dc6d785010356123469d80eb0afe03843dd86f483971c9c039880504d9068e0f382150cba23dc6858207100a17840ce8033074615b4070884307be1e140f4411180a2044400c805482231f441b040bf86da2064907407383a6058c3df8054804f2f3c42d8bcf004e217c0d14027979e002440787b7004e08c41d084311c2e0a2c05f85e111f2014400c811102c5009e013880f018e00241fb885b01da0c5c6b385010f49009e40787b7018e00240c38299053a2ccc1a28073006647fc1fe85710a5e29648dd80270e9a2184157822906520c8c060885f03960c9c028848b04120d8600c816284131f445f3805506c20822245c3b71fa10a6640788f9246d08de47b823705321402242c6671455120640584f286871f041a1420d891a0832239c783174d11a61178ba685af35fc16b879282ab3dec0aa410191ee0402230c6c90fdd116631b86e688af18dc35340118c6e00420a5c6370295113e31b869e888b18dc29d44438c6e14d20dcc657037110d632781b8885f194c0dc442da3f206e206ac0d5037104f609e81b8884b1a1c0dc44238d1e06e220cc64b037104e609c81b8827f04fc0dc4145828a06e220bc68d0371104e36b81b888131b1c0dc44078d8606e2200c6c103710fe634281b887e31a0c0dc43eb8d0206e21f2c5310371) (ReplayFast.packedGroup 6 0x6ec41a846d06ce0ab40dd87791232017c0788da9087236ac1028736811f0fac1fc8066801f1694003807901b2003c0828106801b38cc1b78791001a023c0248e9500cd04160038d41036600ac03c805f01ea2f2401b87791b5236ac39b84fb10be0ad42bc80d0801f01e406c85a50056001c48c800f020a04ac02f84fb083e06ec07880370e42346c21c8da90b32081486f412b800e01e4083c39b05750416007872701b20ec40158007123201e43bc87910f1e07a402580e11c6e01bc914908d136626741ac81a10e4220dc27982ba801f01e4015800703660e2c00781bb038607dc13b810390120aea06cc02b01b201e424082ac81eb001c2c98919100e415442187790365036603c8bc900560ab487892e88057001c03c802b03660e2c15689190a7a107417c80d90e0a229a06cc38b0bde166476582ba8057215c003891900f203643bc806901ea020420e8103005605f2081ccad01b103d6003853d02f9036603c800712321b3c07c80d901ea00cc17c8845101a0aea07ac0690d9a05f206ccbd306962a7c0408409032e066c68d84390132217484180d918d63d5c04d833b055e0c2206cc85d1eae0a5a00bc85d01350046003891900f2105409581b30022005c0c581bf074e04fc06c806705fe09fc21f80330af615d421a40d9882a005c1d3818b123216640818033080e0b4421a40178256028c20a891907ae166400b83af028a03644e6840101ea10d40ed82d1006503662cc891906660ce422e845f03b6041c390408f9232023a008c12b00f206cc00380110256028c48c80d91cb21e4418083bf028503661eb85990256217c04c80f9123201bc0f4835701b203d40ed853d0e421c6c0d085df0c1e181c070809b007a02e408241db85f20b6442440f587ae166420a891924620ce422f834f0b9e1c8206cc3d70b3202dc06c8ecb10e601a206cc85f013201bc0f4835707ae166409580a31232076c39081a10376117c23180d901ea358a0edc3d7082a2464083845d1ac6352c0cd814b8ef22f4a083c5991b6e21245078779104d005e1eb859907aa105448c81030526005c0ed81070672117c07a819b0e41040e17c82d51091005e1ea82930a7a076c390845f246100460038079025606cc42f8415123201bc0df83a700220bfc17c82931e0a005c19c846703262734019853d1379004604c8415123211bc0e081bb0022105448c846b06de0cec23781bb0382068406c810318021664033827f07560b740a5832d0e1621143bc806910e60ddc05b4103810a379c16a83390756052c92540d983d204ac07c8415123210fc01988070ade15ec7a08069046a1c6c3c783390bbe038406c8873007a02dc081860712de026c67c8a2883f705040cf41cb8ef21c9c04d85b7090e1cdc91481df063506962ef8e61015d06061a0806e82bf120c83d40a585a60294139407980f201ce03981c9245501e6003807903660b4c48181ab100a1de46ab4079800e06ac169807904e5042635f824281cb1de40724007800e002c152408991f63a14210808902be0afa02bc1e703ae044c72340478c76407c05e400b800e011c17a805703a6085402a81e710be2174916922901361f3433081810016077c08481d702260bc473188df00de4ba40d5833b046603a4199833503d20db4219843104a207ec405856506ee211a0c0c21503ce19843c8878f03d2038406d8109814a4ba206dc1e70be6075c08982f104663b2467e88df14c202ec05989ff209e0f1a005c21510ba026c0f386610e6e121c06d880d25d2029428081d71d92398c530806f035627fc00585ae81b7217406d890505860c44421856d0625036e39b8487042a026c0f3866103ae3b247318a6100de4ba40d589ff01d216bc2ef85f30016176407085010aee089c165824c80af011c17a8215000e01540f3885f10ba48b4914809b01b607243308779100a07fc465890503ae0bc40f68ec911be29840ef89ff00ad011e00380472451036e04d81e7063a17cc058844701c1011e00382a5000e01544548047061206943bc82071b0a0b4c27d831901e2020421c828a81970de421785530b4101fe01984b70c0a036a00ac0151b52104c27d4047800e0154454825d000e042404d81e7008e19bc9164047800e01540d280470ef20a92023c26d0212011c00381a503a60a9445482ad00aa0b4c06581e90136079c0f1882909f6018c07884130bae17741a3861709723d5c07081d7046610141d98cfd017602cc03f80531d92237c7ba8a65078e1ebc244847c80ff1f34916404783a6001c02a8109034a22a415682d30196026c0f386b100fe011c508898913fe287418f8d4f042e01ba065c7cf245501fe0f386b10212069404d81d3000e01540f180cb0ef21df40b1807f01c217cc0c08a1f143a286c4ff898914d2380c31e88b70a320c12065c1e303a6079c35881cb03ae22a4136810905a60ab40f48007034a026c916832f03923f540658063055f43d4037426d800e09b4152c1c92459072e1d981ca830b08a40c2426d800e01540d288a904f609b2145c4b318d613440c981970bb909ee3bf82ad05a60e3c11484fb01e23492136c1a5000e0424454826d00aa217c04c809b1152201c16982798226075c45481e704f20c2418c8037055909e6202908510de01bc2ab80b684db3404169425d90ae0aaa103c8a90559)) (q (ReplayFast.packedGroup 6 0x18636582ba80bb0034974405381aa10ba009c8c51692202c1b6400f8576003600680130366014c030820103d21de442f809904660ac4032800700f2021404080770106077c02e80f9001e03240af80bf10ba12ac21a809b0612199c35288cb03fe092a05fc0810ef203e40eb8b33017e0a9a064c00700f2003400981b30ef2014c0428649100a075c07c805d010201dc05f406180a6001c03c800d002606cc3bc8085010201dc02e80f903ae018440280bf8496201417a87e501061de4393885d245212ac04d8309080a000453688b7055a1aac02f80f11c6617740d2806f0e8613441a990f50672065406540859012340488080330b26220c4234053802606cc3bc800d00f21cdc42e80bf005602140328052817f004c0d9885d01f2003442f82f101321de439b807903ae001c064829d22ee19240f682f5049608bc1c180bf108e0c2416f84050002274422440c9802606cc3bc8737010639a442e885f0132017407c8079001e00340eb80070fca201412580c90e86036418484290752064c19c40d985ea026c202800114da22dc15686ab00be03c471981a5086a0cd4037833b21e90326009880503661de40408079000e1d2470882ad01e225ca05fc08100f210a406c405d802606cc3bc800f001a01e4003885d00ba217c39b83f3195e028c17a8085010210a405f80c91c2203661458208819311fc1c18743095e0ce427581e0817f1de46808649246a0e0c42340858ef2202432491011462435a02ec013036601e415a805d10120186680917710be15e202ec079001a004c0d98061016e0ad4040807700ba0c34013886f05e90176041805c80c30ad43bc8d850056020403b885f00bb0fcc1fd83191b1d014e3bc88091a0219248808a311a22133c064401780662024834401381d6003c003890d114e0ec403c838b0e7200341928013056a0fb415988570132015400b81e904ae35143c2826704d20dd40244017846638ec070828f0559004e0078007121a0034453801300f20e2c17a83b11132075c00b859b0b320384033923f07de053c0b4816f02e60c2404c840500ba014c0f482330109014e04c882900a63b845a58d0080a703842d281e30676014a02ec09907160bd40eb84050b32019c0a7859b01c2169444c882903c601740308335067602fc029c37500de02bc05c8dc319fa26ac4d9854d127e24ec1cb85b5053e124c02940bf8676026407081e9010b38ec916406181321ce412b82290652048442b806f0052015202ec339066608c4114822b0066012c08f8707033d005e0078007121a01e400b8849109a202439f8af90e4206744e34017800e0034486800f114e004c03c801705ee00cc02e819d033637ea02ec721031a063c6fd4017800e0034486800f114e004c03c838b03a607a48a883030ef21e0c41c80811a7608c402a80e10f921f2c00b805d09c641a202ec8990dd2078c05b85e308b2216c04c83df1a0605841d240178e421c6c652811b021d004e0428593100e212442182b30f0a0c0a007c00d00f2001c007859300260184486869307e2190c34b8699002e201c02e83a31092015407082fd05660ac40f482ad0136021429e8f2b09a611140a681570bba01bc88d832d00520c8c04c4061800e003c2c9800d00f206cc00b805d810a020c40387792482192422d8847099e0c0c158873710ba36aa00bc2bb0027001c0078593010a003403c821512060e2c40581b3178a210c3c8814910ba0172007c007001e1c0438180130d9614f436680170c860bcc0818848802f01e406c81b28027003c03c800725d20ab41c58b33100a06cc1189176801f003c003801705ea01e41b68013100a4ba202ec06500c2115a00bc209001f003c03c8007002e06cc1c582bb0136190c48680550cb6017c070805b1c66017403780af006620242d782f31402212442289ed0afe1d3c3c2900703d10176078805f01c2026c32d8e330cc617740d2806f0e1a12e42d78a0113da011c0f482fd1b15011e3b79070802f215c03c8007008e00cc01580170575011e0038079008e0aec4818454808f01e4078817b0102003c003800d00ba023c07c865b03ae074c0f180e5029e06d40b584e5033e25e41fe8319017e0c2417a824b076e34b41bd8a6114c6296c4ff89af147229a449f81cb116e0e64023810881cb1de402e808f01f21c9c32d81d708ae156439b885f2452077c03b82831c6604c4255806f0496336c184405d80ca018422b80e501e2198c2ee870f0e1a183c02e877909a221346d582b10e6d039610a80d980560aea007c00f000d00ae3bc84fa802f0db40e840139206231a007c69310ba06ca006c00d013621640d98017001b00ac003891900f2169400780d9114e03e400687210e3e004c2cc85930bbe02645e4846f08da0bfc17c833b06e2019c019806f00220cf418480f121ea04e40cf400d801e001c48c80d9114e06cc01580790376070c00883090296003421082ba801b1c9c91481c300de070448c88a701f21694000896f01ca1c6c2ef800d03d20d5c87a805d842a0aea006c00d00b903960e1806f0382068448c859b0b320384033835905fe21ec0f440d9801e001c03c80d9071603940dd8713020604ea072c00701b2190c17f80790716003c48c846f179203d415d40d9801e16940158007123201e40d9812b01ea1de40728bd31792) (ReplayFast.packedGroup 6 0x216c5e7801903ae015406b81e7003606ac04d865d19f235240ab90350b5e008c003831507620ecc1848d5f21f602440468d910f69006e01d88590032026c06b81e70226075c42d8bcf003601b4119835306fa01bc080804500c2001a00dc03b01ae006442c885b179e006c01d80190012035c005401b842a079c04d865d022601540eb8163004225bc4cc89d113d228740128131016e0d545578e3f226a006c070806f008a098a00dc1e702c6197408988ff03ae224c0f180b706aa38fc89a8fe70df20384037858703b201140f481ef049e006c1238041048647744a183c3040500960b1821503ce026c32e811303ae037402c817904c609cc016806f004a1aac02b40dd81760f1467e40598322079c0b182150136197447f889300aa09cc003880f0fa6078c17181ad00de00fc070814b005a083c15481e8807f124c1ef8589026500860b18739042a079c32e811300aa075c0f18cf91a92055c01f831f072a40d42d7806f01c2008c2478021064a01140f4826305d20d7c4a1896713ca04c402080b706aa093c4cb899f140e288c44988ff01ba12f42e5402180aa008c6a4819100b20084003880f0f6e09c44ac820f04261d1c3c581e881af00ec00c80d71ca6001a06bc03b00260a640d5405983e20f0c02c40618012058c10a865d00aa03840bb817f01fd00ee42c80d704aa00ec42d801903ae026c2c7809905ea079c358865d1c9e01bc15d8265055900ee42b80f70076216400c81d701360154169885b0132057c030830907660aec0a082ad22ea03820afc23303d2277415d414193ba38ec0f44061814a018420b811e80c32a9c91f83a9075a10a4143803300ce0f942118060813b19b404e40f78076035c00c800a807700ec15d409f882e01da01dc857013e29bc4ff801910b6026402a88590136035c0f3803b01ee0e5418f82ad01c201bc4389025032103de04f8a6f13d626bc4b8801910b6026402a88590136058c06b81e703ae004c156815f01ee204c5198117028200920afc09903ae00ec1848405092a0b4a0a0c0e70c6617741fa80e0813f006442d80990026027c02a816303ae035c01d825510b2050445b8dbb07fa0c2c184809b03ce0ab40b480f71026204408b803300fa08720a0c85b0026006402a80d703ae00ec12a88590282035c00c81e700761ac41aa86ab03ae004c42c830b080a057c184414183ce1ac41aa86ab01360b840a0815f82be03da0a0c099061242140378557204a0504070409f803201540b1803b0fda216c04f809900d2075c036823306a607a40b0c06f0aae0ab204fc0d70076004c00c809903ae095404f801902c600ec3f680690fe61f94458801903ae035c12a803b10e2064442c809b03ce0ab40b081698cba393c1b9416190b2006404d816301ae079c0eb81e30026095407b8309210a125403789af204a11dc070409f8132058c3f987e503ce0d5435888b501ee0c241d9809f1059057e08588131022291c1a340f7a2ca03dc21183e3027e10bc76d811682af19a48e1414f828a102421740d781ae004c15682d302760aea0a4c4010ba904ee09d8149102614f20a5c4cb0e99052609d8199126904ee26590690275021e0f780868287075c1a982cd046601bc02281e8827714f485340d790ae0aec156801900aa216404d817701c2075c06b830910b602641d98141027602bc11282d282830c2404c83b30c3e07a209dc09905a6089403780b906a6442a06bc013055a006442d82d310b2033c09d823d1ef6055429e83a9021648fc1f180d709aa1132067c4270632204426980cf159904ee4098811001a00cc35b822b01e237ea09bc77f08b600dc16d8184825b04bc201412b8012001a08fc23f037202960528145100101161ba80448237055c18c86b682131efc0e940d587ca10d2052c0e51ef60352045c08b002501b61ad80a500d9039612287b480db0d34072806d035600b41394097850e429414884191e9101b6169806d003209f41ad88fb00320d44003406d8032001c1ad801901f201b4129838105a501b600c80f902c601b4169811b06b6006407c816301ca0d3404b8343021201a40be811f0a0218848bc411f883643bc10a8fdf1192347c6c885a3036e039c15b813700ce297c728814110ba128c227855a812f0d6c169811b083600641a680d90efe001c40780c71e06140404b411b85a6006407c816306b6046c02a81ab02421f6408f412181f2026418483bd042a0a8c67885eb03cd047e00c809906120ef408f834d01b20d6c090818703cd048600c80990612000450e821501c2039407d835b0882198471f80b70a260e1c330858914b624fc53089af13fe02641848001143a0ef40f185f32072376c22986ff0312060a08fc34d0efe085400c809906b6077c187873710ba121c0c3838703ce19bc520918a8237006407c810f8fa2058a07ac61301e9042617d83d5050e096a083c23d1ef61ed41f28245047e0a4401983d702a104163fa85f6817f204405f40f781ee1ed2081c7b522ca03de11f806681eb14f426140e583ba03dc0c0809881b3206c70c40c98efe134c11c40bf87ca1ed2042c067027e10ba03cc3e5080e10d203bc23f086901b63e8838880c304fc0dc405d8762237a009c019000f001c039400f8cd204b403685ae801b49ec5238332800f01e4003800d00ba018400789030025))) (q (q (ReplayFast.packedGroup 6 0x1de43fe8c83020e1ed455581c50e6e323c00d407b800a001a00bc0190122006402a809903c602ec03486e90052169415682d305ea0aec303846100be198c0708809006608c40a6801703ae0bc406e808d0612000420289d1238e112c16f81a1015207a40f78f970ede0b9446f89b1135600fc3ed865b02ba32e449f90dd0e9a0bbc160872d15da37742e9848706fe0cd42e381cf00f502a601486070cc620242308033046205343c28ead01de0a9c2eb401785760ab400c801705e90246004803e811b181c230811b0cc60c640068033191a08aa00bc02900d21184303801900aa02ec3e381d30346198c5e480170066134453f82f9067208b4077408b8812005a043d11718f206aa034c01900aa02ec08780190256015e00c80f900ae030c00c82bb05a601a44ee800680d3022c05d4057855a006405d805500ae043a02cc415240606fc1d38ef7015211ba02bc0190052015c048806900aa02ec003917500b2021c0f4405d95660efc52340578032001c00c8029012201a407b809900ae02340f380bb0cc21ff48ba8055010e3dec11e815503d207bc02e8094820b296c4c2863c812b06fc120874d159a053478a829102a1015e00c809100d245d400c80bb01320c24000899901c200a402a809100d220a422080f703ce1f7404381e903de04a4037809500ad021e1808785010d002e00581208203002c227400580160012051c00b014501d6005807481ff002c17540518016014207ec00b02cd03e600582b881ef002c15540ed80160982075c00b04bd0376005824a81af002c10c40d58016056a061c00b024502ee00580f8816b002c076409190da0bd2046c08d014a0a441f08090812b002c07c80990612078c04a809f8fba09ba04ac3bd0cea02d46f8408d811a02941eb83a881230f941bc408d884a047a02bc03d00ad022e06f87fd0f6e1ed4045878322764a1407e408b8f6e0f9c42282c9060502263fe87b70f06166c423919720d9021e06f8e4d0ffa284c7dd8744804b0e140124061885a067a014c00b00520442027c10f00a900a600580190052013c0eb8005000d013e00c812b057600a400c809b009e016c02a82d30016079c07085f301f219bc04c802503d207bc3b78a2c809f006409582bb02560bd40039175041100960128049045209ac20f82bc805300640958029057501361e78679017637c2014c0190256006404d809900aa00a4156810d05a6002c30980f90aae03a40f4804b008a38dc333824b0232075a022c4010bad00a601480138012004a014c2ad0032026c03782f50026068c8ba80e1013201544ee802903d1010e20090a680832464180836f008a09aa01fc00b0365009618087851b69002e42d88570032026402081e900aa07bc012806f007e013400c804100160aec0d592e90792013c044403f80320094037804d0082002c01f88fb030e07d4788827306e210840b281b7044100fe00c8055009a058c156804305a60064012806f055a010400580399c6e40940254025803203ac00c8099008207a402a81ef005203840038025007e018415d40258032026402081e906ae01340f38039042a00941564061807e0b4c09d82ac809b006402640598eae1dbc034856301c1015e4d390b2809f002c74288fb0842230c2bd821503ce01040f48e1710b20f7404d806f0cba3fea021c02502110106005804304e60ab4974818700810136045800a80870064005804d0086013c15d40438016010c0fa81aa809b0064005804d03ea013e16982cf000d013600582bb227206aa022c1bb083e11c2012c857008a006404c82d310b20aec00c81e900aa098c2e4800b0e720094812804f0781009600c809b03de1ea414d82f503ce058c0f1806f063a02e41ab8d4d0072390c7fc87d30faa00944d889ab136626d4338833f03e60c2465c8a4514d224ec51189e513e21cb424784bf0a3e013435d86b90dd63ee4183404d809a22dc18285830acd01364158e150209011600582d3059e0aea021c00b11f60dbc0a3404180160dbc74281f50452030a01fc381001500ee5e4800c805b2f2440140258016105455c8f2d0a8a0a340468145027e00cc03387b50af6027a010c1170041008e12283788043035421781450065006e2a884428017215c01d885b10b2035c00c809b03ce002c18e80b10be6038400d8237021a06aa00dc1e7013617cc07080b1063a177c02a81d7179e058c00d804d004226640d585f501d207a411981ef05d2091c10782270bb1008603481e7013617cc07080b1063a075c5e78d43035617d404381e88037058c2f980e100aa075c0a1802d099607a413181ef05d2006c4cc8247041e2d04003401b83de1d62005c0d7003200ec00d80090015006e00c8055003600ec10a80d703ce216404d865d0226075c42d8bcf02c601340d587d3004208cc1a9837d00de008c4f48a1d25d217d40708589007e1bfa011c0190076216c5e781d700420d4c037823306fa216410a805501ae079c00d81ab013633e41ca80e10bea4ba2010c8590076085442d8bcf0032075c02a80d703ce006c02681ab01361974010899913a2287452192e901ba079c0b182150cba044c47f81d7112601a43e981e307d21f54011820b040601bc4a284a108ca049402085f503d207bc12740238cba06b405c8039039a02546fa81ef0085008601d8859042a) (ReplayFast.packedGroup 6 0xac31f86b1116a06c400f8ab48057006405d800305e2026400880ff017a37c2010c003002a008411580bf0019002e001801903ae026405d801101fe347442e8ea50136002c33781e6803b10ac051880f0039009622d8c890d3a00da010c10b00fa109c08b401583560054974401d800600448bc8074802f006402b40158032004405d800305e2075c15d8bcf042a03fc00b809b043629844d780150d9638cc6e1806e802f006400880bb057600540e486cb0c0e175468a80f1074236447908032802b006400881630176000c15d80b518f200e2005c09b0176000c0eb8099002203fc752821b0392196c200800b048a10d2005c40100820084029916503fa3dfa001c0110032007403680030016005c6f181e90792005200bc2ad0016000c00e806d0032013c012806b0055002e001801d00da004400c80bb057635740e44003803a01b400c80990022005c027805d00be002c72c80030055002e1aa81e70176085433080eb02c6038412c858903924224063880f1aca0c240aa81348007005c02e805f009e0074036877d0006028c6d38f571c09000e2208019013200440b180eb009e1c9c02e8215002e017c07d84db10ba02c404d801d00da06f40f480b706aa079c05d866103c60c240059089213229845318a5b0b0e160c4ff89851622380c88990350c7e18f423c830f025e000c14a8183042209d40ea405d855a006417a804f002e079c00880eb003a01b40b180990176110403581e9002a0d5c812920300ba0384184809b0b1217cc3ba800101e619bc50e8a4314c2422437f8fb913fe1aec35c8e030529017e00e813100d901760948016805700540f44017a5d2007403682bb0032018c04d802b0032079c05d82150cc20044075801d00da02640378015063e07a44ff801714c20a2200ec0190176004400e805f00ba17ac0e4405d8022006405d81c900be01a400e8215003202ec0f38661002203ac0b1880f00ba026c03282e70d56121450e8e4101c21df482e873d04e6161427a819702e9019600c80bb002203ac04c805d0136013402f801d101e01a410a81e70cc21ce40b181e308820c240058001077a1a943238a61143a087c05989ff00ca03843be905d22e609cc1aa80b1019a095c0bd809c80cb19842c485f31c82376c37f85af0d66060c0d7848903ca08ea02fc01d003202ec008805f0702072202fc019002202ec0e4801903ce0044075801d035610849748215013202ec043802b00de017404d831d043e020c1d880171df605c47988d1f046a0344019405d90ba01a2015c4211fa9007600c80990176004407e802b055a0b4c15d804f00ca0724035801d0276017451980f10d9a017a032c019057600ac15682d3009e0094037806b03d21ba400880fd02c602640f180bb08820c24000896f00c6026c02680b90c8e199c33b87d90086080c07080af130200f434d835880c72174027406180b202ea02fd21301a1017605d885d0136199c012806f015e3dec05c85b313fe055453088910061013e00c80bb0022013a02cc7d100a9015e0088072803b10040208065214a09141f2829100390106200808f00ee021201cc7c103a500ae00880fd0032058c04c80bb03ce015c06a82bb055a0b4c03580390612480c037885d0056026a01cc2ad05a601ac0f380bb00020ef450e885d013619bc10f864700de02b41b880e9204a038402585890be6126408e4031812a0a34062402b843e0ec402c40298c26032407a402580d600e200ec3d5012e3bec029401b829e01e4019401786de38f4051842100ba140468f4015a16a071c04c40118026004400a801903da1ff40034015803204ac00c8011002601b4012837d01320d5c0378015000e004c3bc801100da00943fe8c831556217439b87b500623e2a00ac0190022004c036802506fa02641ab806f025200a2009c0130575004600980170022006415682d3057602ec04c82f5005603c400e80dd03ae0bc400a885d0136018c33381f900dd00563bc81e301761c9c4148015008a006c18485df0c0e01bc0008405013602e44e8804d2216001c2a591610f5212b200ec011055a0aec00b82d300561b343bc805f003209ec00e885d00fe06ec20f8da900c20102041c0bb0612020604c806f21ea026a03fc91903860dc4190807f01060a8203fc77910122832020c09900820c22031c0810ef2361407a406181e210e40fd4041813602ec03780af21e900563bc84011b0a010400a8061028a053c06583f90ffa040a030c779041a01fa020c77910ba36142008043191a00cc0a2814f06f2023c7c58d508037184c00d401d8ef23614200804100562f2400a81bb01e210e4030401b94d6038c0224011802e03dc00c82ad05a60aec05d809905ea079c0158083011a1984358801103ae0bc47528df111be296c4c2863f02a6217404d800504f2074c00e81e8802300640f382f5011a1ac416982ad0576005c015817b013202ec07b844104f607a4048810101360134031809d0036480c008409d8176198404c81e306120a2400086a521ea42645308a1d03d6060c4ff809c8123217400b408d85a60ab415d8017005603c4041801903ce0bd404c80bb01ee104c2ee85d70996177c070808d03ae217404d866f04f23a940f48a6101b627fc6ed408d85a60aec156802b01e2104c2ee84cb0bae3d5c42e80a08037)) (q (ReplayFast.packedGroup 5 0x22840158a61013e27ac5504035842a0ab400c80310026184c0a4804509a61344073928f2472001a018c019001a075c005807a801b085416980510032015400987c7001a074a015c051079606a42de401b803600ac0528093003500a601481551ef600c2019c02d004500063c98000805f0c9c000402d86ce0002015c3db000100a61e98000804f0dac000401b811e006c00040258112037a00dc0a50372006c11f84f6803f00047e982d708763b440748d21003d008e000803b100e134c3648e13004a008c0778fdb178d00960008367066a346c2ee841f14fd008e069920c80430394010806705020a1421680328043039409c91ab0279007e00087931afe08bc24680c11f1d00763c287fd0e8a389c6468ead1e2a045c804842d0bae067c055842f022a1c440b6400d80020d9c00680bf0059000e0018026801b00041b380bf17920ed4162927b001a27341178033006a066c011401781120004114836908e50056000878306ce11a4800839f005e131401a83b48023217c000400b90c20002001c30d000300640018099000208cc0f4806d002a075c1a9806f0022058c05d800b037a0162005c0190132000c000823303d201b400a81d706a60582000c01d04e6005c00c806301360264008800301fe00740c880bb03ae002c17a82150cce32c405c806f015a0bc48c58a67127a00040278163002a1b2c223861309de00a40f481a700960ba464581268003013c00c801d0322005400582f5042a00440b1800303ae026405d80ff061200041ff89d11f8a07a406c80630136199c65880b900de005c0148272803b006400582f5003e007400a401f809e006400582f5042a00440b180bb00060bc40eb809903c6005407f830900022744031809b2316199c0268a6114b6191c4d7893f017204b403781bd03d20ba41dc8451002e1ba40d881591301005e00a801900160bd405d8003002202d41fb81c8801722a415682e10032004400180170e9e058c0eb80990176005400f802503d21dd401580e106124094005806f13a20f4438b81e6803f00540088263092205fa00bc2e1002200640b180bb00060bc40eb809901fe013c01281e9002e0ba40158309001621744e88a430136471c0538451009a0ff445888b308160084419918b0cce007c2af81048057004400c81630006075c04c80bb000232d2012c0150022000c45480d70032075c04c80bb0452155c22d877f006e04dc012849100de28cc1fe834b061201240ca800113a237248e381e705be0f3413485df0c0e0804040808f085d007e008800301fe006405d82f12316296c4c28a61135e199c0b181d70132088c124897d1306) (ReplayFast.packedGroup 4 0x44000801900c100061b080110032000401f800905a500060288019001a075c0058013007e000c4ee800503d20094070805b000e00041564007803201441c680550ede002c01f80050dd21f6c04d80070cce004c414806f005e0d7401e85af0b1a280404f89ed1541000600c80270002033c00f400d803200b4009800305ea00340768023055900360098003055a0064028838d0016004c01f801500b603844ee81e900060bd43fe80550fb61f743e3802d0882026c00386670e7220a4019803b0052079c2ae8309072a1ac42f989fb140233e44ff800f069229a44c289ed143a027c18289f1147e22dc31e86f9130201c428e81af08f6011a003c01b04e600640038019006a01bc00681d70062006c0058013005e085406e8055002e016c00c80e100261ff43da80bf217e022c015401b8032002c00980350062085400680dd03ae0154021805b006e0c2c00e8007003201440f4801300860384200800b005e01bc374801b06120edc010401d8032003401b8031000e0854009801b086e007201bc019001600c4009804300b603842008035005e01bc10a800d01ba075c02a80070057006402886e9042a0bd400989dd003607a418483b7080a0086028838d0ede0d7400987fd0f6a08fc1f288290fb61edc010842f0cb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460625 : (runProg 6 (evenMask 217) (s2460625,get4 s2460625 0) p2460625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h54 h59 h122
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460625 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3712,Z884,Z884⟩,⟨Z1536,Z4108,Z1536,Z1536⟩,Z2241⟩,⟨⟨(R u71 Z311 71),(R u59 Z3062 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3908,Z1034,Z1034⟩,(R u65 Z1673 65),Z2357⟩,⟨⟨Z551,Z3297,Z551,Z551⟩,⟨Z1207,Z3980,Z1207,Z1207⟩,Z1842,Z2463⟩,⟨⟨(R u7 Z694 7),Z3470,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1417,Z4044,Z1417,Z1417⟩,Z2016,Z2678⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2855,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z926,Z3761,Z926,Z926⟩,⟨Z1567,Z4124,Z1567,Z1567⟩,Z2264⟩,⟨⟨(R u1 Z379 1),(R (R Z3181 u58 58) u61 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1069 6),Z3930,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2377⟩,⟨⟨Z576,Z3314,Z576,Z576⟩,⟨(R u122 Z1310 122),Z3996,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1879,Z2485⟩,⟨⟨Z739,Z3515,Z739,Z739⟩,⟨Z1457,Z4060,Z1457,Z1457⟩,Z2061,Z2695⟩⟩,⟨⟨⟨Z163,Z2904,Z163,Z163⟩,⟨Z964,Z3823,Z964,Z964⟩,⟨Z1587,Z4140,Z1587,Z1587⟩,(R Z2300 u61 61)⟩,⟨⟨Z450,(R (R Z3258 u123 123) u125 125),Z450,Z450⟩,⟨(R u7 Z1124 7),Z3948,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2409⟩,⟨⟨Z618,Z3351,Z618,Z618⟩,⟨Z1378,Z4012,Z1378,Z1378⟩,(R u6 Z1912 6),Z2630⟩,⟨⟨Z781,Z3593,Z781,Z781⟩,⟨Z1491,Z4076,Z1491,Z1491⟩,(R u122 Z2160 122),(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2982 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z988,Z3876,Z988,Z988⟩,⟨Z1626,Z4156,Z1626,Z1626⟩,Z2332⟩,⟨⟨Z503,Z3275,Z503,Z503⟩,⟨Z1170,Z3964,Z1170,Z1170⟩,Z1820,Z2430⟩,⟨⟨(R u6 Z651 6),Z3415,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z4028,Z1394,Z1394⟩,(R u7 Z1965 7),Z2656⟩,⟨⟨Z847,Z3635,Z847,Z847⟩,⟨Z1516,Z4092,Z1516,Z1516⟩,Z2224,(R u54 Z2778 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z3718,Z895,Z895⟩,⟨Z1541,Z4112,Z1541,Z1541⟩,Z2251⟩,⟨⟨Z315,(R u122 Z3091 122),Z315,Z315⟩,⟨Z1041,Z3914,Z1041,Z1041⟩,Z1695,Z2361⟩,⟨⟨Z555,Z3302,Z555,Z555⟩,⟨Z1214,Z3984,Z1214,Z1214⟩,Z1849,Z2469⟩,⟨⟨(R u7 Z706 7),Z3483,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1421,Z4048,Z1421,Z1421⟩,Z2028,Z2682⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2859,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z933,Z3776,Z933,Z933⟩,⟨Z1572,Z4128,Z1572,Z1572⟩,Z2269⟩,⟨⟨(R u65 Z405 65),Z3211,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3935,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1731,Z2381⟩,⟨⟨Z580,Z3318,Z580,Z580⟩,⟨Z1353,Z4000,Z1353,Z1353⟩,Z1884,(R u54 Z2553 54)⟩,⟨⟨Z751,Z3550,Z751,Z751⟩,⟨(R (R Z1477 u89 89) u125 125),Z4064,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2130,Z2700⟩⟩,⟨⟨⟨Z189,(R Z2909 u118 118),Z189,Z189⟩,⟨Z974,Z3854,Z974,Z974⟩,⟨Z1609,Z4144,Z1609,Z1609⟩,Z2306⟩,⟨⟨Z459,(R (R Z3263 u123 123) u125 125),Z459,Z459⟩,⟨(R u71 Z1139 71),Z3952,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,Z2413⟩,⟨⟨(R Z627 u69 69),Z3373,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1382,Z4016,Z1382,Z1382⟩,(R u6 Z1923 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z789,Z3609,Z789,Z789⟩,⟨Z1496,Z4080,Z1496,Z1496⟩,Z2170,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u59 (R u57 Z3002 57) 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3880,Z1000,Z1000⟩,⟨Z1634,Z4160,Z1634,Z1634⟩,Z2336⟩,⟨⟨Z510,Z3279,Z510,Z510⟩,⟨Z1181,Z3968,Z1181,Z1181⟩,Z1826,Z2435⟩,⟨⟨(R u70 Z667 70),Z3425,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1403,Z4032,Z1403,Z1403⟩,(R u71 Z1988 71),Z2660⟩,⟨⟨Z854,Z3653,Z854,Z854⟩,⟨Z1522,Z4096,Z1522,Z1522⟩,Z2228,Z2809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2844,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,Z3737,Z899,Z899⟩,⟨Z1550,Z4116,Z1550,Z1550⟩,Z2255⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3095,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3920,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1704,Z2366⟩,⟨⟨Z562,Z3306,Z562,Z562⟩,⟨Z1286,Z3988,Z1286,Z1286⟩,Z1854,Z2474⟩,⟨⟨(R u71 Z721 71),Z3500,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1428,Z4052,Z1428,Z1428⟩,Z2043,Z2686⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z3783,Z942,Z942⟩,⟨Z1578,Z4132,Z1578,Z1578⟩,Z2273⟩,⟨⟨Z425,(R u59 Z3229 59),Z425,Z425⟩,⟨(R u70 Z1095 70),Z3940,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1742,Z2385⟩,⟨⟨Z599,Z3323,Z599,Z599⟩,⟨(R (R Z1370 u89 89) u123 123),Z4004,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1892,(R u122 Z2582 122)⟩,⟨⟨Z761,Z3568,Z761,Z761⟩,⟨Z1481,Z4068,Z1481,Z1481⟩,(R Z2139 u41 41),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3862,Z978,Z978⟩,⟨Z1613,Z4148,Z1613,Z1613⟩,(R Z2324 u105 105)⟩,⟨⟨Z469,Z3267,Z469,Z469⟩,⟨(R u71 Z1148 71),Z3956,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1786,Z2418⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,Z4020,Z1386,Z1386⟩,(R u70 Z1938 70),Z2648⟩,⟨⟨(R u1 Z795 1),Z3615,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1506,Z4084,Z1506,Z1506⟩,Z2205,(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u59 (R u57 Z3012 57) 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3896,Z1004,Z1004⟩,⟨Z1638,Z4164,Z1638,Z1638⟩,Z2342⟩,⟨⟨Z519,Z3283,Z519,Z519⟩,⟨Z1191,Z3972,Z1191,Z1191⟩,Z1830,Z2450⟩,⟨⟨(R u70 Z674 70),Z3434,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1407,Z4036,Z1407,Z1407⟩,(R u71 Z1997 71),Z2664⟩,⟨⟨Z863,Z3661,Z863,Z863⟩,⟨Z1528,Z4100,Z1528,Z1528⟩,Z2233,Z2813⟩⟩⟩,⟨⟨⟨⟨Z35,Z2849,Z35,Z35⟩,⟨Z911,Z3756,Z911,Z911⟩,⟨Z1563,Z4120,Z1563,Z1563⟩,Z2259⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3158,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1056 u69 69),Z3926,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1718,Z2371⟩,⟨⟨Z570,Z3310,Z570,Z570⟩,⟨(R (R Z1293 u25 25) u58 58),Z3992,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1866,Z2481⟩,⟨⟨(R u71 Z729 71),Z3509,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4056,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2051,Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2892,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z3806,Z950,Z950⟩,⟨Z1583,Z4136,Z1583,Z1583⟩,Z2280⟩,⟨⟨Z437,Z3245,Z437,Z437⟩,⟨Z1110,Z3944,Z1110,Z1110⟩,Z1746,Z2390⟩,⟨⟨Z610,Z3335,Z610,Z610⟩,⟨(R (R Z1374 u89 89) u123 123),Z4008,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1902 u69 69),Z2594⟩,⟨⟨Z772,Z3582,Z772,Z772⟩,⟨Z1486,Z4072,Z1486,Z1486⟩,Z2154,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2978 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z983,Z3868,Z983,Z983⟩,⟨Z1618,Z4152,Z1618,Z1618⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z474,Z3271,Z474,Z474⟩,⟨(R u71 Z1155 71),Z3960,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,Z2422⟩,⟨⟨(R u6 Z644 6),Z3386,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4024,Z1390,Z1390⟩,(R u70 Z1949 70),Z2652⟩,⟨⟨(R u65 Z824 65),Z3619,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1511,Z4088,Z1511,Z1511⟩,(R (R Z2220 u105 105) u123 123),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z3901,Z1019,Z1019⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z526,Z3293,Z526,Z526⟩,⟨Z1198,Z3976,Z1198,Z1198⟩,Z1836,Z2458⟩,⟨⟨Z682,Z3441,Z682,Z682⟩,⟨Z1411,Z4040,Z1411,Z1411⟩,(R u71 Z2003 71),Z2674⟩,⟨⟨Z873,Z3696,Z873,Z873⟩,⟨Z1532,Z4104,Z1532,Z1532⟩,Z2237,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2836,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3713,Z886,Z886⟩,⟨Z1537,Z4109,Z1537,Z1537⟩,Z2242⟩,⟨⟨(R u71 Z312 71),(R Z3078 u58 58),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3909,Z1035,Z1035⟩,(R u65 Z1679 65),Z2358⟩,⟨⟨Z552,Z3298,Z552,Z552⟩,⟨Z1210,Z3981,Z1210,Z1210⟩,Z1846,Z2464⟩,⟨⟨(R u7 Z695 7),Z3472,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1418,Z4045,Z1418,Z1418⟩,Z2019,Z2679⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2856,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3762,Z928,Z928⟩,⟨Z1569,Z4125,Z1569,Z1569⟩,Z2266⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u122 Z3196 122),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3932,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1725,Z2378⟩,⟨⟨Z577,Z3315,Z577,Z577⟩,⟨(R Z1316 u89 89),Z3997,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1880,Z2486⟩,⟨⟨Z745,Z3517,Z745,Z745⟩,⟨Z1462,Z4061,Z1462,Z1462⟩,Z2062,Z2697⟩⟩,⟨⟨⟨Z164,(R Z2906 u118 118),Z164,Z164⟩,⟨Z970,Z3827,Z970,Z970⟩,⟨Z1603,Z4141,Z1603,Z1603⟩,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z451,(R (R Z3259 u123 123) u125 125),Z451,Z451⟩,⟨(R u7 Z1126 7),Z3949,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1774,Z2410⟩,⟨⟨Z619,Z3352,Z619,Z619⟩,⟨Z1379,Z4013,Z1379,Z1379⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨Z784,Z3595,Z784,Z784⟩,⟨Z1492,Z4077,Z1492,Z1492⟩,(R u122 Z2162 122),(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z2998 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z3877,Z995,Z995⟩,⟨Z1627,Z4157,Z1627,Z1627⟩,Z2333⟩,⟨⟨Z504,Z3276,Z504,Z504⟩,⟨Z1172,Z3965,Z1172,Z1172⟩,Z1823,Z2432⟩,⟨⟨(R u6 Z653 6),Z3417,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4029,Z1395,Z1395⟩,(R u7 Z1967 7),Z2657⟩,⟨⟨Z849,Z3641,Z849,Z849⟩,⟨Z1517,Z4093,Z1517,Z1517⟩,Z2225,(R u54 Z2779 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2840,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z896,Z3719,Z896,Z896⟩,⟨Z1543,Z4113,Z1543,Z1543⟩,Z2252⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3092 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3916,Z1043,Z1043⟩,Z1696,Z2362⟩,⟨⟨Z557,Z3303,Z557,Z557⟩,⟨Z1215,Z3985,Z1215,Z1215⟩,Z1850,Z2470⟩,⟨⟨(R u71 Z714 71),Z3491,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1422,Z4049,Z1422,Z1422⟩,Z2034,Z2683⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u54 Z2862 54),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z3778,Z935,Z935⟩,⟨Z1573,Z4129,Z1573,Z1573⟩,Z2270⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u59 Z3216 59),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z3936,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,Z2382⟩,⟨⟨Z586,Z3319,Z586,Z586⟩,⟨Z1354,Z4001,Z1354,Z1354⟩,Z1886,(R u54 Z2560 54)⟩,⟨⟨Z755,Z3563,Z755,Z755⟩,⟨(R Z1478 u125 125),Z4065,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2132,(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z190,Z2910,Z190,Z190⟩,⟨Z975,Z3859,Z975,Z975⟩,⟨Z1610,Z4145,Z1610,Z1610⟩,Z2311⟩,⟨⟨Z460,Z3264,Z460,Z460⟩,⟨(R u71 Z1142 71),Z3953,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1780,Z2414⟩,⟨⟨(R Z628 u69 69),Z3375,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1383,Z4017,Z1383,Z1383⟩,(R u54 (R u6 Z1924 6) 54),(R Z2645 u123 123)⟩,⟨⟨Z790,Z3610,Z790,Z790⟩,⟨Z1497,Z4081,Z1497,Z1497⟩,(R Z2192 u41 41),(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u59 (R u57 Z3003 57) 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3881,Z1001,Z1001⟩,⟨Z1635,Z4161,Z1635,Z1635⟩,Z2339⟩,⟨⟨Z512,Z3280,Z512,Z512⟩,⟨Z1186,Z3969,Z1186,Z1186⟩,Z1827,Z2437⟩,⟨⟨(R u70 Z668 70),Z3427,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1404,Z4033,Z1404,Z1404⟩,(R u71 Z1991 71),Z2661⟩,⟨⟨Z856,Z3654,Z856,Z856⟩,⟨Z1523,Z4097,Z1523,Z1523⟩,Z2229,Z2810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2845,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z900,Z3739,Z900,Z900⟩,⟨Z1560,Z4117,Z1560,Z1560⟩,Z2256⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3096,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3922,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1707,Z2367⟩,⟨⟨Z563,Z3307,Z563,Z563⟩,⟨(R Z1290 u25 25),Z3989,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1857,Z2476⟩,⟨⟨(R u71 Z723 71),Z3501,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1430,Z4053,Z1430,Z1430⟩,Z2045,Z2687⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2884,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z3784,Z945,Z945⟩,⟨Z1579,Z4133,Z1579,Z1579⟩,Z2274⟩,⟨⟨Z431,(R u59 Z3230 59),Z431,Z431⟩,⟨(R u70 Z1097 70),Z3941,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1743,Z2386⟩,⟨⟨(R Z601 u5 5),Z3327,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4005,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1895,Z2583⟩,⟨⟨Z763,Z3569,Z763,Z763⟩,⟨Z1482,Z4069,Z1482,Z1482⟩,(R (R Z2140 u41 41) u58 58),Z2742⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2975 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3863,Z979,Z979⟩,⟨Z1615,Z4149,Z1615,Z1615⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z471,Z3268,Z471,Z471⟩,⟨(R u71 Z1150 71),Z3957,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1789,Z2419⟩,⟨⟨(R u6 Z638 6),Z3382,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,Z4021,Z1387,Z1387⟩,(R u70 Z1940 70),Z2649⟩,⟨⟨(R u1 Z798 1),Z3616,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1508,Z4085,Z1508,Z1508⟩,Z2214,(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u59 (R u57 Z3013 57) 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1006,Z3897,Z1006,Z1006⟩,⟨Z1639,Z4165,Z1639,Z1639⟩,Z2343⟩,⟨⟨Z521,Z3284,Z521,Z521⟩,⟨Z1193,Z3973,Z1193,Z1193⟩,Z1832,Z2455⟩,⟨⟨(R u70 Z676 70),Z3436,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1408,Z4037,Z1408,Z1408⟩,(R u71 Z1999 71),Z2665⟩,⟨⟨Z868,Z3688,Z868,Z868⟩,⟨Z1529,Z4101,Z1529,Z1529⟩,Z2234,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2850,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z923,Z3758,Z923,Z923⟩,⟨Z1564,Z4121,Z1564,Z1564⟩,Z2260⟩,⟨⟨Z368,(R u54 Z3172 54),Z368,Z368⟩,⟨(R u6 Z1060 6),Z3927,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1720,Z2372⟩,⟨⟨Z572,Z3311,Z572,Z572⟩,⟨(R (R Z1294 u25 25) u58 58),Z3993,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1869,Z2482⟩,⟨⟨(R u71 Z730 71),Z3510,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4057,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2054,Z2692⟩⟩,⟨⟨⟨Z141,Z2894,Z141,Z141⟩,⟨Z951,Z3816,Z951,Z951⟩,⟨Z1584,Z4137,Z1584,Z1584⟩,Z2291⟩,⟨⟨Z440,Z3246,Z440,Z440⟩,⟨(R u7 Z1113 7),Z3945,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1749,Z2392⟩,⟨⟨Z612,Z3337,Z612,Z612⟩,⟨Z1375,Z4009,Z1375,Z1375⟩,(R Z1903 u69 69),(R Z2617 u49 49)⟩,⟨⟨Z775,Z3585,Z775,Z775⟩,⟨Z1487,Z4073,Z1487,Z1487⟩,(R u122 Z2155 122),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z984,Z3873,Z984,Z984⟩,⟨Z1621,Z4153,Z1621,Z1621⟩,Z2329⟩,⟨⟨Z478,Z3272,Z478,Z478⟩,⟨(R u71 Z1156 71),Z3961,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2424⟩,⟨⟨(R u6 Z647 6),Z3388,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z4025,Z1391,Z1391⟩,(R Z1952 u118 118),Z2653⟩,⟨⟨(R u65 Z830 65),Z3620,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1512,Z4089,Z1512,Z1512⟩,(R Z2221 u123 123),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u59 Z3057 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1022,Z3902,Z1022,Z1022⟩,(R u1 Z1653 1),Z2351⟩,⟨⟨Z527,Z3294,Z527,Z527⟩,⟨Z1200,Z3977,Z1200,Z1200⟩,Z1837,Z2459⟩,⟨⟨Z686,Z3443,Z686,Z686⟩,⟨Z1414,Z4041,Z1414,Z1414⟩,(R u71 Z2004 71),Z2675⟩,⟨⟨Z875,Z3707,Z875,Z875⟩,⟨Z1533,Z4105,Z1533,Z1533⟩,Z2238,Z2829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z3715,Z892,Z892⟩,⟨Z1538,Z4110,Z1538,Z1538⟩,Z2243⟩,⟨⟨(R u71 Z313 71),(R u122 Z3089 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3910,Z1037,Z1037⟩,(R (R Z1687 u105 105) u113 113),Z2359⟩,⟨⟨Z553,Z3299,Z553,Z553⟩,⟨Z1212,Z3982,Z1212,Z1212⟩,Z1847,Z2465⟩,⟨⟨(R u7 Z697 7),Z3477,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1419,Z4046,Z1419,Z1419⟩,Z2022,Z2680⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2857,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z929,Z3763,Z929,Z929⟩,⟨Z1570,Z4126,Z1570,Z1570⟩,Z2267⟩,⟨⟨(R u65 Z396 65),(R u122 Z3197 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z3933,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1727,Z2379⟩,⟨⟨Z578,Z3316,Z578,Z578⟩,⟨Z1322,Z3998,Z1322,Z1322⟩,Z1881,Z2487⟩,⟨⟨Z746,Z3524,Z746,Z746⟩,⟨Z1468,Z4062,Z1468,Z1468⟩,Z2117,Z2698⟩⟩,⟨⟨⟨Z187,(R Z2907 u118 118),Z187,Z187⟩,⟨Z972,Z3829,Z972,Z972⟩,⟨Z1607,Z4142,Z1607,Z1607⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z454,(R (R Z3260 u123 123) u125 125),Z454,Z454⟩,⟨(R u7 Z1127 7),Z3950,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1775,Z2411⟩,⟨⟨Z622,Z3353,Z622,Z622⟩,⟨Z1380,Z4014,Z1380,Z1380⟩,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z786,Z3596,Z786,Z786⟩,⟨Z1493,Z4078,Z1493,Z1493⟩,(R u122 Z2163 122),(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u59 (R u57 Z3000 57) 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3878,Z998,Z998⟩,⟨Z1628,Z4158,Z1628,Z1628⟩,Z2334⟩,⟨⟨Z506,Z3277,Z506,Z506⟩,⟨Z1174,Z3966,Z1174,Z1174⟩,Z1824,Z2433⟩,⟨⟨(R u70 Z661 70),Z3422,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1400,Z4030,Z1400,Z1400⟩,(R u7 Z1976 7),Z2658⟩,⟨⟨Z850,Z3644,Z850,Z850⟩,⟨Z1518,Z4094,Z1518,Z1518⟩,Z2226,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2841,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z3733,Z897,Z897⟩,⟨Z1547,Z4114,Z1547,Z1547⟩,Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3093 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3918,Z1045,Z1045⟩,Z1698,Z2363⟩,⟨⟨Z558,Z3304,Z558,Z558⟩,⟨Z1269,Z3986,Z1269,Z1269⟩,Z1851,Z2472⟩,⟨⟨(R u71 Z717 71),Z3495,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1423,Z4050,Z1423,Z1423⟩,Z2035,Z2684⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u54 Z2863 54),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z3780,Z937,Z937⟩,⟨Z1575,Z4130,Z1575,Z1575⟩,Z2271⟩,⟨⟨Z421,(R u59 Z3217 59),Z421,Z421⟩,⟨(R u70 Z1089 70),Z3937,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2383⟩,⟨⟨Z590,Z3320,Z590,Z590⟩,⟨Z1356,Z4002,Z1356,Z1356⟩,Z1889,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z758,Z3564,Z758,Z758⟩,⟨(R (R Z1479 u89 89) u125 125),Z4066,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2135,(R u54 Z2704 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2911 u118 118),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3860,Z976,Z976⟩,⟨Z1611,Z4146,Z1611,Z1611⟩,Z2317⟩,⟨⟨Z463,Z3265,Z463,Z463⟩,⟨(R u71 Z1144 71),Z3954,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2415⟩,⟨⟨(R Z630 u69 69),Z3376,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1384,Z4018,Z1384,Z1384⟩,(R u54 (R u6 Z1925 6) 54),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z791,Z3613,Z791,Z791⟩,⟨Z1499,Z4082,Z1499,Z1499⟩,Z2201,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u59 (R u57 Z3010 57) 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3882,Z1002,Z1002⟩,⟨Z1636,Z4162,Z1636,Z1636⟩,Z2340⟩,⟨⟨Z513,Z3281,Z513,Z513⟩,⟨Z1187,Z3970,Z1187,Z1187⟩,Z1828,Z2442⟩,⟨⟨(R u70 Z670 70),Z3432,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z4034,Z1405,Z1405⟩,(R u71 Z1993 71),Z2662⟩,⟨⟨Z858,Z3656,Z858,Z858⟩,⟨Z1525,Z4098,Z1525,Z1525⟩,Z2230,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2846,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z902,Z3746,Z902,Z902⟩,⟨Z1561,Z4118,Z1561,Z1561⟩,Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3098,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),Z3924,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1710,Z2368⟩,⟨⟨Z566,Z3308,Z566,Z566⟩,⟨(R (R Z1291 u25 25) u58 58),Z3990,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1860,Z2479⟩,⟨⟨(R u71 Z726 71),Z3505,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1449 u25 25),Z4054,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2048,Z2689⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2890,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z3801,Z947,Z947⟩,⟨Z1581,Z4134,Z1581,Z1581⟩,Z2275⟩,⟨⟨Z433,Z3231,Z433,Z433⟩,⟨(R u70 Z1100 70),Z3942,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,Z2388⟩,⟨⟨(R Z602 u5 5),Z3331,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4006,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R Z1900 u69 69),(R u122 Z2587 122)⟩,⟨⟨Z769,Z3570,Z769,Z769⟩,⟨Z1484,Z4070,Z1484,Z1484⟩,(R (R Z2141 u41 41) u58 58),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3864,Z981,Z981⟩,⟨Z1616,Z4150,Z1616,Z1616⟩,(R Z2326 u125 125)⟩,⟨⟨Z472,Z3269,Z472,Z472⟩,⟨(R u71 Z1152 71),Z3958,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1794,Z2420⟩,⟨⟨(R u6 Z641 6),Z3384,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,Z4022,Z1388,Z1388⟩,(R u70 Z1944 70),Z2650⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3617,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1509,Z4086,Z1509,Z1509⟩,(R (R Z2217 u105 105) u123 123),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3014 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1009,Z3898,Z1009,Z1009⟩,⟨Z1640,Z4166,Z1640,Z1640⟩,Z2345⟩,⟨⟨Z522,Z3291,Z522,Z522⟩,⟨Z1194,Z3974,Z1194,Z1194⟩,Z1833,Z2456⟩,⟨⟨(R u70 Z677 70),Z3437,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1409,Z4038,Z1409,Z1409⟩,(R u71 Z2000 71),Z2666⟩,⟨⟨Z870,Z3689,Z870,Z870⟩,⟨Z1530,Z4102,Z1530,Z1530⟩,Z2235,Z2815⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2853,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,Z3759,Z924,Z924⟩,⟨Z1565,Z4122,Z1565,Z1565⟩,Z2261⟩,⟨⟨(R u1 Z370 1),(R u54 Z3173 54),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z3928,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1721,Z2374⟩,⟨⟨Z574,Z3312,Z574,Z574⟩,⟨Z1306,Z3994,Z1306,Z1306⟩,(R Z1875 u5 5),Z2483⟩,⟨⟨(R u71 Z732 71),Z3512,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4058,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2059,Z2693⟩⟩,⟨⟨⟨Z161,Z2902,Z161,Z161⟩,⟨Z952,Z3817,Z952,Z952⟩,⟨Z1585,Z4138,Z1585,Z1585⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z443,Z3247,Z443,Z443⟩,⟨(R u7 Z1116 7),Z3946,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,Z2394⟩,⟨⟨Z613,Z3339,Z613,Z613⟩,⟨Z1376,Z4010,Z1376,Z1376⟩,Z1905,Z2626⟩,⟨⟨Z777,Z3589,Z777,Z777⟩,⟨Z1488,Z4074,Z1488,Z1488⟩,(R u122 Z2157 122),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2980 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3874,Z986,Z986⟩,⟨Z1624,Z4154,Z1624,Z1624⟩,Z2330⟩,⟨⟨Z495,Z3273,Z495,Z495⟩,⟨Z1158,Z3962,Z1158,Z1158⟩,Z1812,Z2425⟩,⟨⟨(R u6 Z648 6),Z3403,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4026,Z1392,Z1392⟩,Z1958,Z2654⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3629,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1513,Z4090,Z1513,Z1513⟩,(R (R Z2222 u105 105) u123 123),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 Z3058 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3904,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1661 u41 41) u49 49),Z2353⟩,⟨⟨Z528,Z3295,Z528,Z528⟩,⟨Z1202,Z3978,Z1202,Z1202⟩,Z1839,Z2460⟩,⟨⟨(R u7 Z688 7),Z3446,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1415,Z4042,Z1415,Z1415⟩,Z2005,Z2676⟩,⟨⟨Z878,Z3708,Z878,Z878⟩,⟨Z1534,Z4106,Z1534,Z1534⟩,Z2239,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2838,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z3716,Z894,Z894⟩,⟨Z1539,Z4111,Z1539,Z1539⟩,Z2250⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3090 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,Z3912,Z1039,Z1039⟩,Z1693,Z2360⟩,⟨⟨Z554,Z3300,Z554,Z554⟩,⟨Z1213,Z3983,Z1213,Z1213⟩,Z1848,Z2466⟩,⟨⟨(R u7 Z701 7),Z3479,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1420,Z4047,Z1420,Z1420⟩,Z2025,Z2681⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2858,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z931,Z3775,Z931,Z931⟩,⟨Z1571,Z4127,Z1571,Z1571⟩,Z2268⟩,⟨⟨(R u65 Z399 65),(R (R Z3208 u118 118) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3934,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1730,Z2380⟩,⟨⟨Z579,Z3317,Z579,Z579⟩,⟨(R Z1343 u25 25),Z3999,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1883,Z2541⟩,⟨⟨Z749,Z3546,Z749,Z749⟩,⟨(R (R Z1476 u89 89) u125 125),Z4063,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2128,Z2699⟩⟩,⟨⟨⟨Z188,(R Z2908 u118 118),Z188,Z188⟩,⟨Z973,Z3830,Z973,Z973⟩,⟨Z1608,Z4143,Z1608,Z1608⟩,Z2304⟩,⟨⟨Z457,(R Z3262 u123 123),Z457,Z457⟩,⟨(R u7 Z1130 7),Z3951,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2412⟩,⟨⟨Z625,Z3372,Z625,Z625⟩,⟨Z1381,Z4015,Z1381,Z1381⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z787,Z3602,Z787,Z787⟩,⟨Z1494,Z4079,Z1494,Z1494⟩,(R Z2165 u105 105),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u59 (R u57 Z3001 57) 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3879,Z999,Z999⟩,⟨Z1630,Z4159,Z1630,Z1630⟩,Z2335⟩,⟨⟨Z507,Z3278,Z507,Z507⟩,⟨Z1178,Z3967,Z1178,Z1178⟩,Z1825,Z2434⟩,⟨⟨(R u70 Z664 70),Z3424,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1402,Z4031,Z1402,Z1402⟩,Z1979,Z2659⟩,⟨⟨Z852,Z3652,Z852,Z852⟩,⟨Z1519,Z4095,Z1519,Z1519⟩,Z2227,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2843,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3735,Z898,Z898⟩,⟨Z1549,Z4115,Z1549,Z1549⟩,Z2254⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3094 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3919,Z1048,Z1048⟩,Z1701,Z2365⟩,⟨⟨Z560,Z3305,Z560,Z560⟩,⟨Z1283,Z3987,Z1283,Z1283⟩,Z1852,Z2473⟩,⟨⟨(R u71 Z720 71),Z3498,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1427,Z4051,Z1427,Z1427⟩,Z2042,Z2685⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u54 Z2875 54),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z3782,Z939,Z939⟩,⟨Z1576,Z4131,Z1576,Z1576⟩,Z2272⟩,⟨⟨Z424,Z3221,Z424,Z424⟩,⟨(R u70 Z1091 70),Z3938,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1741,Z2384⟩,⟨⟨Z596,Z3321,Z596,Z596⟩,⟨Z1365,Z4003,Z1365,Z1365⟩,Z1890,(R u122 Z2581 122)⟩,⟨⟨Z760,Z3566,Z760,Z760⟩,⟨(R (R Z1480 u89 89) u125 125),Z4067,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2138 u41 41) u58 58),(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2973 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3861,Z977,Z977⟩,⟨Z1612,Z4147,Z1612,Z1612⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z468,Z3266,Z468,Z468⟩,⟨(R u71 Z1146 71),Z3955,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2416⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1385,Z4019,Z1385,Z1385⟩,(R u70 Z1935 70),Z2647⟩,⟨⟨Z792,Z3614,Z792,Z792⟩,⟨Z1500,Z4083,Z1500,Z1500⟩,Z2203,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u59 (R u57 Z3011 57) 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3883,Z1003,Z1003⟩,⟨Z1637,Z4163,Z1637,Z1637⟩,Z2341⟩,⟨⟨Z516,Z3282,Z516,Z516⟩,⟨Z1190,Z3971,Z1190,Z1190⟩,Z1829,Z2444⟩,⟨⟨(R u70 Z673 70),Z3433,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,Z4035,Z1406,Z1406⟩,(R u71 Z1994 71),Z2663⟩,⟨⟨Z860,Z3658,Z860,Z860⟩,⟨Z1526,Z4099,Z1526,Z1526⟩,Z2231,Z2812⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2847,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z3749,Z907,Z907⟩,⟨Z1562,Z4119,Z1562,Z1562⟩,Z2258⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3103 u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1055 u69 69),Z3925,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1716,Z2369⟩,⟨⟨Z569,Z3309,Z569,Z569⟩,⟨(R (R Z1292 u25 25) u58 58),Z3991,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1863,Z2480⟩,⟨⟨(R u71 Z727 71),Z3508,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4055,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2049,Z2690⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2891,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z3805,Z949,Z949⟩,⟨Z1582,Z4135,Z1582,Z1582⟩,Z2276⟩,⟨⟨Z434,(R Z3235 u61 61),Z434,Z434⟩,⟨(R Z1105 u118 118),Z3943,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1745,Z2389⟩,⟨⟨Z609,Z3333,Z609,Z609⟩,⟨(R Z1373 u123 123),Z4007,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1901 u69 69),(R (R Z2590 u113 113) u118 118)⟩,⟨⟨Z771,Z3575,Z771,Z771⟩,⟨Z1485,Z4071,Z1485,Z1485⟩,(R (R Z2142 u41 41) u58 58),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z3866,Z982,Z982⟩,⟨Z1617,Z4151,Z1617,Z1617⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z473,Z3270,Z473,Z473⟩,⟨(R u71 Z1153 71),Z3959,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1795,Z2421⟩,⟨⟨(R u6 Z642 6),Z3385,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4023,Z1389,Z1389⟩,(R u70 Z1946 70),Z2651⟩,⟨⟨(R u65 Z821 65),Z3618,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1510,Z4087,Z1510,Z1510⟩,(R (R Z2219 u105 105) u123 123),(R u54 Z2767 54)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u59 (R u57 Z3015 57) 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1013,Z3900,Z1013,Z1013⟩,⟨(R u1 Z1644 1),Z4167,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2346⟩,⟨⟨Z525,Z3292,Z525,Z525⟩,⟨Z1196,Z3975,Z1196,Z1196⟩,Z1835,Z2457⟩,⟨⟨(R u70 Z679 70),Z3439,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1410,Z4039,Z1410,Z1410⟩,(R u71 Z2002 71),Z2667⟩,⟨⟨Z872,Z3690,Z872,Z872⟩,⟨Z1531,Z4103,Z1531,Z1531⟩,Z2236,Z2820⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2854,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z3760,Z925,Z925⟩,⟨Z1566,Z4123,Z1566,Z1566⟩,Z2262⟩,⟨⟨(R u1 Z373 1),(R u54 Z3178 54),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3929,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1722,Z2376⟩,⟨⟨Z575,Z3313,Z575,Z575⟩,⟨(R u122 Z1308 122),Z3995,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1877 u5 5),Z2484⟩,⟨⟨Z735,Z3514,Z735,Z735⟩,⟨Z1456,Z4059,Z1456,Z1456⟩,Z2060,Z2694⟩⟩,⟨⟨⟨Z162,Z2903,Z162,Z162⟩,⟨Z963,Z3818,Z963,Z963⟩,⟨Z1586,Z4139,Z1586,Z1586⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z446,Z3257,Z446,Z446⟩,⟨(R u7 Z1118 7),Z3947,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1770,Z2396⟩,⟨⟨Z616,Z3341,Z616,Z616⟩,⟨Z1377,Z4011,Z1377,Z1377⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨Z778,Z3591,Z778,Z778⟩,⟨Z1490,Z4075,Z1490,Z1490⟩,(R u122 Z2159 122),(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R u121 Z2981 121) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z3875,Z987,Z987⟩,⟨Z1625,Z4155,Z1625,Z1625⟩,Z2331⟩,⟨⟨Z500,Z3274,Z500,Z500⟩,⟨Z1163,Z3963,Z1163,Z1163⟩,Z1815,Z2427⟩,⟨⟨(R u6 Z650 6),Z3413,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z4027,Z1393,Z1393⟩,(R u7 Z1962 7),Z2655⟩,⟨⟨Z845,Z3632,Z845,Z845⟩,⟨Z1514,Z4091,Z1514,Z1514⟩,Z2223,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u59 Z3059 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3906,Z1032,Z1032⟩,(R u65 Z1670 65),Z2356⟩,⟨⟨Z550,Z3296,Z550,Z550⟩,⟨Z1204,Z3979,Z1204,Z1204⟩,Z1841,Z2461⟩,⟨⟨(R u7 Z691 7),Z3469,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1416,Z4043,Z1416,Z1416⟩,Z2011,Z2677⟩,⟨⟨Z880,Z3710,Z880,Z880⟩,⟨Z1535,Z4107,Z1535,Z1535⟩,Z2240,Z2834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460625 ok2460625)
