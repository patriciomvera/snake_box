import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (lf 548883) (lf 3557187619) (lf 6241820749) (lf 3424599)) (node (lf 139273) (lf 106115557138605) (lf 8121016361) (lf 14630821978)) (node (lf 7969822190145161576584) (lf 1663051) (lf 2040021) (lf 16107315312)) (node (lf 11745435815) (lf 12544182333624451366932) (lf 3326211) (lf 14227947604))) (node (node (lf 565253) (lf 1360022) (lf 6376087583) (lf 3457387)) (node (lf 10403094675) (lf 13356277955) (lf 1941613) (lf 11275395112)) (node (lf 12684861595) (lf 5436448837) (lf 17249018041) (lf 136349643374616)) (node (lf 792726454291169416) (lf 5973401685) (lf 3162383) (lf 138553095848026))) (node (node (lf 6198790635083801870468) (lf 12953526441) (lf 12987084340326780502048) (lf 3539321)) (node (lf 7822230220957683957892) (lf 7822338331541218279556) (lf 62129856929895) (lf 15436144742)) (node (lf 4362346527) (lf 6375989319) (lf 17248936159) (lf 116560312827956)) (node (lf 11611234469) (lf 8120901705) (lf 3244315) (lf 11611234469))) (node (node (lf 918828892453732484) (lf 12617859226) (lf 1892455) (lf 1187973)) (node (lf 31338296188951) (lf 127008023109831) (lf 132507191877809) (lf 12886089792)) (node (lf 1351717) (lf 101553901283135817486237712) (lf 8658034753) (lf 131954281152576)) (node (lf 16040452267) (lf 104576584825608357357961242) (lf 3342661) (lf 16040452267)))) (node (node (node (lf 1597573) (lf 33538661834773) (lf 8389369885) (lf 3391835)) (node (lf 1187977) (lf 174826577051678) (lf 7584129065) (lf 15436128358)) (node (lf 14698127515) (lf 12175256455500821782594) (lf 2072757) (lf 16912621692)) (node (lf 127005338427555) (lf 1761367) (lf 3482023) (lf 119861129461846))) (node (node (lf 1613957) (lf 66524816023605) (lf 14967070935) (lf 3457393)) (node (lf 29139004497941) (lf 1613893) (lf 68726792478797) (lf 12886007872)) (node (lf 14832378013) (lf 14027432139) (lf 8389615707) (lf 109962437656616)) (node (lf 1400875) (lf 5973401673) (lf 3326223) (lf 136354743648356))) (node (node (lf 630801) (lf 16711622825) (lf 6778806339) (lf 3391869)) (node (lf 10256524826167014998022) (lf 56630687883331) (lf 132507192058031) (lf 16107233392)) (node (lf 87045020344130017658339344) (lf 16040730831) (lf 17181819102) (lf 126455917625396)) (node (lf 12685025453) (lf 119311441764553) (lf 3309873) (lf 12685025453))) (node (node (lf 647215) (lf 35738221977629) (lf 15973802150) (lf 11275378728)) (node (lf 84628054252200188107194376) (lf 1646665) (lf 9445818464107209818288) (lf 14228267092)) (node (lf 55528894341157) (lf 941365585509941392) (lf 17249050817) (lf 117661166649416)) (node (lf 35737416605737) (lf 122610245001371) (lf 3195211) (lf 35737416605737)))) (node (node (node (lf 1335443) (lf 11363464596172608667668) (lf 121510733455517) (lf 3375457)) (node (lf 1204243) (lf 141300197728441) (lf 8121098313) (lf 16107217008)) (node (lf 14698111123) (lf 120410416439491) (lf 1135043460841767092) (lf 109961363914776)) (node (lf 1384489) (lf 103367511405016791359471638) (lf 3178761) (lf 131955757547606))) (node (node (lf 581639) (lf 35737953443865) (lf 14967038159) (lf 3424627)) (node (lf 83418980732527781374738436) (lf 55531042086981) (lf 68726792429613) (lf 14228185172)) (node (lf 2214846487) (lf 14027432133) (lf 70926889492573) (lf 125355600674856)) (node (lf 11745452195) (lf 48934106505241) (lf 3326229) (lf 136354877866086))) (node (node (lf 1417361) (lf 106115288604825) (lf 7181459523) (lf 3506557)) (node (lf 118208171548823) (lf 118210990497987) (lf 16040911023) (lf 16912539772)) (node (lf 864779649745649808) (lf 14966972615) (lf 70926889590897) (lf 138550545711156)) (node (lf 8707709976289488486564) (lf 136903762043033) (lf 3522869) (lf 8707709976289488486564))) (node (node (lf 1695889) (lf 12953559221) (lf 7584145509) (lf 12885991488)) (node (lf 119307817394327) (lf 119310502125765) (lf 974931) (lf 14630920282)) (node (lf 125905692598437) (lf 5704933443) (lf 141304224686273) (lf 13422641224)) (node (lf 106114751783081) (lf 122060489179290) (lf 3342673) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 1507494) (lf 1135028616360984732) (lf 3514795)) (node (lf 1812127763) (lf 1153027620096835744) (lf 59930565173323) (lf 16912523388)) (node (lf 6241361941) (lf 1679437) (lf 2039929) (lf 125354526933016)) (node (lf 101716168335525) (lf 122060287959190) (lf 3195149) (lf 126458467762266))) (node (node (lf 1630343) (lf 12953526453) (lf 6376005665) (lf 3424633)) (node (lf 99516339658901) (lf 125907571876035) (lf 132507057823917) (lf 14630838362)) (node (lf 10671579287) (lf 15906611405) (lf 14020088513050138345532) (lf 136350717116456)) (node (lf 4094009381) (lf 5973385241) (lf 3408153) (lf 16912449642))) (node (node (lf 1679493) (lf 9150449853405299277976) (lf 7315693637) (lf 1089543)) (node (lf 14429708439) (lf 127008023060679) (lf 62129856716849) (lf 11275477032)) (node (lf 11208532131) (lf 5436465225) (lf 70926889525313) (lf 119859653066816)) (node (lf 11879702699) (lf 1117012018828214424) (lf 3473729) (lf 11879702699))) (node (node (lf 1433759) (lf 12685058221) (lf 8121098343) (lf 14228168788)) (node (lf 6789122479188201341064) (lf 936859236700815496) (lf 679987) (lf 15436226662)) (node (lf 8412526040113556504708) (lf 5839151123) (lf 3187075) (lf 117661971955796)) (node (lf 132504104607913) (lf 8389369947) (lf 3490133) (lf 132504104607913))))) (node (node (node (node (lf 9518817198302440767492) (lf 3557187603) (lf 8389369941) (lf 3473751)) (node (lf 270353) (lf 106115557138589) (lf 6912811049) (lf 15301640197)) (node (lf 7969822190145161560200) (lf 58829979623499) (lf 2039989) (lf 16643981329)) (node (lf 127005338443943) (lf 12544200349672429617172) (lf 3350935) (lf 131955623329876))) (node (node (lf 1122437) (lf 1515577) (lf 6376054863) (lf 3342701)) (node (lf 10403111059) (lf 13624713411) (lf 62129722712165) (lf 12080021511)) (node (lf 14832345243) (lf 6241787981) (lf 16711884985) (lf 138548666662936)) (node (lf 828755251310133384) (lf 48934106603593) (lf 3211535) (lf 126459138850916))) (node (node (lf 7379382255801213173892) (lf 12953526425) (lf 12987084339227268874272) (lf 3187075)) (node (lf 1237015) (lf 8412670172895966150788) (lf 61030076833871) (lf 868359)) (node (lf 35736342732825) (lf 14027448523) (lf 17181819102) (lf 117659824472116)) (node (lf 12684992683) (lf 5973286937) (lf 3277089) (lf 12684992683))) (node (node (lf 253969) (lf 1392794) (lf 108203214782563297027211302) (lf 10200743941)) (node (lf 84628054252200188107210772) (lf 8486430125394151096454) (lf 1153054011731837136) (lf 13422362641)) (node (lf 29139809902627) (lf 114912858317001) (lf 8657969217) (lf 136352327729216)) (node (lf 16040452263) (lf 104576584816600607743361050) (lf 3211591) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 11363464596172608782372) (lf 68725718556749) (lf 3440987)) (node (lf 1319057) (lf 1581121) (lf 8121000009) (lf 868357)) (node (lf 10671579283) (lf 12175328513094859710530) (lf 1876181) (lf 92369177608216)) (node (lf 15503515811) (lf 103367511432038939215151174) (lf 3514795) (lf 125358687682646))) (node (node (lf 73735) (lf 31339638497305) (lf 122610245099679) (lf 3482023)) (node (lf 46732801155093) (lf 46734143692867) (lf 68726792478765) (lf 13422362631)) (node (lf 12684861589) (lf 13758980293) (lf 8255266907) (lf 116559507521576)) (node (lf 25841543503907) (lf 8120901719) (lf 3195157) (lf 138553766936676))) (node (node (lf 630813) (lf 16711622809) (lf 6778806307) (lf 3416479)) (node (lf 10256777031044682629126) (lf 56630687948871) (lf 16175194319) (lf 16643981319)) (node (lf 106113677910169) (lf 13893198023) (lf 17181819102) (lf 12080463924)) (node (lf 12684992677) (lf 119311441764505) (lf 3391797) (lf 12684992677))) (node (node (lf 9961593105864873607174) (lf 68723839311925) (lf 15503769766) (lf 12080021509)) (node (lf 88520954929301) (lf 44535120453701) (lf 1153054011731607728) (lf 14362001425)) (node (lf 99517145063587) (lf 1080978823360118928) (lf 17249018097) (lf 119860189937736)) (node (lf 62126769446953) (lf 122060556427466) (lf 3342667) (lf 62126769446953)))) (node (node (node (lf 1597587) (lf 103916265447589) (lf 139103053766861) (lf 3408225)) (node (lf 1543675923) (lf 869298094524989600) (lf 8121098281) (lf 16643981317)) (node (lf 981871590655615122) (lf 113263389532354) (lf 8121147495) (lf 116558433779736)) (node (lf 3288670245) (lf 103367511432038389123694614) (lf 3211529) (lf 136353804124246))) (node (node (lf 1122439) (lf 66524816023593) (lf 14967038111) (lf 3252619)) (node (lf 83418980840616371454885892) (lf 97926681079912863791333380) (lf 110016382146554406048989228) (lf 14362001415)) (node (lf 10805829787) (lf 14832771277) (lf 14020102025499227553884) (lf 126455112319016)) (node (lf 95669055742114) (lf 66526426882073) (lf 3162391) (lf 138553901154406))) (node (node (lf 1679505) (lf 136902151184553) (lf 7181459491) (lf 3539325)) (node (lf 14429659287) (lf 127007083520195) (lf 1080995317645164718) (lf 10200743953)) (node (lf 864779649745617040) (lf 16040714439) (lf 8658067577) (lf 109964048269376)) (node (lf 1433647) (lf 119311307448473) (lf 3309887) (lf 1433647))) (node (node (lf 1302663) (lf 12953559213) (lf 8121016421) (lf 13422362629)) (node (lf 101715094462601) (lf 110514274869385) (lf 974899) (lf 15301640209)) (node (lf 125906229469349) (lf 5704933395) (lf 141303956250817) (lf 131954818023496)) (node (lf 132503030849705) (lf 1810525) (lf 3375445) (lf 132503030849705)))) (node (node (node (lf 73733) (lf 1507478) (lf 1826911) (lf 3457383)) (node (lf 3422740499) (lf 1153027619828400288) (lf 109412288176133265261609034) (lf 10200743943)) (node (lf 6241624093) (lf 5436448843) (lf 8120901689) (lf 126454038577176)) (node (lf 101716705222823) (lf 118761685827734) (lf 3260685) (lf 14630600794))) (node (node (lf 1122313) (lf 12416622761) (lf 12987084340327049003088) (lf 3449251)) (node (lf 117108525703317) (lf 125908377182403) (lf 1135039063399170220) (lf 15301640199)) (node (lf 14966579355) (lf 1695823) (lf 14020102025498287898684) (lf 138549740404776)) (node (lf 7315234853) (lf 66526426865737) (lf 3490073) (lf 136355548954736))) (node (node (lf 1417373) (lf 1540266) (lf 15906676933) (lf 1106053)) (node (lf 7895918115861830975622) (lf 118211393151171) (lf 7583965233) (lf 12080021521)) (node (lf 11476967587) (lf 5436448841) (lf 8658067521) (lf 125357211287616)) (node (lf 11879702695) (lf 1794139) (lf 3522881) (lf 11879702695))) (node (node (lf 1695903) (lf 12685058205) (lf 7584145481) (lf 14362001413)) (node (lf 7969714099905612644488) (lf 972888033719779464) (lf 13651140118577370775602) (lf 868369)) (node (lf 1368103) (lf 1744981) (lf 3195139) (lf 119860995244116)) (node (lf 7084346957107568115856) (lf 6241869853) (lf 3539285) (lf 7084346957107568115856))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 6241820701) (lf 3490135)) (node (lf 401425) (lf 139101174472885) (lf 8121098341) (lf 15301910628)) (node (lf 1269787) (lf 58829979639883) (lf 2072805) (lf 16644186232)) (node (lf 15503532199) (lf 14832836821) (lf 3416479) (lf 136353669906516))) (node (node (lf 1220741) (lf 35737953542185) (lf 6376054815) (lf 3285391)) (node (lf 1220629) (lf 13624729795) (lf 68727060930667) (lf 12080701492)) (node (lf 10805813397) (lf 6241755205) (lf 140754200232120) (lf 98967321215016)) (node (lf 828759099802173576) (lf 66526426882133) (lf 3260687) (lf 15301689444))) (node (node (lf 237585) (lf 16711688377) (lf 6913040483) (lf 3219847)) (node (lf 47830433718291) (lf 1630279) (lf 16175194343) (lf 1106026)) (node (lf 4362346525) (lf 14027448519) (lf 2097390) (lf 119858847760436)) (node (lf 15906218155) (lf 8120901657) (lf 3359011) (lf 15906218155))) (node (node (lf 385041) (lf 1548349) (lf 131407143297191) (lf 10201636888)) (node (lf 84628054252196339615170568) (lf 8486466157489772093574) (lf 1153054011731837104) (lf 13422960712)) (node (lf 29140078370853) (lf 132505178595529) (lf 17249050873) (lf 138551351017536)) (node (lf 1071953480082866342) (lf 122610379350171) (lf 3342663) (lf 1071953480082866342)))) (node (node (node (lf 1335431) (lf 11363464596172608782356) (lf 121510733455565) (lf 3490139)) (node (lf 1450129) (lf 96718788228421268288241696) (lf 8120999977) (lf 1089642)) (node (lf 120407194820755) (lf 120410416455883) (lf 1876149) (lf 98966247473176)) (node (lf 15503581351) (lf 103366625961301253300994070) (lf 3547567) (lf 126458199326806))) (node (node (lf 188423) (lf 66524279119913) (lf 14967070927) (lf 3359091)) (node (lf 46732801187861) (lf 55531042021443) (lf 68727060930661) (lf 13422878792)) (node (lf 14832607389) (lf 14832738507) (lf 2072701) (lf 117659019165736)) (node (lf 11745468587) (lf 5973401625) (lf 3227925) (lf 15435907174))) (node (node (lf 9887797121271134814212) (lf 106115288703145) (lf 7181492323) (lf 3441021)) (node (lf 10268893331) (lf 98531217785703672605851654) (lf 16175194287) (lf 16644104312)) (node (lf 106113677893785) (lf 14966972619) (lf 1949918) (lf 131953475846196)) (node (lf 15906218149) (lf 136903762043081) (lf 3424565) (lf 15906218149))) (node (node (lf 1302673) (lf 68723839311917) (lf 130857387475110) (lf 12080685108)) (node (lf 101715094462613) (lf 48933703852103) (lf 1153054011597390000) (lf 14362484822)) (node (lf 125905424130211) (lf 5839167571) (lf 17249018049) (lf 125357748158536)) (node (lf 91882494582086001678942224) (lf 122060556427418) (lf 3178833) (lf 91882494582086001678942224)))) (node (node (node (lf 1597603) (lf 12685090997) (lf 139103053766813) (lf 3440993)) (node (lf 1812111379) (lf 1153027620096901296) (lf 7583899689) (lf 16644087928)) (node (lf 4093911069) (lf 119860593524939) (lf 8121147479) (lf 117657945423896)) (node (lf 89462576903014139050622984) (lf 122609976533143) (lf 3326217) (lf 138552827412566))) (node (node (lf 1237127) (lf 66524816023577) (lf 1004422578034032798) (lf 3375481)) (node (lf 99516071190675) (lf 112713432342723) (lf 139104396091621) (lf 14362402902)) (node (lf 10805829783) (lf 15906513101) (lf 14020102025499227553852) (lf 11275157544)) (node (lf 3288703013) (lf 5973385289) (lf 3277079) (lf 16107044970))) (node (node (lf 1286277) (lf 136902151184537) (lf 1876069) (lf 3383707)) (node (lf 10671546515) (lf 118211393167559) (lf 1974385) (lf 10201735192)) (node (lf 1335331) (lf 16040845519) (lf 70926889590849) (lf 116561118134336)) (node (lf 4228259887) (lf 136903761928345) (lf 3350935) (lf 4228259887))) (node (node (lf 1433735) (lf 12953559197) (lf 6913040457) (lf 13422862408)) (node (lf 119309428007063) (lf 119311039013061) (lf 1007699) (lf 15302008932)) (node (lf 6641602578041397330052) (lf 6107619411) (lf 1157563659344281792) (lf 136352864600136)) (node (lf 132504104607919) (lf 6241869909) (lf 3391829) (lf 132504104607919)))) (node (node (node (lf 172037) (lf 12349390998) (lf 6376087639) (lf 3359083)) (node (lf 3422773267) (lf 4765294659) (lf 109412288176133265261609002) (lf 10201653272)) (node (lf 10805813403) (lf 5167996997) (lf 13872528070710259286072) (lf 10201415704)) (node (lf 101716168335497) (lf 122060220711062) (lf 3293453) (lf 131956025983066))) (node (node (lf 79791760605864921497911300) (lf 12416622745) (lf 12987084340327049003040) (lf 3473785)) (node (lf 6641530511650192507012) (lf 117111747322053) (lf 1135037413527748780) (lf 15301927012)) (node (lf 14966579351) (lf 5436465227) (lf 17249050845) (lf 105565196386356)) (node (lf 7315365933) (lf 48933972287513) (lf 3522841) (lf 138554572243056))) (node (node (lf 1679517) (lf 1540250) (lf 15369543845) (lf 1187845)) (node (lf 1253401) (lf 127007486173379) (lf 111225898279995991998988336) (lf 12080783412)) (node (lf 11476983971) (lf 7583965261) (lf 8658034801) (lf 126456722931776)) (node (lf 16040468655) (lf 104576584825608357357961290) (lf 3547567) (lf 16040468655))) (node (node (lf 1695919) (lf 16980091061) (lf 7584145449) (lf 14362386518)) (node (lf 7969822190145161576596) (lf 972891882211819656) (lf 2072825) (lf 1187946)) (node (lf 56628003266595) (lf 12544200349672429731908) (lf 3219847) (lf 125358553464916)) (node (lf 8855234388183685070992) (lf 68725718605909) (lf 3359063) (lf 8855234388183685070992))))) (node (node (node (node (lf 1335429) (lf 31339638579221) (lf 8389369933) (lf 3359067)) (node (lf 663569) (lf 9298023808193998979228) (lf 7584129097) (lf 15435874309)) (node (lf 1270031589472165906) (lf 58829979607107) (lf 2072789) (lf 16912449553)) (node (lf 11745419427) (lf 990910679573102740) (lf 3449251) (lf 138552693194836))) (node (node (lf 1351813) (lf 35737953542169) (lf 52232909938719) (lf 3408241)) (node (lf 46732801122323) (lf 111063963566275) (lf 68726792478821) (lf 12885426183)) (node (lf 12684894365) (lf 7315497029) (lf 8389615723) (lf 105564391079976)) (node (lf 828759099802157192) (lf 48934106603545) (lf 3293455) (lf 131956697071716))) (node (node (lf 368657) (lf 12416524441) (lf 7181475939) (lf 3375485)) (node (lf 47830836387863) (lf 56630687899719) (lf 132507192058063) (lf 16107044871)) (node (lf 4362346521) (lf 14966989007) (lf 2097374) (lf 125356405981236)) (node (lf 11879686309) (lf 66526426767385) (lf 3457321) (lf 11879686309))) (node (node (lf 647185) (lf 35738221977645) (lf 15973802182) (lf 11274616837)) (node (lf 84628054252200188107210760) (lf 8486466157489704943750) (lf 1085498367919390896) (lf 14227767313)) (node (lf 55528894308389) (lf 132505178579145) (lf 17249050865) (lf 116561655005256)) (node (lf 1450033) (lf 121510733373595) (lf 3162443) (lf 1450033)))) (node (node (node (lf 1597575) (lf 11363446580124630417428) (lf 139103053766869) (lf 3318163)) (node (lf 1712273) (lf 96718788228420168508112928) (lf 6778593321) (lf 16107044869)) (node (lf 14698143899) (lf 120410282221763) (lf 1745077) (lf 105563317338136)) (node (lf 8486285992611741450374) (lf 103367511432038939215151126) (lf 3383707) (lf 14362165334))) (node (node (lf 319495) (lf 66524279119897) (lf 14967070879) (lf 3391859)) (node (lf 83417800140907063963435012) (lf 55531042054213) (lf 68726792429645) (lf 14227767303)) (node (lf 1302559) (lf 15906480331) (lf 70926889607277) (lf 119858042454056)) (node (lf 11611234467) (lf 66526426882121) (lf 3277077) (lf 131956831289446))) (node (node (lf 1286289) (lf 101716973658265) (lf 6913024035) (lf 3473789)) (node (lf 10671562903) (lf 113812943986883) (lf 16040911055) (lf 16912449543)) (node (lf 725166411895472272) (lf 16040714443) (lf 2105473) (lf 136351522422836)) (node (lf 15906349229) (lf 119311441666201) (lf 3506485) (lf 15906349229))) (node (node (lf 1433745) (lf 68723839311901) (lf 130857387475110) (lf 12885426181)) (node (lf 119307280507029) (lf 114912455614661) (lf 1007735) (lf 14630469649)) (node (lf 99517413531813) (lf 6107603027) (lf 17248952513) (lf 126457259802696)) (node (lf 132503030849709) (lf 120960977551514) (lf 3211601) (lf 132503030849709)))) (node (node (node (lf 873787397950718084) (lf 846777897163456660) (lf 1135028616763637916) (lf 3490145)) (node (lf 3422724115) (lf 1153027620096901280) (lf 8120770601) (lf 16912449541)) (node (lf 4093878293) (lf 119860593516738) (lf 7986798679) (lf 119856968712216)) (node (lf 97318121824421) (lf 122060287959238) (lf 3178765) (lf 125358956118106))) (node (node (lf 1368199) (lf 66524279021593) (lf 6376104017) (lf 3408249)) (node (lf 117108257235091) (lf 117111478853827) (lf 132507057823949) (lf 14630469639)) (node (lf 14966595743) (lf 14832738501) (lf 14020102025499227422780) (lf 131952670539816)) (node (lf 7315267629) (lf 8120901717) (lf 3326231) (lf 16643981418))) (node (node (lf 1417349) (lf 136901614182553) (lf 59930162520133) (lf 1105925)) (node (lf 14429642899) (lf 127007486189767) (lf 7584211025) (lf 11274616849)) (node (lf 87650737709102135901454371) (lf 1712209) (lf 8658067569) (lf 117660629778496)) (node (lf 4228243499) (lf 1117012018962530456) (lf 3408193) (lf 4228243499))) (node (node (lf 1695879) (lf 16980123837) (lf 6913040425) (lf 14227767301)) (node (lf 119307817394313) (lf 972891882211819716) (lf 1007667) (lf 15435874321)) (node (lf 8412490009117514285188) (lf 5839151171) (lf 3162371) (lf 138551887888456)) (node (lf 106114751766697) (lf 6241869901) (lf 3424597) (lf 106114751766697)))) (node (node (node (lf 303109) (lf 12349390998) (lf 6376087631) (lf 3391851)) (node (lf 10134659219) (lf 5033730115) (lf 109412288167125515646877738) (lf 11274616839)) (node (lf 10537361557) (lf 7315497035) (lf 17249018073) (lf 131951596797976)) (node (lf 6789194545579406164104) (lf 1777753) (lf 3326221) (lf 136354072559706))) (node (node (lf 110512261243017) (lf 16711622837) (lf 12987084340327048937504) (lf 3506553)) (node (lf 7822122132367603810436) (lf 125908377215173) (lf 1957999) (lf 15435874311)) (node (lf 1318945) (lf 5436465223) (lf 17249050813) (lf 109963242962996)) (node (lf 11879686315) (lf 66526426865689) (lf 3162395) (lf 138555109113976))) (node (node (lf 1679533) (lf 12617859226) (lf 129757741613220) (lf 1089553)) (node (lf 18143619768341) (lf 127008023044291) (lf 141303419363565) (lf 12885426193)) (node (lf 93469629776035) (lf 7583965257) (lf 70926621089857) (lf 12885770304)) (node (lf 11745452199) (lf 104575551798932480008470554) (lf 3178821) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 16980091037) (lf 8121016393) (lf 14630469637)) (node (lf 7969822186296669536392) (lf 972891882211803272) (lf 2040037) (lf 16107044881)) (node (lf 11342766243) (lf 12544200349672429731860) (lf 3260675) (lf 126458065109076)) (node (lf 8855301943827497320592) (lf 68725718605853) (lf 3408215) (lf 8855301943827497320592))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x143437a487382f618d2438c1b304c521be157837c90db0db4157840306f921ae1b6837c90d315ac2a3480d811a0224124880c90cf1b84432c2450b31218e1b6837e90c3062c237484b831611aa2edc31307e116362c685da8fe30db4201837f108a14e23ecc14701c51666046808b0ada0a6a2cbc3770aed161625385348373166403541b5837206d414743d7897e1512028c05109fa141438286f507ae11cc37c43d789fa1c1428286f5090a1c04047808d0ace1fc21c2c5970099014637e808d011201bc02887090a4e0e1437485010a161c1437a8553094e0f5c31b85850c9214d4132825b036605740ad848d03421b622c3c08d0116088c14943d78a1e1b7428586f50a021c141cf848b0dca0f241e986ed0daa08bc41343858dfa1c242938403109613fc28687050dba154c43086e507ae0e1437043d7873e09ac11488310b0e192405585850daa18dc1e788270dd90e1637e870906f6100c42588610dca13fc38285530a1a1b741c28527073e01c4037806d00a6014402787d90daa0f5c11780ab0b0e099412d825d0366004400a8113062610a41f545878a6e192432685850b0e18dc2e6851d09e608323ecc527073e023c0458089079e1bb428a836d0fb2099429b86490c9a16142c386370bee209c1bf837d0446029415480f905f2030c16285ff07211f66293808d01160a64149856f04461c0441384a50fb218e2430c4ff0e0a217e248849708fe1c0436c85f90df1217637c885b830a19ca425c70908061bf4293808f011a014c02886f5097a129c42587050a06147c36e84ed0e02155c299864d0b0e17dc42d84870dc9216e1cf83cd07aa1bb436a885186da2136055837e90971bd40298051097a023c0468473090a1be438084c509cd15e615482f88aef15e42bb4849858e0e2a1c2c053009e0e1420c483b8c7e202c1bf483184d6155429b482581560832107c4f30156059c115820e902f0a8c19582c290270904406c18503491ffe264818908d119ce12082188b770b842dd466f8f1611c43c6466780a2014c04784bd09d9105620a876f091e1cca20ac47508ee1ca2209c4150825152e266854a8caf132c1b284ea8c7b0b5c23346018486086a2fec3cb073517e60c288028beb07e414a45cb845221222e3c41b0a8d16ee26384668b1f1a2c25386828b17201c31b45898b1e17f41c541e78186086a0cac63b0c0105ee32a85fc803f030c4068693109a17d440686931062030c32b866f003e209c2a7855d0d1e151410d84c50482216c343401f902a19ac00f801d003618dc31e863f0b0a16242c585cb0b8e16ec10880e904ca04fc10d8221048205ec333819503ce124c2fc82988caf17d440686931062158428a801d0036147431f858b0b7621522fcc56f0d1d17d633d880d0d2620c40618673045e205c33785f50a9e195a2fac021003e00742fa84f109e6144c10786870b9e162c2fc83810cee1ffc41245f59026008400f801d0b9617d410784f904360e0412086770ffe199a40bc22f1076007c00e801b09e6205a41dc22f003a006c42888548ce7030c335867310951ffe24084970ffd19ce4068693046a19ec33588310186007400d8855004200742dc88510b0a13c428985f507021a1c33b87fb0ce6125c41d485b8902199a414c24d105121462dd858b0c7e211e2b0851c8fff1ffc34345a980420074428458380d6160c2d44817841e172c2c285b910a9203606188471062030c40b81470a0619ac40684fd0d2d2036135880c90b317d4325861290af099414b4855828e03a2429c2a105c521462018382909f04441314831909e20c225bc4b700c1213e1dc85010ced213611782350cd6212e40a866e9093158441347d78fae1732423c223043521163eb85f6908706142344841820a20ba41fc4cf0a8520f616c84669077199c10ec1850439203600f801d003603a410888390b7119762c386148caf197432b855d0d1e151c2a284330862203241cc64b0b9520de31f88358c3216ea419c5870c7120c61e28692905f099412e482d85220972415c27704b916fe2bc85bf020d20a60fc829a904f145428e48258cce0614411c241043d20862628544903f0614110481d8482086a40dc6371033192c32448178cde091410d48158472086a409c5850c6e14722e8c58d0ba1204612981f90349203e2628542901b133403f421d84760872405c58b0bf1202610785f90c32173a403c64b0be92016214839c900713142344801898a11b23ffc6730ff70b643fd47fd85b211aa3fdc3c907351fc626284ea8bcf1fc42e545df853e0c7418482b30bce190c2ef47f989a20d4c03f47f7888e128c24e461d8c8e195430e47f58ad6150a3f9c4cb0ace150a3f8c64b0c6d186e315861a8af715ec00147ef886615323f6c11107d9168e2d185fc8fd70e7c1cb87c08b47163c2f94413882601822ccc5a30afb01342be85988aef15dc00147e78fce16823f4c5650a891f9e32185ec8fcb071412d47e384e209723f0c4ad0fbf09ac29a47dd85b20e5a3edc2cf06220a9a2bdc06b0af619142d147d98a661f5e2c3864c8fab091c08047d381a60e6a3e8c18508d51f3e3a487cd88f21d323e5c77f08f21e0a3e4c3ab07821da23e3c7c50f521ec423887ba8f8b1f143d184790f4d1f1623984850f5d1f0e1d5878a8f831f041db83ab0ef11f063c283a10f25) (ReplayFast.packedGroup 6 0x5260a4859b0b850c8e2208323087924760c6846e8143047c05080bc92370e7c1db87c111f61c8236ec6dd0016003c006861891bb100c46e4919848623e248bc00d0c5d0d6e32886170879007e203835a803b024c1bc838e8037007400d801f01c9245615f845e9227034c07f409986f202641c7437386e6029c1bf4911876e1472487c4470e95243606983cf05b20e6a485c373014e20ea484c2af0705241e1b6838e920b0db427d4903815a0832480c00f001600da41dc83b0a3920260558809109b0ee442648ff8dee1afc0dc48fd879623ee069839886b70d6c21d4299827e0a6247cc0d3043516262c486348b830e841d487668b5b16b42e042bb85760a9a47bc08701061102378c78b083a1e5a2eac6f1001e002c00685d491eb008400185e091e71004158837c91e31d1420e874291df1dec20e877891db0dd41c748d191a208cc114872491a31c9c116873c8fe30fe43cf47e1886210cc00746d1868e0d4417e42f585ea139a366c13b0225057e0f081e302bd1b260c4846e8d8b14a4293879a8d83130424d46b98d721ed425387a68d5b04f406d46a18d5a1a8235ec48909261ea235cc4a5095a1e9235ac3c50e311ac606b821a8d5b0eac1e287148d530eac32146a587f21752350c793075a1c8234ec74307561d3a34cc039006e11ba32ac15b0ca91a06125870c8cc3092c38c465b828e08c41474655838205d2325c3a10fe10b1e1d182c68c8b15643f045858a4e161200bc691002d190e33e86428c7719e431d46338ce218ca318c6990c6118be34a862e8c5b1a3431646258cea189230cc66d0c31183e332860e8c1b1a2430646098d0a1822303c6690c0d175634085d480ff198403f4033804600ca020c0230081010e0118042807b0204015803c80ff196c03f400f801e01fa006c00d00fd002e005807e802f1b2400b46438d6a005a31dc6b1002d18ce35480168c631b4400b462f8d9a005a316c6c5002d189635680168c331a9400b460f8d3a005a306c6c1002d182635e80168c0f1a8400b45d58d72005a03ac075002d01ce0398016807300e400b4037806e005a019c033002d01de03b8016806b00d400b404d8baa0132001c5d5000516de2ea85b68b2b17542ca45b18baa16c2035c60f00d5166e312859a8b0318942c0457f8c4a15fa2d6c6330b5917a632285e88b5719142d545b38c8616ca27dc63b09f51816325862e8bbb192c304459f8caa167a0abc65502ad171632a86068b7b17742de45a78c3218322d2c6190c0913ee31884fa8b3f18b427d41578b8a055a035c5a700d5166e2d2806a809b167c02645818b360132001c581000515fe2bf80028c73158431c4667811a199a45cc25711ad214e12b88d08ff3090c45c454b8ade152a2e5c3ab0b950b3601c87f883db02140f6414981060522058c01d016102ce00e80b2819700b406540c9805a0322159c0310599008601082b28bbf00842ef4361810e0d8201ec01b007902be00e80ae86d700e442942e780720b9a172c03905c90b8e01c82e286d3023c1b4432b811e0daa05ec025017902fe01280be8183009406041fd811a07f20fdc08d03f5054e0458152808300cc02040438066010a0a7c08b029d036e01a80da858300a416041ff811a07fa0a8c08b02a1063e01b818e858700a41614179804e05e20bbc02702ed05d601381748267022c09942a386560a8a40bc029102d23ae096841911d3017c14348e785c211ba315c4e5069213b2310c62b0c411926324851c91cb00fc08145cd8c76173230fc64b0c3d1926324863691c704ec12e45a18b4201aa0e2c1c503651676026860f0b39238629388df894a14d246ec3f90ef50cd6272833509d5236e40c85fe91b3099412d48d787aa149246ac03f01f1234e0ae825a91a300fc1ea8100919f14a4466c3f90a65192632586490a69232e1e6852491930d843f3c7e700d504ce099811d029d20de41b80e68caf1ba43588241043608640c086570f0a15b42a2854706aa04f403f4657848208640c2877f0cae231e23f87668caf090410c81850302086c35886e90f9615bc0fc829b0cae04d403f44b986ea1dea25bc4b9096d1fde29387f6918b061410c48c383160882204c64d0c2a102429b8115087923060f081b28bcf13bc27b851d0bce082a45fc42308820cfc1c548bd8522086245dc3a110d522e6067821a916f156c44c462f8c5e13ea45ac56b104122ce266854490df0ed41b7886e916315ac2a248af8866151a456c6cd00fd22ae22284470f59168632185a085470a8c18948a7858a229a454c2510535229e0618390914b153c2a348a38a4e129c29948a1895a0abc422c533108a0df22fbc63b0bed227e2b38546913b13142a6489b81460972407c567101d21e61d48878913309ac29b48978aca150a314c62b0c5122562c5837c908314dc42083e0912708bc28e48918ad2151a30bc6190c2d223e29384a50a65223630e849c8bb7004c08885da911706cc12d4887910e10f2432c8650e09222636c881390261be237ec4a50df9221e0bd8610910b149c37e4883887a14dc440c8190c2521fe13e825a8bfb034c2fe4639878a18e232ec08d0116197243ec3b910f7051c21e487986be10ea43bc0d30201168e2b4808d01160a6a163c51706da0b1c157838b0b460df232ec277053118e611a81470a3a10f432e863890eb)) (q (ReplayFast.packedGroup 6 0x240038005004a240c124896a8b730b142dc496b88e618ba489c90708361532460c8c104b5240e0028009000e016434284770c0d19f606c82208ceb09143178057848225e2012c0250012001c00286750cfa015c4c241dd8a8a151c09e81dc80af15b410d800500ae232c4cb467d80b21a140048005000e0094462860d12ba11c400b407f912201fc33cc13d043501fe4488569043215140f1807e8ceb19d433c869500b21a140028007001219f424786068cfb01643428009000e001449c84750c1919e633a805909161a1232cc3cb1225186632c8019040608042bb45b986ae0be202ac4cd0a99009600280070012261400380050012140c30c80590d0a262433c8671004a008c2dc866510da01541ea89030cfa19d407c82af019e13f4318826b080622ec2fb864d12d61a442b5899f889615122dcc007000a00242818619131219e433881ff0156051c10d80c301c616e4403899d932a266e27e8630932b100c4ca49978d5a151a4cac96f09f221324c4c5010012001400389858d1a18ba4bbc5070c611a3602c868508e61234346868892a30dd420e838e920703c410d405580aa0094011895883ff0024003800503fe18ec280862f00b21a144bb82230012001c00281ff0c761404317850f0c3208b4346486d87a2244a0ffc1ff0bfe001c002800913121a542818619120619c4112886c920707fc2ff822313121a542b6821b0186240c4a880d3132a19f2481c007000a002428186190c1e08ac436c9970cd107fe00380050012088c4c486950a0618640ff86330ada086c481860f045619a4436813d0a8d240e1118007001200140ff8633043215b44a8886d0a8a077600389031309015e4a8821b0ada015c29280f10a8a0a6c22581dc90db088c0038009000a07fc31982190ada06042a3854500ff0d5403f41ff900e001c00280090446140c30c80590d0a089411386690cca07fc29288b909fa0f4433a863110da19f24ccc40310d5265e0048005000e088c462860d0436030c4cb867d03fe145c2e3890683ff15ac0ff4997844608640c0821b000e001400485030c32034c06c860f00fe089c21889550c6526562e389070a2e1a2448185449273008c01389389313016434284730d12088c0048007000a23144bcc48d0c0d25de239860c8d4b0db41c8468d918a19a202cc009000e001428684ff0c3218bc4bc801700b21a341168669030a1a92346c009000e001427f862f12f2005c28586790d1a0eec1df83a50c4a1994321890d0d491a360038009000a13fc31785050c6225e400b85511312147431b88190d1901660048007000a13fc3178979002e0164352c4790c191a362858679080625da02cc2190446088406189890012001c00284ff0c5e14143188979002e1544285867900b2265433e836d074a263c4b386370c6a0b1440c817b08de241c267841b0d1a0c4c352888e93130024003800509fe18bc28985150d12190c4c4899584420364481899388de0e542a64989800a002400384ff0c5e145432185130d1224f40c6807f086603642a6897b88ca0e724bcc97b0012001c00284ff0c5e1414318855312f125ee0048007000a13fc317850d0c3208a4116863312f619a24bcc009000e001427f862f1312183428989930a3a18dc40c89790a1619e428286310052009c20185330942117a4bcc005000e002428289790c61264e28586790012001c00284ff13230edc31749898a1619e40048007000a13fc31785050c62143430c8029004e117c250868d0a4e26244c5867104521f7c3268833131e26364c68642931f0e94413498d898a11a40c685bb0fde01fa4c5c56f104126262a78820930f0864110824301b526160f1818e83ff15b40ff49838a6a260640c85d692ff149c29b497d8ade15124bdc24112b925e6293862c92ef223c31649758b0a18b2494c527125125ce1fe85290a6d25c61b783fd06fd059613381650415253e02a802500460f2c07dc0fb129e0e624b0c56109fa1a52481c4cf12c109a6134890292df09ac0558403077208342e785cd101619341bf84f5116d25b60f0826292d71564256853a92130ef448449698ae614923ebc7d70a69259e28e8873072117d622180e906be00f2184c5710be90a7e14f830892cb15a42a249118aa62442352c009000e00141f983eb0d4907760ee81fc92c70f3c1cc494d883a25324b0c4d100fd257e0c0821e88af206429988070c0a115c1be495d8046009c0fc81a688971334265807e88931124225857683ff015c01180270346069c0ed81fe92b7106c4484913804a008c4894959820603fc09a815092af0e840a3885110b3216421e49558ada151a4a9c59f0c8d0d361a683ee92a30094011814b019e03e24a7c13702a125362b188789093145c424494b80ba016c25e457b85920b2c2bd494984c6070c143494784ba070c131494587da0fc4096832d00c1250e225820109f5250622582010c0924fe11f8218927b10c449dc4cf0a9924e60c28249034524de006800f00690f1e1e383b10f2524d61b783e092670e944834931890a1cc2497c50109fe1df2496c36d0b1124ae018802d072124a62268604924f01342f84925855222ea491c8810a6524861e788fa923f220421f4119828a046421e4825845620923ebc7d704190dde1bb838a8c23030c48345c386da0e2a2cdc5c50c21) (q (ReplayFast.packedGroup 6 0x141427f850b0e121c14374808b0ab6100c11483b70942041c32688990b5a13bc27a81610a3a18dc403808906f9013e2de85fa804b0d3402886f5004a142c37440258dc20d0436c804f004a1c22027c3b70806168c31b8819009e014a044c2a908bd014e038806f00da166436e8553011a0224120863b034e09940b0853a809f100c038806f00da166436e85530b4618dc40c863502f6201c029804f06f614b420c83b7096a1b94047808d0112088c1178587034a1b54132818502060a3429b83cf09ea0b0c2bc837c8b47022c25083b7011e023404485a3044606940c286f908f2179a2d1c5530a3a144c42e43418dc2023c04683410e12022c25084930bcd12d62d184b510be1c142b5808f011a13b22f3c7010ade13b22d6c22904d6179c41845a38b461c021a0c3410dc1168e02886f50a0a1c2437e808a8a77179c29b44b580a21bd425084b50a75166602888748a77022c38443418ad21972045c0510dea1964374840309fe1434382808b0aa6041c32685a2820f014437a84ff0e0a0edc2a9807100de01b428686dd080617dc41988270a3a1bb42788513109a1be436a8341121a1b6424b86e481f302bc2d6810681171664111807100de01b436e86590dd2100c047808b01121c141db822f04521b5437081030a7619342fb81950c1e1b941e786ed06da218c45d80a5055203e445382f88a7708a437085530cb21ba4201853b04ca161a2ccc07100de01b436e808d01121664382822d0452144c36c88130dc11666038806f00da1b7432c85990daa089c4334599844601c4037806d0dba166408186e107a2089437686d90a2e203437c459984aa166232fc55b00311966028850b0de90dde1d58950851b145447c86ec83db05fc10c41d5851a0a3c0ea81ec80a30ddc02886f909fa19621bbc3770e02197c2b584550ccd197e02886f90cb311cc382437780a211c437c42c38dda0db4162806f00da01c437682e707160a941bb40518cb2197c3728455011e0224029805105860bfa32cc5010e0a19640c2848d0db1197e2458705101a123c36c465990061c0432c84850e0919664018701101a122436c463b811a022c317c24105250b0e17e82a1058506de0db81bd051d186611389948c1f0234044847f092e2222081c08b0112013c0818101013e03022eac247043517460ae82628b472214299459382220982270c92706c112de2f78360889712944224377883610741bb442b93020a32209c403111d0dde1f585d486b304441f7434d90ca1b821a0c08d0112061412381a482ef09ac3eb411f86c2110208ec11d023e1f8a08ec50d00b608e410b821904b609740ae811d02ee065c149433984f209ec01342b1874e2142086c42b021a0fb214ec339025a009a00fc01f087610f41ac8115037109a62b4826789a21512108c1f909d907fe1a683ec83d31b54006800f0016183a095c145080a10f205ec12b0179077614e8376800b00144a24169800a24da0a1c005120101d6002807480e700140394035800a00d203bc00500ed00de00280368073001401c407f800a1a62030c005096d015e0028412804f001403040258482168a00cc26b0a7500261c88341071d001e0028037006a0882002c0190a9e00240038005004a015c317855d10421a42012c027004a0e2400c854f0012001c00280570c5e15742b0868d0d2218cc121824111221ab42a28221099a063a02cc54f0a89015e27e80278032002400380050c62009c2ad8670804f001400380090c6200642a785530aae1a54348824512ba08640ee821a804b00642a78009000e001432180270d22015c31885530ab61a543198245004a267a02bc01900ae25843384057800a00240038643004e1a44448843308962592013c0190012001c002855d0aae158c34a86310c66091403f402581b2086a00cc0190012001c00280251322009400c8009000e00141dc83a10cca190c125886c804b00640048007000a18ec0048007000a140431786a9078a199432c80d30486253a00cc0050012001c02c8685004a006433282470c0e092c246862e8047159c2a240198012001c0028025003219b411f862f00b21a1411d8978803300140048007003218ec0138022805304e406d402792ee01643428009000e001413580270c9a25d2013c9030d1207fc0048007000a20cc01386910a0218bc413898c804f240c34480590d0a00240038005090a1a5449c84890c0d008e0048007000a009431982450c5e016402b86848033016434280250012001c00280190cea18ca00cc0ab00b21a140ff8009000e001400c826702d220e42eb86370046181c0f4865a80330a2c05580590d0a081406e802503fe00240038005003206440b38259004e17ec2e8821104d6266a013c1ff00320a2c012820501ba064412c8009000a001c4ce401992061a2401281ff0012001c0028669049218bc01186370c7e20d400c40238012001c0028025049218bc4818689030a07fc02c8685131e121424586430d22189416c8800803319a405580590d0a197c00c88071072050c13482b1100e061402c86850052008c0048007000a009c1c0836d0916190c242862505b2068417c869109c211b2158c2b1055e15f42c9803d10a9050e05580590d0a197c00c84f907020ac415782ad0c3216441c2803d028603a20b4c26702d20842481c0590d0a) (ReplayFast.packedGroup 6 0x140428187410246106c27e87510a4e12d2091c50309fa1d4428084030e8103f631980fd06aa12fc28184fd0ea214043a084ff0e8e100c2ab85a31146134432786dd0c4204ec3fb81a904c503f628184fd0ea2155c27f87470a021d0420188a30ca2185c32685f7090e1cfc26a85e70e8603f449281228bcf0f342f346338b46016427f85030e8e13f43a885010e82119c201848711461cfc328883d0c2e03f20e5c1cb04b5183e1228218824714042818741074213f43a8840306da13fc3a388690e9a048c2a3851f05ee1cfc157834d0e9503f628184ff0e8e14043a084fd0ea2100c3a1880b11760abc39f83a106da0dfc2d282c50c1e03f2318c8690e9903f621e838d01fa037c1ea870c8c1f140c280874107420b142d2836d0836183c1c881e70a42151a307c06d0a8e15342908465043103f6052843d071a04fc06f80c30e1a1a0407e41238a0613f43a8874d0aae14043a0840309fe1d1c256835702461d1446788810b9d179e3ee83168b9f0e8420e843a8b4713fc281874708e21d222c3c36d12a614ca18bc3170a990cce02d8418862f13f41cb83990a8e0c5c19982a5069615b428180d90b320784189805d00be0a1c12d4317811e0e5c27f83170d72161a18bc39706960a9418b4599804a002c0b445878a06023c2a7856d0666140446e85a30c9a17dc2cc88fb0b0d1666281808f0a9e15b4199850111ba168c32685990efe16b623887828b4714cc294874500321d622ccc8fb0bee023c2b685030b3211c43a4875d0c321c6a2ccc74d0ec2186438f458789fe140c3a3875b0e3218644974333804a0e642b6850109fe13f4281858702460fc41f58139014623ac2cc82ff05aa0b4419981688b3313fc2cc87a30f4e11ec3b645998b321ebc23a87728b3311c4243876e811f13fc27e87ab0f66023c2b584710f790d0e1968312866700cc194c1b104b5048e19483f107d6048c199841886530d0c194832a8b0f205c1f883eb02460cdc20c457b8772051c42c884c8897060410c41538156089c3ec415182a2054c092803f01fd023e22585450a8e0d5426684fd02ce04ec09e808f043614ee124826302ba063a291c13d0af1112e2a2854706aa134c0f1808e84630b541cb4167804a0034007800b0c61023e27e87b309fe1eac10c824908ee1cea036c4ff00da023c0b3844b06aa08c42a2444b80da023c0b384ff0a8e08c62b5866f0f21059e21885470a9a147c1a98396811f01b427984f10a0213fc27e8503011e112c2b685210a76153410c85230f561e543c387510eca10a427a88f90f42060439183f50e7608c40b388088a47140c27f808f00da112c2b6856b0a42086429d854d0a9e086c09e805103021ae4291874d08e21d1a291c4ff0a4623e42bd876108e21d6a2bdc4f30a02161c2bd872a8b0f13fc23b892f04d613cc27787df0c9a173423b88250e3115ee107870a8a47148c3c5453b8896147c290856d09e6140427e85030a8214ec10c857983c6014229dc53b0af21e5229dc53b0af303641cc453b8ef21d0c3ab821b019e083c38a444b89fe15142a3844b0f1615e40f18051027a14ec10d4051804a01422bcc44b09fe1e2c10c853b8492148e23b872c8897151c22584f5804a10cc3f0800d0016001a225c547085215140f081e304c6096c09086cd01460882047c06d09de140427f84fd0efe1e343d9808f0896151c20d84330852100c0458799099a078435c87af0aae14cc32384b58b8a24d408282628897023c27e87b309e6112a047c4fd0f6601b43c685010efe140c3a484f30a8a15b4290875d041e23e438d406d89fe145c04787a300da15142a6856b0a421ebc10c821b027a022c0c084890e6501b628b85010efe140c3a4808f00da13cc2258547096a1ebc266808b027a086c12582450e36083c3ae44b589e6145c036808f089613fc3d185010efe140c3a484ad0a2e13c427784870806155c3b785330c9a17dc426871b07aa092c292444b8a021dfc28187490ada14843ae82190436083c0f1871b019e022a161c37b05850e062aa85ac869b149c22543458a2a259a1a0c0310af50b0e1dc891a8293020c0a4428d8d0e23fa107c22712dd0596112816482870e9443141078a2a24ca081c24112bd023e27f85170f4614043bf806d09e213bc047835306aa0d2426587ad0a8e1ebc2a7851f08060e84450844b0ede0aa417b408f8a2e140c3a484ff0f4614043bf806d09e213bc2a2854d0a9e15b42b5851f06a20d1c3ae87af08060e8432288a10c9a1dbc2fb892505ed023617d834505fd022e012800d0016003c3064071804a0034005800f0c6501b628b807100da13f43d984fd09fe1eac10d8219118a06340c5873b0116131424487bc811700942a6813d08ce0d440a140898c7a01fa036c51500d900a6051802880e31454038806d80da1efa037c25d044204e444d80da80db01b428a85050a2e1ec4044856700dd0226410806f8d7a1eea036c0250a2a145c3d8806d08d611a4166806f044214fc09c825c80ff0094005800f001a01fa038c0250a2e13c427f850109fa08fc29082490a46092c3d587870f661d4439d872300820e9c10780ab0b9e123c405877707020aa417d806f804a151c2a282cd08ca04f4110406d8e7206143d840538496091c39685150e7101460068142804b01c4036806f00a21bd42cc86dd004a)))) (q (q (ReplayFast.packedGroup 6 0x1c041e487af01c712443b740738a26014c01d877f0a0e01ca054c1470ac20f1411784f30c9a194432985cd0c2e1634106820b064611040da828f0152167426d85c903a901ce14580530a2614543c6803b0efe01cc38d80cb002601643a4851909de1ecc2a9826b01aa106c2148799078a051c40040d5873a15342a380d90e0215d2065c5130076014c3bf85150f1a0b443b7850b0123122c3d1407381a623f4123895f0d11014e3218515030a200c3c8805308d6210c16680d500e60b4c248876880a7061411080110076190c0c888c500a61ab428a885b0ef2141c0c288030a32191201dc51500b200ec3a185130e9206143fe873f100612443a6403b8076088c462803b045e08a428985150f1a1d7448c871a8077144c28a84f302ee1e3404880c301a6036406b871b077e00ec06587b3041e1d7438487af0aa202ac1df851309e2100c1bf85f70c9a223c3d6403b815613cc27884310852022c3cc818107ea0dfc40485fb02c216f40a980e50eba00ec12081f1033d032e44f85050f89024628a851302ee1e3404880cb002615ec07180bf08661f62071c2e308621be2065c51302ee024428a878d06f614640658433073219a41ec40cb8a2605dc06585150a2605dc3c680e30207060411040e3801e0b6c36c40918a2605dc0818091019718340bf82208123145428981770f1a15ec16a85150a2605dc3c68433025e02440c884f309e219a4358871b04820efc3ae8561028e083c3d9889f0f5e032c1f983f5021a1e62065c0ab109a17ec40385bd0c26038c2fa80cb0b66164216ac00b05aa1f622bdc1810c61040e28a85130f1a13c4168839b073a1b6440283cf0836040c3cc871b0eba0fd42b0857a82ef0614110851510261ff40c28675108613442cd84c50f221e3c40b813d019e1c5405586730eae05dc3ca85470a2a13cc41285050f1505de27984ef094a05da412c20f0f2a159c242879081ab03541104675899e19d23fec1850ff9205e2a7855d10421e42409c1850a2a190c3b4880309221e42406c3510a991f76067821e8c871f740c2867d0c8613442378221072a150a405c2df00711fde06c86e08fbb061413c47d9817e10c400542798cfa088431886e104f200d2374c63f0c2e110213cc2df08dd02fe06b839c80b3016405f80d9102a10cc28c82790c8a036410d823b044210cc2a686e90faf10cc06c897a84f3016405f843301b2086c11d822100f21534262818f042a234a05fc515017e14243ca40bf80b21454289878d0dea09e43eb8757102a08e406a8135043209c405f41fd898a15bc2a440bf852e0a4c2b781fd00b6071c10b850f017d1f5e28a80590a261e3437a872d04f21c5428c84ef0aaa1f5c2a6841b027610bc3508789028e0fe421e8613103220bc29b47d78a2a144c3c684c50fb91bd611d88c48c87062c00684cf11cd166e007800b001a190a13ec56100e101662cd8513044209f43ec818d00a2133c02c427d8b36086c11d8221102a09e428985150dea106c3eb871b0f1a1d74218842900a21e640ef8147078a144c13e825a8faf063402884cf08621cb42a287d70ace1f7624987908faf14643eb85748deb166c10d823b0442205437a818d127601423ebc4970b7602243b446f58a321ba42a3854d0aea132c2bc46e98a9a078c0c7815d10fd166e13c85130a321ba406b86f50e360f143ec87dd0eba051c3fb841b08521e6413e825d020a166c1fc87d68b3713c4277843d0b360f8213ec4ef04ca09f43d9880187f2220a3fbc5470a9a1c043f0c5090ae91f7611c87e304e20864099825b11a60a4c0ef81bf03651f662a987d78a121eca384c56f0e021522141c283029d1c1624987328e03133426581688dfb15e42a646f986a6153237ac6e90dc2264c37480d7031a24f40b446ed8b7a194a374c5130a2a1e3437086e90ed211a40c680888dd3122c286878a8dcb063410c46e1899e13442cc46d98d120e7213cc5130a2a08f410c821b11f2033c066878d031a062c02884cf0a9a10b436c827904f6044c43846d984b60974089805b036507f60ed81fc8dab22cc2a284cb0b311b361df88928d330ff41f1428185060a04013469584960924020427584ea09cc01346918432153411082470d59111e2238585094e2232346c5450a8e07841aa800a853b0a7439884810f450a76239848d0e650096012829c800b00940024169804a05a2006c0250019002e012800a801f00940074689804a1f82030c02500c1015e0128056859b00941664041804a0102021c0250085009e01280268d0b141427f87be8d0303f43a7850d0f5119d616b846c8ce3091c43b4411804a104420680268cdb0dd420e88488cd3091c47c4667804a003c48b4665804a10b421788ac8673009419c411988760464270465d8806228a17bc02505f20bdc1ea80408cb315142bc82208c8b15d42a3463d8aa6155c3dd463b8aa215543b0463384b607842a6463181ae08822a1c4d10a9912d6265854281fb140c07e874a82470db41d188a081fb140c318812301fa1d342b584fd0ea213fc3a384a70a4e18cc1aa84cd0dba04dc2178745096a233c29c855b04ca1cf41228296896b140c318835501fa1d3426686dd085e1d1425f84fd0ea213fc3a384a7088e149c32786470c4212d40d4849c8c67140c07e88b10e9918c628180fd0c61168e0c68468896b) (ReplayFast.packedGroup 6 0xec0b246cd80761b32449c36f015119b61d4866c904f00ec488451d8076224a202c03b0a390f1e2b08826863b14641e3429f863a0a7a012c1cf004902b605684050285239e0418085051d238e21288df828210f2315c54d0436133426585fa89db13b431583688907237c241847b0e6d237e3b9847d0e51165e1bc85969163095c29248ad89061cc2455c47b0ecd1826005860890ff223443f45878806161a453c323120a1e4a44ec23d01b5223603d807909a51b0622686c083ef07dc1494889865a0fc2442c56f1165220e36a86588c130034007860890ff10bc2a448778eba08a43a4487587561e32438c10904b921b60d6825a90d7021c041844290ab043c4a3885490cf0f14369486591ee0edc373485f819a00d242ec22d046e1c3242cc27504b9215620883ec90a30c4c1ac484782120a1a422c8db116d210612d825d036604441f482a700e920c621684b483cb098c0f2810f00190c3e1f683eb02120c3c01347db82221fb44a3825d07e21044096832d083100164a3800504b9199e3ed80768397002c3334175839605d2188c311001d0cce02f8332902f0edc40b482f8ec609ac3a741d183a2063a413c55d0ec107460ef81d0904b0f944a384108c5f07e4317481787821d9a1ddc3bb0ee107460ed81d087771e043d6878f0776204e1b688489013155c00b48018ad622ca194c329001913a6266856f09d11fde08782628fb30d441aa846e8f8b149c252888d11bd1f0e36487828e13149c3ae87af0e0309ac46f46fd8eb6129c3af44f189e613c22e0c5c10ed20ed43bc46f98d121dfa31ec63d0f291b2620187bc8d13100c3d945fb819e1662076c21901da08821e3c5fb078e0ecc3b4467b80a2166410f43bf814600d21d3c3bf0f261e141d38720877f0efc3bc83b30e2519d60c382208cc7154c0b3464390e6241a31ec4030ef1136e26d8730813f027c01a463b82d2144e0c082190442091c28946318f2a1ecc42487768bf71c541d7871082d3002c0b48051044117d639083b90f0913a60fa84e88ba7174c3df85610ec9174e2a9855b0ec516fe3b4878d08f61e422dec74d111e1d2a1dfc3bf074a1c522cdc7bb0ac61d8a2afc55f0c761eec2ac87628abf1d943df855f0f7916461d587948af71dd43d8847b0f75006e00d86628a2b1d4c3ae847b0ec1144e05180da89e7155c2ad876089e31ef42b1876485471f0413c87850f7e1e4c1b682a287771dc41dd878089df1d6c135874689b707ac3ad44a38d721eac3dc84a30f7904963e4877507521e4a060c0ff02020494060432380760c8c3c943c98f060db43c8433d8f0211343bf43238076145c3d842e188061df216dc8ab0f4a11343d142a38f761edc151878485ab1f0c3d442cd859a0e841d68712859b1de41dc87148547100c1a642898e9e1d34248873e84f318f43de855d0f7d09363ef853308061d52118c13904c507fe01d83b7108d05ce0b9824d042d064e0ff82a307dd05be435837d06de1e220b2c375083a0eac1c5411982de085a065c39707320b84068859880b3174c144403b8a2a13cc27884ef00b200ec06581930e8619ec375872d045a205c11884d5098a09e420d897d0eae15142b3879504d60b343c5846908ce06341a8859b085e1e241fc88990c9a191c32885cd0b8a185c0b2820d07ba0b5421d849706360cf408c42d58a320b4628587c0859b14540c9803b091a1cb213cc0cb113a08c60c985150f2200ec249872c838704ec13188e3033f070c0d941938196058605f80d5886203542a084f5021b06341108279072a1b2206ac545017e10c426884f4817f035405f854d08ca18c206ac54d0a861fdc461880b0db200dc11040cb8a2605843d780cb0f66043406a85150f1a00ec02c85190a9a151c26684cb0ade100c045877f01b223f40bbc2590435032e28980d501950586289803b0e09043606a851300761ccc0bb810d0eba124c0af87ae821b144c06a81610a2a1e3402c874900761ccc11684f309de09ac44c864d0ca617342c6820b0326196c086871a82ef144c06a87b3019700ec399889f0a26032a0b0c5530ac21ecc448875c82bf15bc2a341538b7e0e12086c733092e24843b740d580b2144c3a4803b0e6614543c684f109de106c21984310852022c3cc80d50f66154c1fc810d0c26054c38d80d312321d7444c86470b8a0f84082805380a6098a0a9c3c5087a10ec0a3835709261d743d784cd0ade07d4275410d89e213bc40c85dd1081035628985150f1a10c4219808b00761ccc01180cb89261eba054c3f5109901ce0698243043d014e0ef822080471334011403b80b2144c28a81910076014c3a4878d0d0e1bdc3bf8073083610cc218842901161e640c086690ce61c6c3ae80cb0ac213bc13583f9015214da039c0730a2a144c01d80530efe1e3402c874911fa1c6c11780d50ede0f24072839901b2035c04586fd0c1a19cc3ae85070f6615342aa826b0a2613cc27784cd0f5a1ebc46f864d0b9a082c0b0815e81ab01cc28a851300a61e3417480d500f60364171839c81ab144c029803b0efe0ba4039810d05c6022c0c086730a0e014c28985150f1a02fc28c80d4821b144c029854d099612443d740e5879208c2065c5070f6501ce28980530a2a1e34039875d01961a240c086728197144c02985150f1a00ec3bf80cb00260e742a6839701b2)) (q (ReplayFast.packedGroup 6 0x5da050c189014202f412e41898a0e02ec0c4894904b90626312805507d20624280842907ce1ea43d884770a261ce21f3c429085e10b431d829c83130f9c401818900e912f62468736881f12b43a6434b8f4e1c6439884db0cb61d6a152c34b054a0d0a206c88d0a990c3e187825a864b07842a24321864a0c8421d43e785a60a9a18bc74d090a1d1a139c871062d07be2ba8544839f0444427888904b9064e11e821a80ef11e423f877280ab01dc28088550af6064c02a84150821015603b850110aa15ec0c983ed021e01540e581af8996153203bc50110aa064c0f78411081a073c0af840f0fb609cc2a6825b10b218cc26981af07ce0d4c03b82bb0f8d073e0f78411039e064c20ac54d128e0c4626684cb021e05a20e7c50103de103c0e741ef8a1607bc0c983ed021e2154188854c87df11cc23f876c8623132c3f241ef90aa07bc0c983eb07da1fb408783110c1a00341a7854c84bf15e40f088bd04b507be2858501032607bc2a5859a83df07bc0c9805483df140428381cf8aea151c0c9c42d03261894280842f039e07bc0e541cf8c4a21540c981ef085e10b40e741ef885a133412f419390aa14040c9850b0f521dd423a87b083271894217842d10aa064c2b788b3039f022c23f88f68327073c0c9850b10aa10a4217842d0c7610520e7c50b0852143c31288550a0e10b4172842f110605a42a0832906d20fbc02d81ef039d0ca602f833306510fbe2168027097a042427383ef0626098c0ec883e865310b4217832910811f96266860908e6022a0e7c4e7039e1f92455c64d112f20cc20246258a16225a306c0170c4a11ec30648978a02166e42a87c6878f0f1c2cd48898522077c10c487f8ade099a434c18308d1215643485430a9a133c42a8168908f0da427343e58f6e1ea425387be84bf104420683e5035a07bc1b4884704bd21a6217887e8cf713143fa444b885a10bc225867a907f10b4217800e8067002c00780328d1b10b441f45938ada002201bc037085e043c00489550aca08fc12e82630b26057449f423f821e1fda096c4c500fd00de0018869111200dc0098111025a213c12e842d0d1a05a42b286e5047e1ffa444c8c303161b842344037800600dc43fc42d02d213442d14869800615b44aa826710a310b40b44687801a1344343430d89a201d41698466825b000c2a1801102221fb400583f1099e0c3444b812c806f000c01b82dd0a86003a16ec4cf05ba119a423c02509cd1ffe19988eb10a11fde03c835c8e131ffc00646fb86a20d5423346f98f220f241c5468b87d20a9a1aec35d04c514ee29d87aa8bb704442ed87ec8b2723ac1f6433380ba23a2096c333083206cc09685928bb722242ed4037806e00e423545b5801e00342da468788d206240ae87f700fd1a0e12488c48cc311ac2bc846683cb092422541c983ca096c13181c9108d192e0e7825a8c1f113424e45d98e921c243d64437886e073a28fc667057201da20ac4150eda22b43d141fb8052098a0dfc1fb037e072412d41cd839a05e218bc86d004d0c3e3f681b1035a0c3c03a4003800610a44348429062e147c2a3412783ea049a0dcc68b0d861bec0dc45d78d061aec37981b88b6b00e401a839c83e707cc2d6c181034916a6253874a8aff15fc3b383b90e2115fe1da83c30e250cae17e82fb06620caa241c4830f5e1ccc24a876e86870fc41a183ec8a771ef4244873a8977092446541cf839e0a1a0a7c24b11f1049e14d8295024e053a001c003097615cc4008831001205a225dc0030ada21fc2a38545085a15e4307443780ba016c25d40038a06000a203c77f11561e0a1c8c4c10f710d764a381b285c3149c3da400389fe000a156c26b0ac60a3c2eb85d9103218a400c843709b9098640c8018849b158c1ae84070876220400c4009885e151a001c4fd1222000c3a3874908e21d32001c08f122214ec00482610d720cec27883db000609343d1878b05c21e9c3d2864f06da0e841a686210f4e1e9435c847b0247177c3604003885a13c41ed82ad0006048a156c9170eb9000e036836d0676100c1d088b70c9a193c32885f7032a250c31086170d3218642d483731256238c15682af000615fc2f285eb0b6a0a7c2d682b301920e422d6c44508e2153425f87b50d72126a004c9110012098629387ad0f4a11c43da40098a7601b4004878b0eb60b841d088b70c9a17dc0ca86190cc2086c10c80c304c2078c489400992220024091c78d014f11c43c840098a7601b448884f106da16b434386bf0eba1be43d783a104d622dc09184ad0c96193432880a7015617dc0ca89430c2e1a6447182ad000615fc2f285b501920e4400482b28b5b14ec48885ad122f11c43b045ad880622dc32685f70c3211c438f847704961cdc10c821b0302098229dc9110efe16b43be42618b3210bc130432d843614ec110426180f2043c1f683f1065a23ac1998261062600540d94911900215ac4188869085e05a2485c56f02be22cc332490584aa0f544b44903848a19ea47bc00b001e003431247018ab21c0234cc3a1133109ee1b78698823b09ec08e401f91ee007a380c5270e01144e03c8512821b134408641c380f2070a27ac43109e9192601d8648907700ec41d49018076242a223c527088d1a6629486988b9f0fd42e74639807618e247fc23d11f1204e1d1881282cb) (q (ReplayFast.packedGroup 6 0x13342ba40e18ea6121c3ad4025803e151c29f8024814b1efc3db85270f0a1c0c36583890f7602941518413094a108c212864f0b0618842f5829f0d81015e3d787b308261eb2025c219113a0882012c30f10da015a00fc01f085e214200fc033003e0094001856d04cd009600f8429083600cc1ed80250646012c3d88183121602963db87bf0a4e1e143c987c10f760a8c252841308f6193432781950c42170c36084710596177a025c03308521f0400f841b00961e3c09f8023099a15bc0fa8795066a13942758527094203841ab8223014a101209fc429009600943c684790f21012e00f88850095038613a8294814b18dc31f88190c2e14d422082650531012e2148025064600cc3e0801f0516074c20d816305d205dc0c4813f0dfe1b1c3da87c30f7a1ebc3e384810e6e02942ff86130c6e041c2e1843d0876263c165813101c2160c0a485f100960d82052c36d100e2064494886312fe0294132820902e61f3a09fc13f08f21eb209fc47909261ecc34487330826193432885f7032a20cc30b8863020e263c21e80a501be030c111813f11aa1c6a0c4c01f030715a413b832504b505de01987ca82c700940718773023f11fc3d740e388f2038a012c429003e21fc26880250f261e44249846903061cb2012c01f04d2099c43f842f085a106c012811f0f6e1eec3df84a50a4e100c29986510c2e21e43ba8687039e0c3208fc025023e263c11186e4823f0094019842908361f04268803b0c6a05ec2e182c512390096019801f10fe1e143c1865709261caa00fc1771002007c174842903920c8c0bb80330f8213540e9841b0046009436587030f6e1e4c3b187b10f0a1efc226840306da149c08f874f0a1a1ea432e864d0ca217dc0ca861711e6170c21d88e30596232208fc4030f621e4c38186cb0d260c8c44c864d0ca206544538617023e170a012c03302ee008c0e484290f8200943c6878f0eae18f43ca852700ea1d0c286814188e61e2a03ac22911562262012c177003e10a40e484cd00ea009428681f3053902c63d984730f5501d60198177004610a40e483230f82135420d80b100ea00e44c78223089501d6019841b02ee135421487c103920c8c01180b106da007c17481d30c6e18d431f880702f6185c2e181071256219403a84030d3210ec21e8321067e0d8409887e680eb0724214832302ee008c019841b09aa1f04058863502f6170c08380c3058a007c3d984730f5610b433a8189044201d40ef82b90d16098a08fc2c90596080c10083410aee238c0a085ed0802047a058c6770dce1abc3c0833d0eaa1dfc3a0878704d608a42e585270c9218dc31a8641106612ac254883902f6163420485810b3a0e142d785c90162167c1c5820304020b242bb40b189f20de42cb820b041a058c058814703a9007e019824d0a12072421487c103a6106c0f482730d261b2c3db87930ec61ec43ba87bf0806204c29385ff032a206430a853711c609b400f4273849a072428683ef01221dba0f4c033039207a2126c1c902ee10a420d803303d2008c12687b70f261ec43ba87bf105e204c20188db12fd09360bb8429039210b41398189006605dc21487c1099a09340f98038849b05dc0198023083610a40e481e90f8218dc31a817b049a0eea139c78d08fe1da2126c819100e10a421682e508360db4318852708061a6429b82a90652099413941f383021a420f4c785118e1dfa0e4c177099a168a012c4cd0222213c12e81d906720d9c2738025065e0d620c4c0130066044401187ff04b905de019803702ed061e244875a82ef05dc0c3850d0f8d061e0bb84d10fc215120bbc03308521f0420d817705d2061c19181890d261b2c3db87bb0e9e1e4c3b187b10f0a0db422684710392129420187010a4e161c126834d0c9a080c100819503ba23d20e4c6850f8d06262148187064600cc3e0841b0f8e06243c187910f6a1d843a687af0b9618dc31a863f02f6185c2e181c90d1e1bfc019878303a6080c100834111c6141436441c9885200cc1e489290a0a1ef20c4c429030e1f1c3e784790f1a1d742e586371032176428287b2830f13442a285750a0a061c3dd86bd09a221a439c4187807613440bb803308521f04217842d08360c5c343830d109e077c23682c5030e1e443b086f910e6172a0c3c03b090a1df43c5875b125a172a0bbc42f085a10a420d803302ee13442bc83230f820a24203857b0a2a08a411085bf080a030c32141778a8a168c2ba80bd8a0a1f1a045c0e70da5014e331890a806700cc45286250a0e140401985d30a9e10b4217890b1166198a019c053082200cc20a862480a700cc1f686250622014a02ac2a507e1014e019854c8073234420240338a1e2094216842f0066002c00986250a0e0154088835904ba0c4c1b3832f09d20cca019c50f085e10b431280550a0200cc15f80390cca1824239812d011500e631284cd12fa00cc02a82b700ea1894266842d0a0e06c40c381c8806710bc21684290836189428380550a02014c332883f02ce003431686a90066142c3044033801a00cc01c85270dba129c246860705f60be41e9835703d21474117863f0c92185c132826b088201c409f862e80a7142c02940a1848e00fc0f94053904a1894266897d00aa02841c3842907a61ab4029842900aa02841c383d30d5a10bc21685010c76) (ReplayFast.packedGroup 6 0x10743ca406980d2065a107c759041e1c5a15ac0690e3d0aae054877e854b1d940a38722832f13c40cb8760853f100c426429386da0e942c4898e85170e941b68895131d046e20e8292822b045408d8166840712fc126406989fa0a643b0828b0a02000c3ce87830f7a0ff414f806909e2080a14fc2e10f7901a6034829984aa15b410c85470a8a1fe41aa857880d30f54145829904ae13fc28087a7000601a43ce429989fe1e9c39b828b08ee1eba149c0050f390a06125821a840713fc10185030bee0a043a6428b849608640c6821b019e1b842cc8289901a119a140c64d1131073612583d111f61f4c358880b072a230a034c5010f061a0c0b580690f2105e60e6817900be13b213fc2df08cd09f600284fd04ef1b1413b87b88147151c2a28355111a134c32c81e104b6098c13f80a3022504b62bf884d06fa04b438c427b886212d213bc52b0f4109d63aa884d0e1d045e3de87650e46045c3bb42738f021c743cd88930e9502a638d879901521d22138c77f0c1e1e02136c5470496086c09e86d484cf243c3a3425f82d2012c26687f4849b15b42a2412780f2049a11fc735094e1cc210bc057043504b6096871281c3038417c420b800a23c20a8c355009502ce1a8813d02d1024e07380e9012602ca060c3d5007e0304429801302a201ec173832a84130dbc3ce876b090e1e5a101c77310de1e9a0f3c615032a079c4a841178ac60d7c08b41f7863a1e4c39083b10ee9034606885f483e721cc20241e984aa0f4429241d58f0a0ff43cf41d38992131c0b441cf8e32072e244870a83831e5c244872e832f1e743c8874d0e3e1ef41d6841d028e0fe4294835b1131060e002875882d700fc47d80d30ce204dc0a84167875610f20b1c3b30809053636986d70e0622e4371412d855e1c42091c6d1065504662ab84ad119d045e0a383c30885027e1f1831f0a6501462cc805110450096012898e812b0f3416c83970df6198409e839a80e30c14261849a809b00143cd4021800a1bba000c819100e14a41b789730a660df40de8117064e0e142c0804d0b5e17843118095000202bc1048071013e1812000c001012e115c0104095900e0dbc1be83270a52177415782ab096601c40578097012a181424c827a80e3201c1be832706e601c42bb410f91461e6a078c00501d503be3ca83f90f1103360028017819a005c3bc40eb8f2e1e84071c4a70f35033600b84b881731c5443d8756809f013c07440b591ba1e841fa8786813f112422884b280e3250410084b308a61812034c7af07ea10741d082570a061d3427e821b0f7a030c29483750a2e111416389070ee617fc45c8807103218142a78971041214da02bc13d0095014e15c82f8801f003c40a404b800a10d201ac14d11c900964398106802f0dbc1b68788801f033c0128251007e00d400b804b0b320b3c066800e8097094401f8052806b0094128803f016a02e4075804b013e00d417d82cf0b32014e0f885ac809700540074035813e0ad414081f7004d00ce3ce89510f21009607883cf01de0944138821704ba0a4c44d8139032e012a005c41d0015005e128803f11ca0bf417d814d06620a0408c8026801f00d4006c16b02fe068a005c3a50c6e18d431f880702f6185c45d816508760aa42dc40098c3a183a002c0050a9e00cc00b800900061a34012800b085e164c33d84f08017002c007800d025a20240b340258a9e099a004c017000a153c13c85d3001222cc4188052803f052c4544017800a153c0198009003e000c3468267025a002c007800d002e158c4818070803f00142a78009003e224421680250046166432c4025800a007c448842d0a9e1514012818309a5007e002854f00120f1c41888b3003d0096217842d000a09a441f81cb001600342ae812d002d007e13e81ca800b00cc01b803300ae1e140028025003e0f6c2a682c30a8e12fc08787bf08061edc29380690676132c26783530f7615d43d888050826129422680d30c9a193c39085f70c4212740d4825b04e21d3c05580e30705043e2a3854d024615340e581c102131f5c33e40bd821e0d0a02bc033017a01a4002801f0a9a1f6c49e84cb069e0d4c1f583f1100a0e5c1f9810901a60e7c20c83d906320cdc17487c708aa143433381550f96015c363868f0e3e1d3405586cd045e20ec31b890106e2201c0b1405780ae101423c822310ba07b4399405780661f2c31b881908f2015a0b1c8f50705048e1a7853d07d50386154838281a30f141db8712814b03444b1407781c21d82034c005004a007c2ed85b5021e08fc00a8342800b01dc00280bd00660f6c0b183230f62242c3df87b70f261e143dd82a3014a104c034864f0c42038e238812280ef00140b1801f0a8e15bc2a6888d017a1f6c4c3802509a61f1c071847900ee120428f817f0e6d072623c87bc81c71ebc071851f02fe1c120b1c005004a007c2a3854d099e05a4087816306ba062c45e41238a4e11ec2528122800b02f4012801f0a9a151c2ba84cb0009058e087825c817b007c0b181c90fe602f20e4c01f004a07062a6889f09a506260e081b282ef033c0c94173806200b435286b282c7007c012854d099e00160b4810f0009052624884930e5104fe09f87bb097a1e9a09fc6bd12621ce2012c033006e01e403e801f004a151c12f854c804b009400f85470a9a))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc08b4123897e048c3f48182824712fc0db824d024506de0df84ff08e206f2091c7ad03f606fc25f823904ae07f40db83d5007e07942a6821b0166048a0fec1bf090e07f211cc733037e12240fec4ff037907ee0df84c10e3600143cc85570a0603f40df827d07f207f4447864d0ca2194c2fb86170b1a224c0fd85010ea907ee11381fa83fb1d2c3af8899044e194432986170b1a07ee25f826b028e0a3c26c854d03eb106c21f41bf897e09f415a80050f3a1fa43de83f90a061d3412684f30ec2226432685f70c3214043c141bd8f461e9426087a6836f1dbc260877083071ecc1c887bc82ef15444704167883a060a01bc501006d03c61e2803b083a254406f816681cb1e7415a88930e99031e3b887730ab22382052c1fb0cb102461aa8056801b14b400683e503ea14b400681fd07c900a61ba8427018e0e3a006c029001a0a72000c3fd00010036048830d0d7200341e283b707560bac1878299014213d407280a502d10036296800501d60fe413b81bd0dfa1554048830d0d7201d417280f105d606dc127803f014200340bb816904360d9442f82cf05f906de0de86fd0a5a001407583f904ee155403a82e501e20bac1278091061a1ae401d823f0b1e13541e983cf036e0c3c14c841b08e61aec379821b0002030c2ff810681e314b400280eb07f206f437e8639084203c20dbc1bd0dfa14b400280eb07f209dc2aa807505ca1ae4127862a81e314b400280eb07f203c40de86fd0aaa02442c781bf0d72135411a81470c72101420f863f0c820bec30b858d00ca110c0db84e081e306f437e85550a5a001413b826f01d60ffc29b864d106603c4202839f047e11cc048830d00520a7428c86b505aa0516123816a81e308fc239852d005206f437e8555000a09dc13780eb07fe14dc14e86510c2e08d428d82eb028a10f433486f0812314b4174802901e202441f24211885614da0fec50305ca14b400280eb04fa06f437e83f9116e19342fb86190a020c3a078c0f10532053c28182e50a5a0014075827d037a1bf41758501061e02ac1fe83bd12e217dc32688b681e30ea413682eb037a1bf411f852d0ab6051c16f80f083eb09b417541bd8a5a04541f280290d7215cc12688010a8e132c0a9c23904be015c09d832c826302dc07f409b883a0fe404d41158d72057c296800501d60fe413b86b90ade07f4250811506ae0d1c098829909ea07d426684e48263106c1c483ab009610ec09b86150c2620cc40c84050a6e088c42b41158d7215bc01484a10421026e31b86350c7e20640bd86170a6e06f42ee803b07560dd41c7811502ce21ac30283e10262026c0a9423f80520c120fec52d03fa154c1f241fd8a0209b40fe82ea8473200413d88af02d107f6187852d0052000c075836f0a5e14c42a786b90a060b9442685f3049a22cc2a385c506aa171c1f08169020a04f419641bf895e12a43d241638a42086a014c6b9116a14b400280eb04ee058c14c81fd00521ae41f283af12fa208437e854f07f201d417286f5092e08fa0b1c1fd021703542a640e1830a11b2014c6b909420c34188802900fa131c11c836509ce1ae42b781be80530c3435c802905a609fa014c6b9005203840e9891d02d10386425811280530c3416281630052038414c852d0622042c140852d07ca154c1d5831d0809058e162830d01c20a64296831102160bac18983e50aa6058c18ec63502f60594078431381c20a6428182e50a020c4a18cc37507f221141c5431384fa1ae4187836d08060a7c2fb864d116e262c37e41fd898a1ae2014c0e1053214b4188810b0d720c4c16282d705a607f437e831905d600a418e83e50a060b9413e80c3053214b402b83ad068603ac20e837507f221141c6431d818614b42aa83b3068a0dd40784319819e1c2442f41fd86260b5c07086b900ae07f2189c6b904ff131423340e18d720b6442580e101b209fa070c52d06220b64486804105d6042c3fd839d07360c3c20d839f079a0f942a98403104e18e431b863f0dfa201c30b881508760b941ab80ab01c10c462fc86b881230fbc04843058f46129c3d6421184220a72027c0ab009d09b635c856b04d909fe0e9827f01ad0bee17687a5096206e2176c4ab094e175a085c2fb02150a663c784a70f15042e182810b05da08fc172822d05320f92187c781094e1df2186c771094e1db2182c2ed0216128c3d5873b05f61d4411683e5120a123c3bb42fb85da128c2b784a30446042c17688150ff2086447f82fb099625f217dc57900ae1522176c2fb0e760bb43b242fb847e0bec3ad8233044a1a0217dc23f094e1d7c176c233044a0bb2085c10b05d608fc115823705db03f41f242e58b521d1a085c73b0e4608ac3a882e5047e042c175c71d094e1c62172c73b0e46042e11b810b07c908e61b284e2823b047411c821b0fc60b86170813900210b861df813900250b7e1fc8283883a221c336413583f215bc40a8295105204d4141429584820a52000c807000225c2028c8b312fa09042a384cb043604f402842cb848e0f3c0b542c785d60bb41be404f809e0dfa051c00501450a4e09d840c840b00ec1494071889a01c2089c0070fed042e10280fc800f042c00340d781ae001a05bc0b7000d044608880068027004c08940118022044a06dc01101b50b0e1fa88de857f00fc3ea41978f42) (ReplayFast.packedGroup 6 0x8435f80950d5613fc24786ba804300bc01180210d66011435d847508ee1aac25d869e808b13fc017c0210d6600bc34d8919005e1a6c365804509021a7a022c0210d660b2c23f86aa805f1b2c017804500921a9c015c02b005a0f142b08147106e1012024c4810d3e008c01780dd00421acc1208127008f13d42a3404581ba08bc11a82370d461a9c09a869e805f11e43634023805e1a8c01186cb08e6143435d40378a1e1a8a017c0230d96153c00286b708f211cc36386bb0ade159c35386cf07f214a403a83b70a161aba011c4ff0d7615ac23886c6804300b40188517000a1adc1ba8021083a0e4c2ff8819004615942b686cf0d4e14a41fc88b70a061a8a011c0050d6e0dd428b802d0062008420e83930bfe201c01186bb08ea11dc355869f09fa140c28088b90d9e1a8c357829f0d35008e27f8021800a1adc01886cb02ca1b2c23986bb08f21b1c28b80050d6e008c367802f0d861134010402f8a5200c42b786a70756107418c850d0d45008628b802f00620082011c4730a0a1aea010c6030c360f5c231401f816a060a007c4f50195000e010800300aa1c1c02786eb0046003c3818083010e05ac1fc843f0c2a17dc28086e7112603f2001c6d300e61b9c02a8707001e1c0c00f80030dde0ff401b86d704ae018c032804700ce0114024828d009e1bac28b80230106021c0b583a10b9e0a0c30a86e3029a0654281856d0ad60142039c00f0a021c0a02ac00f09fa1c0a028c6110181013e0078703006e1b5c124800f0e0614040078703009e1b8c02881b6809f1b9c0078703003e000c37783f500aa013c36f80230106021c27e80fd0e0e14a445b86510c2e15ac0fa85e680ab003c381806300ca011c03380450092232c27f86e30bae01460318065008e019c0228049003e11d4146404f80c601940238067008a012400f828d001e1c0c01b86d704a613fc2b685d7119611d43714023801e1c0c042854f006e1b5c2ad85570dbe014437f401f801e1c0c01b86830dad003e00f80370dae003c1cf83c507820eac36986e3028a1baa007c01f0dbe158400786db00e600dc36b808101061014045863f0c8205ac41a858d0dd6044438386690da603a40558054803f003c36d8073006e1b5c01186eb01ce05ac045854f0aba154c37f8707004207e4283801f009e1b4a045c0730106021c37484048047039c01b86d7048201cc040808300461c1c2a984050c7e086c47c88350186022a011c0730046101405e863e8047157437f802309ea224205ec6170179039e01b86d707561bac3348866817b020c043895b0881003e01b86d700ce01940318049008a011c05e80e70dbe003c371850d0916175a073c0bd0ac2039c043863f0c2e143c47f86e70dd6173c01040e7841215840398404817b08e40d386d3041201cc01b86d70102019c03280630092020c0228047017a18fc41a80e701860874239828c82d7107401040bd806e1b5c11d8073104e07fc24287070dbe06e437f4073806e1b5c11180730dbe08d436980bd073e0eac1e086eb02d61b8a05ec0730dbe1584111803b0106021c01080bd0dd610740f38440817b01cc36f82290db608d447f86d280e7073405e86fe803f22442a2801f06aa05442bc8072839b00dc36b81f9039a1b6c11786d303ca1c1c2b885470046151400f822b89ea05420f2c553006e1b5c0fc8083010e15bc2a382950042106c13283f90a52247c29b41cd8ade00dc36b8135102a1fe436a41b9850a0c2205ec0370dae11e40f2403780c601940238067008a012401b828d017a1204381404f8102020c373836f07ea0ee402741b789fe1bca088c26b11cd02f60318065008e019c022804909fe175c0318065008e019c0228049006e11dc14640558a0e1b9a01bc25f0db600dc38181b70e0e124c37f848d0de6142c37381b90c6a05ec24b86e304fe00ec16282d705a60b6437583a50b86106c02a841d0ddd015605e80550e1204420dcc22d104d06de01b8703008e019c0248065008a018c282824e806f00dc042c4fd0e0d00de13e825f0db6011c033804900ca011403181b90102020c136826f0dbe08fc0e6822b006e15cc0f48501012a1b4c373857f0156100c07486ed0a6500de13e826f0dbe08fc02380670092019402280630372021404386ff011213743138819036e00dc377422b8dd61b6c13e804700ce0124032804500c606e4136826f0dbe08fc13d41cd84fa09bc36f823f04561b4c0e686eb04fa09ee13d85010dcd09ee1d08403124621aa11fc557047d09be13582250ab6260c473426d80ce01940318049008a13fc176425f84be140c381425f808e0124031806500ce0114286824f891a175a11fc98b0dfd08e628686f284130edc0d3c50f0dcd05e6129857303f2204428181a702b205e2101c79d12e61e0a0fec5530f3d07ee2ab879c83cb216c37b41bf800a1ada0dec4210585048e37285fb0435042e3cd83fd0f010226091810b097e15142d180890a4219e42a6410b897e1fa4091810b0406140434180cd000a06fc27880b5037a1d7c3ab87530eca059c43c8881111d06f605a85c104fa06f40f287810f72228427f87a483cb02d424a872b0e5a1cbc39d8413110225320dec7710ece1da43b587770826194430b84d70b9d06de25288cc8217048c25f810a83070824096411789e2201c2fb86130c9a)) (q (ReplayFast.packedGroup 6 0x227c02bc4cb02a2015c09d81c30ba20882034c5290c16193404f405982ee042a024c04900b1011e1e2887507821c6c165876e808305c448a40319166011a00fc0410062092c00f86fb0245010600f80310496153426781228063007c01880d5003e02fc018c503003e02340188041116a001402689730a5a01a408c84ff09dd0106046852d017900c61bd808d000a01341b784030c9a17dc018855b04ea140c39e4031811a13fc20180310ca2185c00f806d116a0102036c4030ca2185c1bd82cd006202e421d8357087a0014026836f0c9a17dc1bf837d0552065400f835f00ee051c06f875300da0e3203bc683039d01b6162868305ed010615a887d0ec1007e040852d003e02342798005009a140c27f80fd00da01a402080770436030c04883a10cdd01de1358076812325cc326819512a219ba020c4ff0a06007c046808104960924020408d848a15b40464041808201de3b0875b08e21d72020c4f3000a01341b784030082193432985f70b1a0394054807704d618640e5834a80ef11f4392404189e614a44678537116e103c277401f829e13fc002804d0a520dbc201837b0a5a03f400f83cd025a00340488081022d007e07e8005009a14a4201837b0a5a01044aa85470ad6179c00f85f70c9a22dc03b40418182025406c80fd000a01341bd852d086213d41ca8801043206040ef8579008223642a2854f12e60cac32685f7003d030604a80fd000a0134294840306f614b429082450d2a151c006843109ea0e54400832b022e007a04ac399086210cc0b18658812309342b682450a8e086410d83550a45019e2b585471042019a003c00704b9023e047868309fe02442b5853a8123032c04880050a02025405a8787032e1e5406e87230a061d444ab80c10ec9037604888b909fe1514262853a8197023c2a78091012a02f4060c245049a133c10b8546817b153c41084f0812302442b58821011d029e002827681231ef43bb84ff090e1eaa044c7bf0f6e1eec3d8844d09821f1202ac0650a9900c6018841b12a900c62e3856b00aa001402683f9017a129401880a7018207ac2e3856b01120244447864f0c52137421c80cb0a06082a065c1eb044a0ab205dc12105c1029e00280a709fe1bc2053c005009a107434180bb0b8e15ac05340bb81761e32060c0bb0e5902f63c780bb883a001402640918a9e171a01ac0bb006902362a3821b0122151201ac251006902161d585190f820214396850b091a1e2a042c0850a321f0435087c9073e023401340858a321a843e4803f048e1f041cf80bb010a03fc0948387056e07b442f4027807e091c0138169030206940f880ed12b1023628c86a10f82033c40f878d0a160502045c0cf057d009e01f82470116009c04682b7017a05fc42f8130817b068c0e381a481170af41b182fe810f1b4402b804b026e0402042c24711c9020e026879f091a1cba040c56b00ce151a026c4ff009a07043ce872f0f2e11dc45a8798809b13f428080b5009a14043bd404d809a140c3a2404d89fe013438b8081117213f43d0825701061d6404281fb116205e40fc80f70535021627f8797009a1c5c04088b90ed60abc1da84fd0f4202140b785f70c9a043a042c0830eb2013438b808103d1020e02687170102020c1e888b0810713f43d0855b09fe1e5c0268717010222e43b582af076a05bc2fb864d01d60062040c0810ad61e72040c4ff0f2e1a0c238879880e714243d0404d81fa0ee406e84fd0f4201cc026826504a615b414b813304b9013627e87a100e602ac27f879704fa013432685f7056224243c4876b0ada12ea026c4ff0f2e14e4253804c80e702ac06e8759044e09ac039864d116e13dc10740738bee17341bf84f9041901ae32a817480cf15141aa880102a5019603e80790095018e13181df06b9015608d8790801f1e4c20e80050f3d000e02880368003003c001800080a3003c2bb404f8006003c2d04049801e000c0354045800615f201bc003070900c60b38756805b1ce43d484770f61008e3ce83fd0f0500861b783f5076e20ea007c037005a003c35380230d96008435f86a3045a216c34f402d806200b4024403180461b2c02286cf0aa600c431b8819119e06fa024c0450d9e003c3538023022a1b2a018c0230d9601143678553080a0f14018869a805b142c016403180461b2c01086bf075600c2022c507005900de287802c80631acc1e0890d0d55003e01680230d96003c1148036801f003c35980230d9600ec1d5856103e6013a015c185048e0862007c0230d96003c34d82350055003e01086bf005a0f2c47e810d001d00be16c883d099e11ac3eb8660805b00b4359802102c21afa016c3890d5e008c365803b074a05cc2d2863f005a263c2a780230d96008435f855d10421b1a016c0230d96008435f802f005a1a9a017c22300421afc01186cb10b6086c10c869f031608dc34d812305ba217a016c23304521a7c37a86a2804700b401880230d6601140bd85010d5e0db41d0802e808b012435385f3008a1aac00285030ada1adc35185010d5e224c34d825511ad013e0168951037d012607e85010d5e191c2f980230d6613fc35d84fd0d9e100c34c84590cbd011628086af09fe1aec15780230d660e8c1b6802d006213f436786990be605ec017c38d083a06fa011c02300421a0c35f40238d3e) (q (ReplayFast.packedGroup 6 0x13c06c80d302d2132c2ba8673023a0024285801f01a2001446e84050c6e201c13984050c6e206444787af09021cda004c01f0f6e1fc43d887bb111e1294004404f803e00140138219003200e42a685470066153c02780038646000a019c01f098a1b842ba81391059000e00280270432088c0aa80c3014e000c20286370c6a20640bd80630f1e03bc0194063818600144a880168067030c0028537111e0994019825d099604e40b44003803e001400b86930f6e1e4c3f8800f06ea23b42ff81950bba00c41f083dd095612643028409013a000a027c01f05a100e600f8005004e086411180c3002e029c20d813d09ea02cc0b4815101b621842a28243047a03cc07a83230a9e00943c987f10ec61d3c45b864d032a23b43688124804b001400b80a7010a101431a817b11da1d5c3a180ef00e9006600f8005002e1efc01d801900e615342a2854f004a00440d8815d09ea088410c85910f2a036c0618243047a091c4a8887300710096012822100c60094027801f0f7e040c39d8221031a0202027c025043601cc2a2854d003205a41a883470116096c09082910052119c030804e811701cc2a6801902d20d1c1a880250a8a0714233804e804b001401a801f018601cc2a2854f0a9a106c3df800500fa020c0ef82190446022c12e83bf05c2017418a8025003e1efc00280170a1a0e54069875105761c8c3c380ab0041022e002808303be06b40398545117a022c28682868117007c0398545000a01f404181df117a1d9410c82230186153c2a6841b0f7e017418a808b01a6009628580248117007c20d87bf000a1c8c032863901ae0e5415d80b4804b1e54012878680e70064039808b012225b41ae4091800a0b8402d81211181022e00f87bf044215e426584cf03921eca039c019000a00440ae80730441004612d801104c501ce00c86e10f6607840b484cb003e07243df4019803e001403c8073027a04e406780d90a8e0d7412e8027043222f42ba801f0032143412c4073844201cc2a681c302761742039c01f04421efc039811302fe230c39d808189021eca039c01f0436088403c80150386151c03984c508ca1f443de808b0102071412d808f852215d2045c01f0f7e0ae424887768103117c286806a80e701ec00a81c30a8e086c110807909a6063c26f856f048e066400c845f05421b62028c01f08e61efa027c01f043608840c7881d0336139c2ba403d803e09e2014c01f03dd006600f87bf032213543918765046a1e541d9803b0d2e001400b83750ba60a940cb84050c7218d431f864107f60fdc1fa817b106a185c2c68029071e22fc0b28441018a0b1403987b310920b2400c8361036a17b42f785f1009e01442d58595089e05f40d58157007a08040494073898a0382033c005002d01360ad8188808b061c393403787ea1d5201ac35d05c2016c090888a804f057401388d2803f140400f40319032233a00fc03109fa023c00f892f0e5612240338782806313f412488c50102023c00f8783011e007c27f877d0d0611c43bf4003860e0c0c0014017806a1d1401b879d002e1e842b38031012900de01b8797009a12143cf4037802e14143d04035802e01ca00cc045096d005e36280190e8a00d401b80190e8a01cc3bd88dd002e01343cf808b0eb2158441386371032038c29940378032143c3a24019806e00643d0804d0f3e11e43ce808d8ace227c01880570a89006600c879901221e5c285808c81230134239879e811b14b4026879f01161d642b0877b016a0edc03a408b806e02343ce808b0ade25f402b8546811b013423c879e811715bc0af88b309e900de00c8798802304840084019817600dc05a801913161e74026879f090a027a01bc04d0f3e00644c5879d0116035404280bb0f4207f400b84050c6e206405440198116106c06a8789009a1e7c04280bb0eb202f43a280190f4209ac0fe8017080a18dc40c850b01221e5a00cc04d0f4207f43cf8017080a18fc30b863502f618dc40c88070cfe1dec05a80ad0c320234083890100320e0447180c9037616cc01b40bd8eb201343cf808b01aa021405d87a103fa005c202863502f61e2420d850f0ef602d408386390186064c38b40bb8116035403280bb044204f405986e108dd02ee0c2872f009a1e7c05c84930f3902e62b38820811701342a185470a9a133c262816901160864110813904ba0a4429f8574811701343cf854d098a1e740c284930e5d020e12d80278176098a00bc027002e020c3cb40178a1a005a013c017004e00d62868796804f088c026879f08e623143cc4017809a1e7c3a28229045a08bc3978717002e1d6405c83d3006a009c0a5808a81731d6405c804d0f3e11fc3b54017809a1e7c1178717044623e4026879f045a1cbc1148759002e02e642d8798802f005c3c4877b009a1e7c116872f04521d6429681fd016a1e6c13b844d0172193444785370f3a09940fc856f052902e601d85f709f6081c0a140a9911e1e6a04fc50b0f2d02563c4809f0f1201343cf83ab00ae151c44f854f0ade1e8413b875904d601d411480950c91027e4be8759009a1e7c2e58637103215841d585450ace1e8413b80750fbe025646e850b001902462c2879a811b0e942aa840b04520a2c202832704c218da044c2a306fa162c20240778abe20bc044406d878e153c01885d30a8a) (ReplayFast.packedGroup 6 0x1d24248874d03a6210a008c8d1030a21dc008847f0e7d004646881850e7a08d438680050f9d002e11482350e1a088c3ee4005844623440018877000a00fc2b382cb010e151a002c73d11a200fc1cf83cf07a61d0c3a08561000a005c28283f50016004201ec50b0e81007e00f806c8073007c09f400f803e003a01ac01f078d00c600f869c805b007c3b14029803e1e4a013c01f0f81009600f87848047007c3a7401b803e1c8200cc01f0f8d004e1fc87508023101423982290e8d003600f80d10596205a004c5bb02d1000e00480030a9e15142a380150021000e0028009001a00d401380070006004c00f8009001a000c014801909a60d543224019803e1b8409e86448027007c339813e801b007c00280090106077c00a80030aea19cc0114003803e00240038005002e004c001811d0a1e02d400684cd010615340ef841b00ca0864069801b0f7e0f943b187210f0a00c4309887c801b001401a8027043208f410a825d00de04e427a81af02d1000e00f80090026001c00280a70a2200e400680350032132c0b480cf01b21a840014019803e001400480a7000e144401c800d006a009c10c82230026030c2a6897d083604f427a832301b60094123802c801b007c006801305b6001400b8015099a020c2b7854d0352077c0d8803300ca0864326864f01ae034c1ca82231066188412c80190f6e1ea43d8849f08ea0c043ba82b7054d00e600f80070012004c05887be80270014262854d027a0354032804b006a009c3ec400984420024461818d009e004a019c00d119d004e00f80070012004c1104023803e001c09f4013830a04fa004c01f0442001c004817f053a00b2004c01f0026001c110818f00121f1a009c01f000e086c110800500fa01e400a86750206078c0ef854d04b6098c1488215024209641998511002602dc03280050bfa0f2c17180fb082e0bcc1c3401b84760a7200ac07900fa00142a2865903c2020a008c13d04550026003821b04762074110817f002a066c00881c309ea015c004804a802b252c0e2864a8023007c40e85d30436091c11d8221030a088c0038005002e153425f84cb02d204bc00a800d119e19344198019105e004200cc4050d6a11cc02340158f5601443d94011803e174c0028017014e1efc3db87a907ca1ec43b187f10e4214d422381470c9e084431081d700e20122004c34709cd001e00f801104b6002411081df009a234c0e2825d020a086c1118019000a005c053850b0a1a001c02e88dd030a091c40e845f01a2174c15480330072033441784050c6e18fc4198807103220d4034827305560df4467801b089a026c3bc4007803e1434285801104b6002411088d303be06cc02d805f009a07140d4825d0436088c00c8005014e001c14981d1002605a440e819d08be157c0148077058212fc1a9834905fa0e7c0114007803e1434285801104ba0414004822104b6077c10d82230032001400b80a7000e05a449e84cf019a153401e80290836180446e87c107c2182c2d385f7106619441398405111e1eea003c00904420614008825b11a6077c0d9805f000a142c12e821b0446006403d80070386015418a854d0a8e0334232854f054e0aa415c801f11ba1f04151808902921e0a008c009044200440ae81df033d0046004821b044200540208043118606140c6801102d214340e184370522151a021c041002a098c004821b04420a4c2868437103a0a44300804300220292020c01f002a098c09082650012086c11182210032029c0308103030a08ec123881d03320a4c14380290abe117c0b4835506a60aa41ce8059008207dc00f857b080a18dc40c8515018e124408f4059803e001406683a700c6101431b88190a6e01641014063803e1edc3dd81d5069a1e12030c01504c60024110804300220184149857900961532030c01f0012088400880150436230c0c681690386023c2a34011800a01ec03e8011031e133c144404384c6088400280550022010c03e893d031d015614981090fdd010e00f821b011e196200ac26302420994004822100320014053806100860154031805d09ea005446181590022117c03d839d07320bc4171406380320024021812100c2086c110807d0cea078c0ed806b09ce117c198806306d20bbc1cd406b842601aa031c33105ea0da202ac22100c601740f1805480c7007c13181050442001400a88c302b2004403d813b05ce151c2a7845f0552142c3f5803880bb063c027c4c508ce15341a881c300fd010e00f812100c20414132821b0442029c0818185048e20740cc845f0ba60aa401986a10a1600e6002801711ba033429b864d0c8e17dc2e2837d11de0f82019c4f5073215341ce82f109960daa004c00501060024002803300fa07840ef81d90a9a151401c825d117a010c03280d70a1a0e541998315054e0ae422d88468087007c0028009006607842a281df0072097445e857480730014004803303c215340ec81df00fa0efc170805d062a019406a839501a60a9c22e82b908b60da402184e70342120a019c35d0366016c1704009800a00cc0d88008806708c4008400983520022011c005080a18dc011810b0ebe01d43a540238c3e2064002801700660ff401184a504e100ce2de8537111e09ac3b04009803e001401382190446006405380390a9a151c25f854f0066)))) (q (q (ReplayFast.packedGroup 4 0x10c009806700460f0400a80050e7a158401d866b087a051c01f8751080a18dc40c8001007a00ca01fc007008602e43a6401380ce00fc00940438922008a005c01500460014021874d00ce002c0098751090a1d1c39e85610a161d04413881b0b79011e1fa8023076e1584010874304160814078812b056602bc2d885e48017010c282800a807f0fd401f404389f213dc00a8023000a1cf42b0800700ce131402186370c7e177430b80470e8200841db83f5012e06f4001880f083618e41f0812b01f1011e00a873d000e008c00284c5008618dc40c856100ce141c3a8850b0065010e0118561080a0f04018883d0e7d010601d8376800f008c3a4800708e61d1a01fc5070e81001e2828006802f008c1db803c802b000c2b485450a8e0d544158015027605a2008c82b00050036006802680170c5c011400591a20014114800b0eba088c462400b800a08a4005847f0ea5002e4688005045208bc3878011030205fc02080cf0b32217c167803f00160d9417c82b9002d01064688005045208bc2ea870e8023001411488d1045e1c3c111821f0016028401f81a3019e16641b28011002f11cc3ad4011807e05b442f82cf00a5002e23c8760800b23441118005118a1d22002c73d046a1c34005873f08c200143e6400b80221cf4468800b08fe) (ReplayFast.packedGroup 3 0x26283848501721e0a003c3f506fa0dfc01d841d02ca01042e780f103ba0b1c009400180121d1c00380010e7e005401180050e7a15840058637080a123401887fd0e49002e00480070016008c01d80670e96099c295860506ea05843a14013867e0dd415985e30bca17a42db80c901320f841ef852b06360c2a004c00700021cfc00a8023000a1cf42b084610076019c2858741002e0dbc01083f503fe18dc31a863f100e05ec30b837d001210ec017874302ca00740ee833f008d0026000873f000e00bc1054001800e010c3a684c50002106c10587ef0a860022000c02307820054002873d0ac2000444b86148003)) (q (ReplayFast.packedGroup 2 0x142400280670a0e1184005800900261d6c00f81ff0c6e18d431f88070bba05ec30b81bd000e05843c540138012141c28480b9000a000401a84050c6e201c0058067002600dc3b08045005609d2009c4050c6e201c31f86170c6a1774242817b08c2019c0de8161000e1e42004c50700121df2005c1610199) (q (ReplayFast.packedGroup 1 0x14140468019000a141c28480010172019c01283f5003e00b40b08029001e255c00d802b007100162838005004e00340b0829c800b00140468018800b) (ReplayFast.packedGroup 0 0x1808d000215a40518001112215a42a2835504d205a409d80108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h52 h91 h93 h117 h122 h127
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z1225 57),(R u48 Z2340 48),Z3719⟩,⟨(R u7 (R u6 Z316 6) 7),Z1518,(R u52 Z2656 52),Z3922⟩,⟨Z578,Z1852,(R u122 (R u121 Z2975 121) 122),Z4008⟩,⟨(R u91 Z929 91),(R Z2141 u58 58),Z3327,(R Z4118 u117 117)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R u48 Z2386 48),Z3806⟩,⟨(R u65 Z399 65),(R u65 Z1670 65),Z2753,Z3946⟩,⟨(R u70 Z667 70),(R u6 Z1918 6),(R u122 Z3091 122),Z4029⟩,⟨(R Z1000 u116 116),(R u48 Z2224 48),Z3382,Z4138⟩⟩,⟨⟨Z188,(R u91 Z1406 91),(R u48 Z2460 48),Z3864⟩,⟨Z472,Z1741,Z2807,Z3968⟩,⟨(R u48 Z749 48),(R u7 Z1976 7),(R u127 Z3245 127),Z4052⟩,⟨(R u70 Z1089 70),(R u48 Z2240 48),Z3445,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2594,Z3902⟩,⟨Z533,Z1789,Z2895,Z3990⟩,⟨Z845,Z2034,(R u48 Z3283 48),Z4098⟩,⟨(R u71 Z1152 71),Z2299,Z3641,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1275,(R u48 Z2345 48),Z3735⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1560 u27 27) u29 29) u63 63),(R u52 Z2660 52),Z3928⟩,⟨(R u93 Z616 93),(R Z1874 u5 5),(R u122 (R u121 Z2979 121) 122),Z4012⟩,⟨Z937,Z2170,Z3335,Z4123⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1388,(R u127 Z2420 127),Z3829⟩,⟨Z433,Z1693,Z2761,Z3954⟩,⟨(R u70 Z674 70),(R u70 Z1935 70),(R u57 Z3111 57),Z4036⟩,⟨Z1004,(R u48 Z2228 48),Z3390,Z4150⟩⟩,⟨⟨(R u6 Z257 6),(R u91 Z1410 91),(R u57 Z2496 57),Z3874⟩,⟨(R Z495 u27 27),Z1760,Z2839,Z3972⟩,⟨Z760,(R u71 Z1994 71),(R u127 (R (R Z3261 u95 95) u125 125) 127),Z4057⟩,⟨(R u70 Z1097 70),Z2251,Z3550,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 Z297 7),Z1493,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3906⟩,⟨Z553,Z1799,Z2909,Z3994⟩,⟨Z863,(R Z2059 u112 112),(R u127 Z3294 127),Z4103⟩,⟨Z1174,Z2317,Z3663,Z1174⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1295 u58 58),Z2362,Z3758⟩,⟨Z368,Z1626,(R u52 Z2664 52),Z3932⟩,⟨(R u93 Z625 93),Z1889,(R u122 Z2998 122),Z4020⟩,⟨Z951,Z2194,Z3351,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1392,(R u127 Z2425 127),Z3837⟩,⟨Z443,Z1710,Z2771,Z3958⟩,⟨(R u7 Z691 7),(R u70 Z1944 70),Z3172,Z4041⟩,⟨(R u93 Z1041 93),Z2232,Z3420,Z4155⟩⟩,⟨⟨(R u70 Z272 70),Z1418,(R u57 Z2505 57),Z3878⟩,⟨Z507,Z1774,(R u127 Z2850 127),Z3976⟩,⟨(R Z789 u112 112),(R u71 Z2002 71),Z3275,Z4061⟩,⟨Z1105,Z2259,Z3570,Z1105⟩⟩,⟨⟨(R u71 Z303 71),(R u93 Z1508 93),(R u52 Z2648 52),Z3914⟩,⟨Z560,Z1827,(R u57 Z2921 57),Z3998⟩,⟨Z884,(R u57 Z2072 57),Z3305,(R Z4108 u117 117)⟩,⟨Z1194,(R (R Z2328 u105 105) u125 125),Z3696,Z1194⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),(R Z2381 u112 112),Z3763⟩,⟨(R u1 Z379 1),(R Z1637 u95 95),Z2706,Z3936⟩,⟨(R u6 Z651 6),Z1905,Z3052,Z4025⟩,⟨Z979,(R (R Z2219 u105 105) u123 123),Z3373,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u91 Z1402 91),(R u48 Z2444 48),Z3860⟩,⟨Z459,Z1722,Z2792,Z3962⟩,⟨(R u71 Z723 71),(R u70 Z1951 70),(R Z3183 u58 58),Z4045⟩,⟨(R u6 Z1074 6),(R u48 Z2236 48),Z3433,(R Z4160 u117 117)⟩⟩,⟨⟨(R u70 Z276 70),Z1427,(R u52 Z2553 52),Z3897⟩,⟨(R u91 Z519 91),Z1780,Z2869,Z3982⟩,⟨(R u65 Z821 65),(R u48 Z2016 48),Z3279,Z4093⟩,⟨(R u71 Z1139 71),(R Z2275 u112 112),Z3617,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z311 71),(R u93 Z1512 93),(R u52 Z2652 52),Z3918⟩,⟨Z574,(R Z1848 u116 116),(R u57 Z2928 57),Z4004⟩,⟨Z896,(R u57 Z2080 57),Z3318,Z4113⟩,⟨Z1207,(R u48 Z2332 48),Z3713,Z1207⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1226 57),(R u48 Z2341 48),Z3721⟩,⟨(R u7 (R u6 Z317 6) 7),Z1519,(R u52 Z2657 52),Z3925⟩,⟨Z579,Z1860,(R u122 (R u121 Z2976 121) 122),Z4009⟩,⟨Z931,(R Z2143 u58 58),Z3328,Z4119⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1375,(R u48 Z2387 48),Z3817⟩,⟨(R u65 Z405 65),(R u65 Z1673 65),Z2754,Z3947⟩,⟨(R u70 Z668 70),(R u6 Z1920 6),(R u122 Z3094 122),Z4030⟩,⟨(R Z1001 u116 116),Z2225,Z3384,Z4147⟩⟩,⟨⟨Z189,(R u91 Z1407 91),(R u48 Z2461 48),Z3866⟩,⟨Z474,Z1744,Z2818,(R Z3969 u117 117)⟩,⟨Z751,(R u71 Z1988 71),(R u127 (R (R Z3258 u123 123) u125 125) 127),Z4053⟩,⟨(R u70 Z1091 70),(R u48 Z2241 48),Z3472,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 Z285 7),(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2620,Z3903⟩,⟨Z550,Z1795,(R Z2906 u116 116),Z3991⟩,⟨Z847,Z2038,(R u48 Z3284 48),Z4099⟩,⟨(R u71 Z1155 71),Z2301,Z3644,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1291 u58 58),Z2346,Z3737⟩,⟨(R u71 (R u70 Z343 70) 71),Z1587,(R u52 Z2661 52),(R Z3929 u117 117)⟩,⟨(R u93 Z618 93),(R Z1875 u5 5),(R u122 (R u121 Z2980 121) 122),Z4015⟩,⟨(R u91 Z939 91),Z2191,Z3337,Z4125⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1389,Z2421,Z3830⟩,⟨Z437,Z1695,Z2762,Z3955⟩,⟨(R u70 Z676 70),(R u70 Z1938 70),(R u57 Z3122 57),Z4037⟩,⟨Z1005,(R u48 Z2229 48),Z3413,Z4151⟩⟩,⟨⟨(R u6 Z262 6),(R u91 Z1411 91),(R u57 Z2497 57),Z3875⟩,⟨(R Z500 u27 27),Z1763,(R u127 Z2840 127),Z3973⟩,⟨Z771,(R u71 Z1997 71),(R u127 (R (R Z3262 u95 95) u123 123) 127),(R Z4058 u117 117)⟩,⟨(R u70 Z1100 70),Z2253,Z3564,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1494,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3907⟩,⟨Z554,Z1800,(R Z2910 u116 116),Z3995⟩,⟨Z873,(R Z2061 u112 112),(R u127 Z3295 127),Z4104⟩,⟨Z1181,(R (R Z2323 u105 105) u125 125),Z3670,Z1181⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1306,Z2363,Z3759⟩,⟨(R u1 Z370 1),(R Z1634 u95 95),(R u52 Z2665 52),Z3933⟩,⟨(R Z628 u69 69),(R (R Z1901 u69 69) u117 117),(R u57 Z3001 57),Z4021⟩,⟨(R u52 Z964 52),Z2196,Z3352,Z4129⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1393,(R u127 Z2427 127),Z3854⟩,⟨Z446,Z1716,Z2776,Z3959⟩,⟨(R u71 Z714 71),(R u70 Z1946 70),(R Z3179 u58 58),Z4042⟩,⟨(R (R Z1053 u69 69) u117 117),Z2233,Z3422,Z4156⟩⟩,⟨⟨(R u70 Z273 70),Z1419,(R u57 Z2506 57),Z3879⟩,⟨(R u91 Z510 91),Z1775,(R Z2855 u117 117),Z3979⟩,⟨(R Z790 u112 112),(R u71 Z2003 71),(R u48 Z3276 48),Z4090⟩,⟨Z1110,Z2264,Z3611,Z1110⟩⟩,⟨⟨(R u71 Z308 71),(R u93 Z1509 93),(R u52 Z2649 52),Z3915⟩,⟨Z561,Z1829,(R u57 Z2922 57),Z4001⟩,⟨Z886,(R u57 Z2074 57),Z3308,Z4109⟩,⟨Z1196,Z2329,Z3707,Z1196⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2382,Z3789⟩,⟨(R u1 Z382 1),(R Z1638 u95 95),Z2721,Z3943⟩,⟨(R u6 Z653 6),(R u6 Z1909 6),(R u52 Z3072 52),Z4026⟩,⟨Z982,(R (R Z2220 u105 105) u123 123),Z3376,(R Z4135 u117 117)⟩⟩,⟨⟨Z141,(R u91 Z1403 91),(R u48 Z2456 48),Z3861⟩,⟨Z460,Z1727,(R Z2803 u117 117),Z3965⟩,⟨(R u71 Z727 71),Z1958,(R Z3184 u58 58),Z4046⟩,⟨(R u6 Z1076 6),Z2237,Z3437,Z4162⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),(R u122 Z2584 122),Z3898⟩,⟨Z522,Z1783,(R u52 Z2878 52),Z3983⟩,⟨(R u65 Z824 65),(R u48 Z2022 48),(R u48 Z3280 48),Z4095⟩,⟨(R u71 Z1142 71),Z2276,Z3619,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u93 Z1513 93),(R u52 Z2653 52),Z3919⟩,⟨Z575,(R Z1849 u116 116),(R (R u57 Z2929 57) u58 58),(R Z4005 u117 117)⟩,⟨Z898,Z2117,Z3319,Z4114⟩,⟨Z1210,(R u48 Z2333 48),Z3715,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1269,(R u48 Z2342 48),Z3722⟩,⟨(R u7 (R u6 Z318 6) 7),Z1520,(R u52 Z2658 52),Z3926⟩,⟨Z580,Z1866,(R u122 (R u121 Z2977 121) 122),Z4010⟩,⟨(R u91 Z933 91),(R u122 Z2155 122),Z3331,Z4120⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1386,(R u48 Z2389 48),Z3823⟩,⟨Z421,(R u65 Z1679 65),Z2755,Z3948⟩,⟨(R u70 Z670 70),(R u6 Z1923 6),(R (R Z3103 u116 116) u123 123),Z4032⟩,⟨(R Z1002 u116 116),Z2226,Z3386,(R Z4148 u117 117)⟩⟩,⟨⟨(R u6 Z255 6),(R u91 Z1408 91),(R u57 Z2490 57),Z3868⟩,⟨Z478,Z1746,(R u127 Z2837 127),(R Z3970 u117 117)⟩,⟨(R u48 Z755 48),(R u71 Z1991 71),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),Z4054⟩,⟨(R u70 Z1093 70),(R u48 Z2242 48),Z3477,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 Z286 7),Z1481,Z2639,Z3904⟩,⟨Z551,Z1797,(R Z2907 u116 116),Z3992⟩,⟨Z856,Z2043,(R u127 Z3291 127),Z4100⟩,⟨(R Z1158 u95 95),Z2306,Z3651,(R Z1158 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1292 u58 58),Z2360,Z3739⟩,⟨(R u71 (R u70 Z344 70) 71),Z1610,(R u52 Z2662 52),(R Z3930 u117 117)⟩,⟨Z619,Z1880,(R u122 (R u121 Z2981 121) 122),Z4016⟩,⟨(R u91 Z942 91),Z2192,Z3339,Z4126⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1390,(R u127 Z2422 127),Z3833⟩,⟨Z440,Z1701,Z2764,Z3956⟩,⟨(R u70 Z679 70),(R u70 Z1940 70),Z3158,Z4038⟩,⟨(R u93 Z1032 93),(R u48 Z2230 48),Z3415,(R Z4153 u117 117)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1412,(R u57 Z2499 57),Z3876⟩,⟨(R u91 Z503 91),Z1769,(R u127 Z2841 127),Z3974⟩,⟨Z777,(R u71 Z1999 71),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z4059⟩,⟨(R u70 Z1102 70),Z2257,Z3566,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1496,(R (R Z2645 u116 116) u123 123),Z3908⟩,⟨Z556,Z1804,(R Z2911 u116 116),Z3996⟩,⟨Z875,(R u57 Z2067 57),(R u127 Z3297 127),Z4106⟩,⟨Z1186,(R (R Z2325 u105 105) u125 125),Z3689,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u122 Z1308 122),Z2365,Z3760⟩,⟨(R u1 Z373 1),(R Z1635 u95 95),(R u52 Z2666 52),Z3934⟩,⟨(R u6 Z647 6),(R (R Z1902 u69 69) u117 117),(R u57 Z3002 57),Z4022⟩,⟨Z972,Z2214,Z3359,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1394,(R Z2430 u112 112),Z3858⟩,⟨Z450,Z1720,Z2790,Z3960⟩,⟨(R u71 Z717 71),(R u70 Z1947 70),(R Z3180 u58 58),(R Z4043 u117 117)⟩,⟨(R u6 Z1069 6),(R u48 Z2234 48),Z3427,(R Z4158 u117 117)⟩⟩,⟨⟨(R u70 Z274 70),Z1420,Z2541,Z3881⟩,⟨(R u91 Z512 91),Z1777,Z2859,Z3980⟩,⟨Z792,(R u71 Z2004 71),Z3277,Z4091⟩,⟨(R u7 Z1118 7),Z2269,Z3613,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z309 71),(R u93 Z1510 93),(R u52 Z2650 52),Z3916⟩,⟨Z563,Z1836,(R u57 Z2924 57),Z4002⟩,⟨Z892,(R u57 Z2076 57),(R Z3316 u112 112),Z4110⟩,⟨Z1198,(R u48 Z2330 48),Z3708,Z1198⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u48 Z2383 48),Z3801⟩,⟨(R u1 Z385 1),(R u1 Z1644 1),Z2722,Z3944⟩,⟨(R u70 Z661 70),(R u6 Z1912 6),(R Z3075 u58 58),(R Z4027 u117 117)⟩,⟨Z985,(R (R Z2222 u105 105) u123 123),Z3378,Z4136⟩⟩,⟨⟨Z164,(R u91 Z1404 91),(R u48 Z2458 48),Z3862⟩,⟨Z468,Z1730,(R Z2804 u117 117),Z3966⟩,⟨(R u71 Z730 71),(R u7 Z1962 7),(R u122 Z3196 122),Z4050⟩,⟨(R u6 Z1077 6),Z2238,Z3439,Z4163⟩⟩,⟨⟨(R u70 Z278 70),(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R u122 Z2587 122),Z3900⟩,⟨Z527,Z1784,Z2883,Z3984⟩,⟨(R u65 Z830 65),(R u48 Z2025 48),(R u48 Z3281 48),Z4096⟩,⟨(R u71 Z1146 71),Z2297,Z3620,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u93 Z1514 93),(R u52 Z2654 52),Z3920⟩,⟨Z576,(R Z1850 u116 116),(R u122 (R u121 Z2973 121) 122),(R Z4006 u117 117)⟩,⟨Z911,(R Z2138 u58 58),Z3320,Z4116⟩,⟨Z1212,Z2335,Z3716,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1272,(R u48 Z2343 48),Z3733⟩,⟨(R u7 (R u6 Z319 6) 7),Z1533,(R u52 Z2659 52),Z3927⟩,⟨(R (R Z601 u5 5) u29 29),Z1869,(R u122 (R u121 Z2978 121) 122),Z4011⟩,⟨(R u91 Z935 91),(R Z2165 u105 105),Z3333,Z4121⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1387,Z2395,Z3827⟩,⟨Z431,(R (R Z1687 u105 105) u113 113),Z2758,Z3953⟩,⟨(R u70 Z673 70),(R u6 Z1924 6),(R u57 Z3110 57),Z4035⟩,⟨(R Z1003 u116 116),Z2227,Z3388,Z4149⟩⟩,⟨⟨(R u6 Z256 6),(R u91 Z1409 91),(R u57 Z2493 57),Z3873⟩,⟨Z481,Z1754,Z2838,Z3971⟩,⟨(R u48 Z758 48),(R u71 Z1993 71),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z4056⟩,⟨(R u70 Z1095 70),Z2243,Z3512,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 Z287 7),Z1492,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3905⟩,⟨Z552,Z1798,(R Z2908 u116 116),Z3993⟩,⟨Z860,Z2049,(R u127 Z3292 127),Z4102⟩,⟨Z1163,Z2311,Z3661,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1293 u58 58),Z2361,Z3756⟩,⟨(R u71 (R u70 Z345 70) 71),Z1613,(R u52 Z2663 52),Z3931⟩,⟨(R u93 Z622 93),Z1883,(R u122 (R u121 Z2982 121) 122),Z4019⟩,⟨Z947,Z2193,Z3341,(R Z4127 u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1391,(R u127 Z2424 127),Z3835⟩,⟨Z442,Z1707,Z2770,Z3957⟩,⟨Z686,(R u70 Z1941 70),Z3160,Z4039⟩,⟨(R u93 Z1035 93),Z2231,Z3417,Z4154⟩⟩,⟨⟨(R u70 Z271 70),Z1415,(R u57 Z2503 57),Z3877⟩,⟨(R u91 Z506 91),Z1773,(R u127 Z2849 127),Z3975⟩,⟨(R Z787 u112 112),(R u71 Z2000 71),Z3264,Z4060⟩,⟨(R u70 Z1103 70),Z2258,Z3569,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z302 71),Z1497,(R (R Z2646 u113 113) u123 123),Z3913⟩,⟨Z557,Z1826,(R u57 Z2919 57),Z3997⟩,⟨Z882,(R u57 Z2070 57),(R u127 Z3299 127),Z4107⟩,⟨Z1193,(R (R Z2327 u105 105) u125 125),Z3690,Z1193⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1316 u89 89),(R Z2379 u112 112),Z3762⟩,⟨(R u1 Z376 1),(R Z1636 u95 95),(R u52 Z2667 52),Z3935⟩,⟨(R u6 Z650 6),(R (R Z1904 u69 69) u117 117),(R u57 Z3013 57),Z4023⟩,⟨Z978,(R (R Z2217 u105 105) u123 123),Z3372,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1395,(R u48 Z2437 48),Z3859⟩,⟨Z451,Z1721,Z2791,Z3961⟩,⟨(R u71 Z721 71),(R u70 Z1949 70),(R Z3181 u58 58),Z4044⟩,⟨(R u6 Z1073 6),(R u48 Z2235 48),Z3430,(R Z4159 u117 117)⟩⟩,⟨⟨(R u70 Z275 70),Z1421,Z2547,Z3896⟩,⟨(R u91 Z516 91),Z1778,(R u52 Z2865 52),Z3981⟩,⟨Z814,Z2011,(R u48 Z3278 48),Z4092⟩,⟨(R u7 Z1124 7),(R Z2272 u112 112),Z3615,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z310 71),(R u93 Z1511 93),(R u52 Z2651 52),Z3917⟩,⟨Z571,(R Z1846 u116 116),(R u57 Z2925 57),Z4003⟩,⟨Z894,(R u57 Z2078 57),Z3317,Z4111⟩,⟨Z1200,(R u48 Z2331 48),Z3710,Z1200⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u91 Z1373 91) u95 95) u123 123),(R u48 Z2384 48),Z3803⟩,⟨(R u65 Z396 65),(R u1 Z1647 1),Z2725,Z3945⟩,⟨(R u70 Z664 70),(R u6 Z1915 6),(R u122 Z3090 122),Z4028⟩,⟨Z998,Z2223,Z3380,Z4137⟩⟩,⟨⟨Z187,(R u91 Z1405 91),(R u48 Z2459 48),Z3863⟩,⟨Z469,Z1733,Z2806,Z3967⟩,⟨Z739,(R u7 Z1965 7),(R u122 Z3197 122),Z4051⟩,⟨(R u70 Z1086 70),Z2239,Z3441,Z4165⟩⟩,⟨⟨(R u70 Z279 70),(R (R (R u93 Z1478 93) u95 95) u125 125),(R (R Z2590 u113 113) u116 116),Z3901⟩,⟨Z528,Z1786,Z2887,Z3989⟩,⟨(R (R Z840 u89 89) u113 113),(R u48 Z2028 48),Z3282,(R Z4097 u117 117)⟩,⟨(R u71 Z1148 71),Z2298,Z3632,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u93 Z1517 93),(R u52 Z2655 52),Z3921⟩,⟨Z577,(R Z1851 u116 116),(R u122 (R u121 Z2974 121) 122),Z4007⟩,⟨(R u91 Z926 91),(R Z2140 u58 58),Z3323,Z4117⟩,⟨Z1213,Z2339,Z3718,Z1213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
