import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2223141 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11437233557518980268054) (lf 139103053766869) (lf 3277119)) (node (lf 83417800140907063963435012) (lf 7084401006900703232156) (lf 66528037642341) (lf 3473785)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 958563) (lf 117659824472116)) (node (lf 58827831894059) (lf 46734814781461) (lf 8389533793) (lf 139652339056726))) (node (node (lf 1220741) (lf 66524279119897) (lf 53332690001951) (lf 3375445)) (node (lf 100615582834835) (lf 140200686117039) (lf 1117020816129425576) (lf 16644087928)) (node (lf 11476967587) (lf 12175328513094859710530) (lf 7852564565) (lf 125356540198966)) (node (lf 15906218149) (lf 1777753) (lf 3449251) (lf 126459138850916))) (node (node (lf 7379454313395251101828) (lf 136902151184537) (lf 7181492323) (lf 3408225)) (node (lf 1269787) (lf 13624713411) (lf 62129722712141) (lf 1187952)) (node (lf 125906229502117) (lf 14027432133) (lf 16711884985) (lf 12885688384)) (node (lf 35737416605737) (lf 66526963769369) (lf 3522835) (lf 138555109113976))) (node (node (lf 270353) (lf 68723570860085) (lf 1892455) (lf 3391851)) (node (lf 85837127663781805736280084) (lf 125908377215173) (lf 1957999) (lf 136349643374616)) (node (lf 127005875314855) (lf 16040714443) (lf 139104060407996) (lf 14227865684)) (node (lf 93091568007182266614972436) (lf 104576584816600607743361050) (lf 3408169) (lf 93091568007182266614972436)))) (node (node (node (lf 1204359) (lf 1515577) (lf 139103053717709) (lf 3342661)) (node (lf 99516339658901) (lf 69823350956087) (lf 66528037642313) (lf 3219847)) (node (lf 14966579355) (lf 99135754527527676485877768) (lf 1007699) (lf 126455917625396)) (node (lf 129205167022243) (lf 102762974708232082422267924) (lf 8121098305) (lf 128657491050586))) (node (node (lf 188423) (lf 106115288719529) (lf 140202699612367) (lf 3490133)) (node (lf 1253401) (lf 9371806279240076607646) (lf 109412288176133265261609034) (lf 786439)) (node (lf 55528894275619) (lf 129207314800843) (lf 2040039) (lf 136351656640566)) (node (lf 7449485359) (lf 48934106603545) (lf 3383707) (lf 139653278580836))) (node (node (lf 1679533) (lf 94905178124558541550665770) (lf 1876069) (lf 3375461)) (node (lf 50031738740763) (lf 55531042021443) (lf 62129722662989) (lf 17046839422)) (node (lf 56627600613411) (lf 15906480325) (lf 8389615707) (lf 136352327729216)) (node (lf 3691421747) (lf 136903762043033) (lf 3490073) (lf 3691421747))) (node (node (lf 1450129) (lf 106115557187741) (lf 13208364209916567142438) (lf 3482023)) (node (lf 14832345243) (lf 8412670172895966150788) (lf 62129856897103) (lf 109962437656616)) (node (lf 89464347826477860678582308) (lf 62128917192777) (lf 14093884496544365527102) (lf 14227996756)) (node (lf 103366442524820) (lf 120960977551514) (lf 3391797) (lf 103366442524820)))) (node (node (node (lf 1597587) (lf 66524279136309) (lf 1135028616763703452) (lf 3375433)) (node (lf 6641530511650192507012) (lf 96114251527134608856825886) (lf 128108608659625) (lf 3441023)) (node (lf 1318945) (lf 8560262138234951729288) (lf 679987) (lf 138550545711156)) (node (lf 7315267629) (lf 118761551593620) (lf 3187075) (lf 139652607492186))) (node (node (lf 1237127) (lf 106115288703145) (lf 53332690051153) (lf 3424599)) (node (lf 119307280507029) (lf 869299194305118384) (lf 130857723322570) (lf 16643981319)) (node (lf 88253503491431971867082756) (lf 1053962173398221003) (lf 2089175) (lf 117660227125306)) (node (lf 11879702699) (lf 66526426882121) (lf 3195149) (lf 139653412798566))) (node (node (lf 1302663) (lf 104466222637210) (lf 107598678058756990325784612) (lf 3539301)) (node (lf 120409073885339) (lf 97926090784102505085681668) (lf 130307900350637) (lf 109961363914776)) (node (lf 56628003266595) (lf 6375989319) (lf 8255266907) (lf 13422559304)) (node (lf 3959873587) (lf 136903761928345) (lf 3375389) (lf 3959873587))) (node (node (lf 10134659219) (lf 139100906021021) (lf 57731273498697) (lf 3473779)) (node (lf 12684861589) (lf 56630687948871) (lf 61030076833839) (lf 11275206696)) (node (lf 128104984289445) (lf 5839167571) (lf 8523849825) (lf 119861129461846)) (node (lf 1499191) (lf 53332555817037) (lf 3359031) (lf 1499191)))) (node (node (node (lf 172037) (lf 66524279136281) (lf 53332690034767) (lf 3244363)) (node (lf 47832447000599) (lf 140200686117051) (lf 136904835899561) (lf 1089632)) (node (lf 725166411895472272) (lf 58829979623499) (lf 8121131093) (lf 109963377180726)) (node (lf 15906218155) (lf 12617996333166656897094) (lf 3260675) (lf 917600))) (node (node (lf 40134926082057) (lf 136901614280873) (lf 6913040483) (lf 3391835)) (node (lf 6789122479188201341064) (lf 869298094524989600) (lf 130857655943338) (lf 14228267092)) (node (lf 125905692565667) (lf 6241787981) (lf 1144050660230742198) (lf 12483166266)) (node (lf 12819226795) (lf 66526963769429) (lf 3211535) (lf 139653681234026))) (node (node (lf 1695903) (lf 1548349) (lf 129757943210180) (lf 3457383)) (node (lf 981871590655615122) (lf 117111747289283) (lf 139104127590573) (lf 125354526933016)) (node (lf 100616656707747) (lf 14027448519) (lf 139104127525053) (lf 136352864600136)) (node (lf 31339638464533) (lf 1794139) (lf 3424547) (lf 31339638464533))) (node (node (lf 46731190509587) (lf 139101174472877) (lf 62129454243881) (lf 3375481)) (node (lf 4228112411) (lf 118210990497987) (lf 7584211053) (lf 102266661453876)) (node (lf 8560118009301034123400) (lf 5839151171) (lf 8523751489) (lf 128657222615126)) (node (lf 31339772698647) (lf 53332555767885) (lf 3506487) (lf 31339772698647))))) (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 121510733455517) (lf 3350935)) (node (lf 99516071190675) (lf 9298023808193998979228) (lf 62129454227529) (lf 3506553)) (node (lf 12819112095) (lf 1646665) (lf 958547) (lf 119858847760436)) (node (lf 58827831861283) (lf 51132995510293) (lf 8389533761) (lf 14630518874))) (node (node (lf 1351813) (lf 106115288719541) (lf 52232909938767) (lf 3391829)) (node (lf 100615985504407) (lf 140200686117023) (lf 1049465172316979368) (lf 17046683653)) (node (lf 93469629776035) (lf 129207314784459) (lf 7852564533) (lf 126456051843126)) (node (lf 15906349229) (lf 53332287348821) (lf 3482023) (lf 128658162139236))) (node (node (lf 9887797121271134814212) (lf 136901614182553) (lf 6913024067) (lf 3440993)) (node (lf 32437539397651) (lf 111063963566275) (lf 62129722712109) (lf 16643981329)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 136904768684216) (lf 125357211287616)) (node (lf 106114751783081) (lf 119311441764553) (lf 3178773) (lf 139654620758136))) (node (node (lf 663569) (lf 68723839311925) (lf 13208364209916567371846) (lf 3441003)) (node (lf 10805813403) (lf 125908377247941) (lf 62129856929895) (lf 139648178307096)) (node (lf 8486322024707362447494) (lf 14966972615) (lf 139104060407996) (lf 125358553464916)) (node (lf 93091568025198314593222676) (lf 104576584825607806998102042) (lf 3457321) (lf 93091568025198314593222676)))) (node (node (node (lf 1335431) (lf 35737953558581) (lf 139103053717661) (lf 3162439)) (node (lf 117108525703317) (lf 34638576148527) (lf 66528037642281) (lf 3416479)) (node (lf 12819095703) (lf 128106595131529) (lf 1007667) (lf 128654940913716)) (node (lf 837765199746654370) (lf 121510330671253) (lf 8120967233) (lf 14630649946))) (node (node (lf 319495) (lf 106115288719513) (lf 140202699612319) (lf 3539285)) (node (lf 84628054252200188107210772) (lf 1581121) (lf 109412288176133265261609002) (lf 1106016)) (node (lf 55528357437477) (lf 129207314768067) (lf 2040023) (lf 139650191573046)) (node (lf 4228243495) (lf 53332287348809) (lf 3178761) (lf 128658296356966))) (node (node (lf 918828892453732484) (lf 94905178124558541550665754) (lf 107598678076773038304280644) (lf 3391845)) (node (lf 50031738707987) (lf 46734412161093) (lf 62129722662957) (lf 92369177608216)) (node (lf 56628003282983) (lf 15906611405) (lf 8523833451) (lf 139650862661696)) (node (lf 3959857203) (lf 136903762026697) (lf 3522841) (lf 3959857203))) (node (node (lf 1712273) (lf 139101174472891) (lf 1908841) (lf 3359091)) (node (lf 10805813397) (lf 1630279) (lf 62129856897071) (lf 119858042454056)) (node (lf 89464347826474012186542088) (lf 101553901283135817486237712) (lf 17114587327) (lf 136353669906516)) (node (lf 101167217803412) (lf 122060489179290) (lf 3473717) (lf 101167217803412)))) (node (node (node (lf 1597603) (lf 35737953558569) (lf 1135028616763637916) (lf 3408201)) (node (lf 7822122132367603810436) (lf 106115691405495) (lf 136904835915945) (lf 1187973)) (node (lf 87045020344130017658339344) (lf 8560262142083443769480) (lf 13651140117477859147826) (lf 139650057355316)) (node (lf 7315365933) (lf 120960574849172) (lf 3195139) (lf 15301640288))) (node (node (lf 1368199) (lf 106115288703129) (lf 6510338141) (lf 3473751)) (node (lf 101715631349909) (lf 869299194305118368) (lf 130857723322538) (lf 16644104312)) (node (lf 95119098552483) (lf 1679437) (lf 2089143) (lf 119859250413626)) (node (lf 11879702695) (lf 48934106505241) (lf 3244301) (lf 15704391786))) (node (node (lf 1433735) (lf 855787295844155546) (lf 107598678076773038304034852) (lf 3359079)) (node (lf 120409073901723) (lf 97926681079912863791333380) (lf 139104127639757) (lf 116558433779736)) (node (lf 56628540137507) (lf 7449731143) (lf 8255266875) (lf 125357748158536)) (node (lf 3691405347) (lf 1117012018962530504) (lf 3178785) (lf 3691405347))) (node (node (lf 10403094675) (lf 106115557138605) (lf 57731273498665) (lf 3506547)) (node (lf 14832345237) (lf 98530627489893313900199942) (lf 140203773485263) (lf 136350717116456)) (node (lf 6789194545579406164104) (lf 6107603027) (lf 8523817073) (lf 14362083414)) (node (lf 31339772796967) (lf 53332555816989) (lf 3408183) (lf 31339772796967)))) (node (node (node (lf 303109) (lf 35737953542185) (lf 69825498701915) (lf 3342667)) (node (lf 47832446984211) (lf 106115691372719) (lf 128108474212521) (lf 917509)) (node (lf 3422871587) (lf 58829979639883) (lf 8121131061) (lf 116560447045686)) (node (lf 11879686309) (lf 12617996333166656897046) (lf 3326211) (lf 16643981408))) (node (node (lf 79791760533807327459983364) (lf 136901614280857) (lf 7181475939) (lf 3440987)) (node (lf 7969822186296669536392) (lf 4765294659) (lf 1941613) (lf 786449)) (node (lf 125906229436579) (lf 13758980293) (lf 2039929) (lf 136351925076026)) (node (lf 16040452267) (lf 53332287332377) (lf 3244303) (lf 16643981424))) (node (node (lf 1695919) (lf 35738222026805) (lf 129757943210148) (lf 3506535)) (node (lf 1286173) (lf 125908377182403) (lf 1135037413930598604) (lf 126454038577176)) (node (lf 127004935774371) (lf 14966989007) (lf 16980476124) (lf 139651399532616)) (node (lf 93089501971846011145191444) (lf 104576584825608357357961290) (lf 3522851) (lf 93089501971846011145191444))) (node (node (lf 46732801122323) (lf 139101174472861) (lf 66527500755017) (lf 3408249)) (node (lf 6375596059) (lf 127007083520195) (lf 62129856946225) (lf 105565196386356)) (node (lf 8560118009301034107016) (lf 6107586627) (lf 8523620417) (lf 14362214486)) (node (lf 34638307581975) (lf 53332555767837) (lf 3522871) (lf 34638307581975))))) (node (node (node (node (lf 1335429) (lf 12819292311) (lf 139103053766861) (lf 3547567)) (node (lf 117108257235091) (lf 1564735) (lf 62129454227497) (lf 3539321)) (node (lf 14966595743) (lf 99135754527527676485877828) (lf 958515) (lf 12080382004)) (node (lf 129205167038635) (lf 102762974726248130400632900) (lf 8389402689) (lf 125358956118106))) (node (node (lf 1613957) (lf 101717107974313) (lf 69825364451415) (lf 3424597)) (node (lf 118208171548823) (lf 140200551866543) (lf 1117020816129196200) (lf 17046741118)) (node (lf 1351717) (lf 120410416439491) (lf 7852433461) (lf 128655075131446)) (node (lf 1433647) (lf 48934106603593) (lf 3514795) (lf 15301738596))) (node (node (lf 1417373) (lf 7084382990303170461848) (lf 6913024035) (lf 3490145)) (node (lf 50029725442067) (lf 1613893) (lf 59930565189677) (lf 16644186232)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 8523849851) (lf 128655746220096)) (node (lf 106114751766697) (lf 119311441764505) (lf 3195157) (lf 139654889193596))) (node (node (lf 1187977) (lf 106115557187765) (lf 13208364209916567371814) (lf 3457387)) (node (lf 10537361557) (lf 7822338331541218279556) (lf 69826572574827) (lf 98967321215016)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 2089087) (lf 126458065109076)) (node (lf 103915996881045) (lf 122060556427466) (lf 3522857) (lf 103915996881045)))) (node (node (node (lf 1597575) (lf 31339772813353) (lf 1135028616763703500) (lf 3211591)) (node (lf 117110136316053) (lf 34638576148511) (lf 66527500509225) (lf 3383707)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 811091) (lf 12080513076)) (node (lf 1053937981860438178) (lf 120960776315076) (lf 7584096321) (lf 136354072559706))) (node (node (lf 581639) (lf 101717107875993) (lf 1004422578034032798) (lf 3359063)) (node (lf 84628054252196339615170568) (lf 35738356260897) (lf 131407546245291) (lf 917511)) (node (lf 55528894308389) (lf 981897982156300482) (lf 2039991) (lf 105565599039546)) (node (lf 7449468967) (lf 66526963769431) (lf 3227913) (lf 15435956326))) (node (node (lf 647199) (lf 103916399583387) (lf 107598678076773038304280612) (lf 3457381)) (node (lf 10404224882845128286226) (lf 55531042054213) (lf 139104127639781) (lf 98966247473176)) (node (lf 56628540153895) (lf 1695823) (lf 8523833435) (lf 116561655005256)) (node (lf 3557187619) (lf 119311307448473) (lf 3244315) (lf 3557187619))) (node (node (lf 1812111379) (lf 139100906021045) (lf 62129454243941) (lf 3391859)) (node (lf 12684894365) (lf 56630687899719) (lf 69826438324327) (lf 11275075624)) (node (lf 89464347826477860678582280) (lf 114912858317001) (lf 140203706269886) (lf 138552693194836)) (node (lf 103366241058964) (lf 1810525) (lf 3506485) (lf 103366241058964)))) (node (node (node (lf 873787397950718084) (lf 66524816023607) (lf 1826911) (lf 3490121)) (node (lf 7822230220957683957892) (lf 106115691405487) (lf 128108608430249) (lf 14228168788)) (node (lf 106113677910169) (lf 8560262142083443753096) (lf 8389599349) (lf 102266795671606)) (node (lf 11611234469) (lf 1761367) (lf 3219847) (lf 15435874400))) (node (node (lf 1630343) (lf 136902151184565) (lf 53332690018337) (lf 3490135)) (node (lf 119307817394325) (lf 869299194305052832) (lf 1071986469458493610) (lf 17046683655)) (node (lf 99517145063587) (lf 5167996997) (lf 1892567) (lf 12483035194)) (node (lf 12819243183) (lf 66526426882073) (lf 3326221) (lf 136355146301546))) (node (node (lf 1695879) (lf 103366643761306) (lf 130307766132901) (lf 3408231)) (node (lf 120409073868947) (lf 112713432342723) (lf 139104127639725) (lf 117657945423896)) (node (lf 56628540203047) (lf 7449862223) (lf 8255135803) (lf 128656283091016)) (node (lf 1482805) (lf 977398781112287384) (lf 3211553) (lf 1482805))) (node (node (lf 84672462880915) (lf 106115557138589) (lf 66528037642343) (lf 3539315)) (node (lf 14832607389) (lf 98531217785703672605851654) (lf 140203773485231) (lf 139649252048936)) (node (lf 8560118009301034123428) (lf 5704933395) (lf 8523817057) (lf 125358687682646)) (node (lf 34638441930791) (lf 51133398294605) (lf 3424567) (lf 34638441930791)))) (node (node (node (lf 565253) (lf 66524816023605) (lf 53332690034719) (lf 3178833)) (node (lf 47832447049751) (lf 106115691372703) (lf 136904835670185) (lf 1089648)) (node (lf 87650737709102135901454371) (lf 58829979607107) (lf 8389566549) (lf 117659958689846)) (node (lf 15906250925) (lf 12617969311018801217558) (lf 3350935) (lf 16912449632))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 6778806339) (lf 3490139)) (node (lf 7969822190145161576584) (lf 5033730115) (lf 62129722712165) (lf 1187936)) (node (lf 99517413531813) (lf 14832738507) (lf 13872496542763149099064) (lf 139650460008506)) (node (lf 12819226791) (lf 66526426865689) (lf 3260687) (lf 16912449648))) (node (node (lf 927837191354318982) (lf 33539064504365) (lf 127558718357668) (lf 3539303)) (node (lf 1946378261) (lf 117111747322053) (lf 1135037413930598572) (lf 128653061865496)) (node (lf 100617059377319) (lf 16040730831) (lf 16980476092) (lf 117661971955796)) (node (lf 93091568025198314593337380) (lf 104576584825608357357961242) (lf 3326245) (lf 93091568025198314593337380))) (node (node (lf 46732801155093) (lf 139100905971885) (lf 66527500754985) (lf 3424633)) (node (lf 4228112407) (lf 118211393167559) (lf 7584161873) (lf 109963242962996)) (node (lf 25841543503907) (lf 6107586579) (lf 8389599345) (lf 136353804124246)) (node (lf 11437260579666835947558) (lf 105181121531399715726917660) (lf 3391803) (lf 11437260579666835947558))))) (node (node (node (node (lf 1597573) (lf 855785096552431766) (lf 139103053766813) (lf 3195205)) (node (lf 117110136283283) (lf 35738356244535) (lf 66527500738601) (lf 3187075)) (node (lf 12819095707) (lf 99135754527523827993837576) (lf 1007715) (lf 125356405981236)) (node (lf 129205167055019) (lf 102762974726248130400632852) (lf 8121098337) (lf 126458467762266))) (node (node (lf 73735) (lf 101717107974297) (lf 52232909938719) (lf 3473749)) (node (lf 7896026205551422750854) (lf 140200551866527) (lf 1925227) (lf 1187975)) (node (lf 55528088969251) (lf 129206509461699) (lf 2089209) (lf 12214730806)) (node (lf 4228259887) (lf 66526426882133) (lf 3547567) (lf 136354743648356))) (node (node (lf 1679517) (lf 1531963) (lf 7181459523) (lf 3514795)) (node (lf 50031738724379) (lf 46734143692867) (lf 68727060930661) (lf 17046683665)) (node (lf 1368103) (lf 14832738501) (lf 8389615723) (lf 12885819456)) (node (lf 797232803100295312) (lf 119311441666201) (lf 3408153) (lf 797232803100295312))) (node (node (lf 1319057) (lf 106115557187757) (lf 13208337187768711561254) (lf 3285391)) (node (lf 12684861595) (lf 8412634141899923931268) (lf 69826572574823) (lf 100066832859176)) (node (lf 1384489) (lf 53331750412361) (lf 8523735103) (lf 128657088397396)) (node (lf 103366442524836) (lf 122060556427418) (lf 3375413) (lf 103366442524836)))) (node (node (node (lf 1335443) (lf 31339772813337) (lf 995415378645057692) (lf 3342663)) (node (lf 117110136348821) (lf 69823216705591) (lf 128108608659657) (lf 3408255)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 811059) (lf 136351522422836)) (node (lf 1417261) (lf 120960776315028) (lf 3162371) (lf 138553095848026))) (node (node (lf 1122439) (lf 136901614297241) (lf 1144036915261587614) (lf 3408215)) (node (lf 88520954929301) (lf 7121298999747529801888) (lf 130307900137643) (lf 1106032)) (node (lf 55528894341157) (lf 1053955576194228418) (lf 2089191) (lf 116560715481146)) (node (lf 7449600047) (lf 53332287348761) (lf 3178765) (lf 136354877866086))) (node (node (lf 9961593105864873607174) (lf 104466222637226) (lf 107598382910851810972958756) (lf 3506533)) (node (lf 102814874558611) (lf 55531042086981) (lf 130307900350669) (lf 100065759117336)) (node (lf 30239724199971) (lf 5302214727) (lf 8523833403) (lf 117661166649416)) (node (lf 3557187603) (lf 136903762026649) (lf 3277083) (lf 3557187603))) (node (node (lf 82814444134824463330082835) (lf 139100906021037) (lf 66527500755045) (lf 3424627)) (node (lf 14832378013) (lf 56630687883331) (lf 61030076833871) (lf 125355600674856)) (node (lf 97318121824421) (lf 114912791199888) (lf 8523849841) (lf 139652204838996)) (node (lf 846777897163456660) (lf 53332555817045) (lf 3522869) (lf 846777897163456660)))) (node (node (node (lf 73733) (lf 66524279136297) (lf 53332690034775) (lf 3195211)) (node (lf 1237015) (lf 106115691405471) (lf 136904835899593) (lf 786437)) (node (lf 106113677893785) (lf 1663051) (lf 8121131109) (lf 105565330604086)) (node (lf 12684992683) (lf 47834326425623) (lf 3227907) (lf 15704342624))) (node (node (lf 1122313) (lf 101716973658265) (lf 106389051217826615441096736) (lf 3359067)) (node (lf 119309428007061) (lf 869299194036617376) (lf 129758144315562) (lf 17046757502)) (node (lf 125905424130211) (lf 5436448837) (lf 1892535) (lf 128655343566906)) (node (lf 16040468655) (lf 53332287332425) (lf 3162383) (lf 138554169589866))) (node (node (lf 1433759) (lf 104466155389082) (lf 130307497435301) (lf 3424615)) (node (lf 837756402579759250) (lf 117111478853827) (lf 139104127590605) (lf 10201333784)) (node (lf 96218610196643) (lf 14027448523) (lf 2072701) (lf 13422690376)) (node (lf 33538930286629) (lf 1117012018962530456) (lf 3277089) (lf 33538930286629))) (node (node (lf 1220629) (lf 139101174472885) (lf 62129454243913) (lf 3252619)) (node (lf 2080595991) (lf 113812943986883) (lf 1076488969238724782) (lf 100067638165556)) (node (lf 8560118005452542083208) (lf 6107619411) (lf 8523751521) (lf 126458199326806)) (node (lf 34638441930775) (lf 51133398294557) (lf 3473719) (lf 34638441930775)))) (node (node (node (lf 1122437) (lf 66524279119913) (lf 69825498701911) (lf 3211601)) (node (lf 87421443301523) (lf 140200686117047) (lf 1117020816129425608) (lf 16643981317)) (node (lf 11208532131) (lf 12175256455500821782594) (lf 8389566517) (lf 12214599734)) (node (lf 12684992677) (lf 12617996332616565440534) (lf 3416479) (lf 17046683744))) (node (node (lf 6198790635083801870468) (lf 136902151184553) (lf 6778806307) (lf 3342685)) (node (lf 7969822190145161560200) (lf 13356277955) (lf 68727060930667) (lf 917521)) (node (lf 125906229469349) (lf 15906480331) (lf 16712016057) (lf 119859653066816)) (node (lf 16040583343) (lf 66526963769417) (lf 3326223) (lf 17046683760))) (node (node (lf 139273) (lf 33539064504349) (lf 129757741613220) (lf 3359083)) (node (lf 6241361941) (lf 125907840344261) (lf 1067481769849749676) (lf 10201464856)) (node (lf 127005338443943) (lf 14966972619) (lf 16980345020) (lf 119860995244116)) (node (lf 93091568025198314593337364) (lf 104576584825608357357895706) (lf 3375401) (lf 93091568025198314593337364))) (node (node (lf 46732801187861) (lf 139100905971869) (lf 57731273269289) (lf 3449251)) (node (lf 10805829787) (lf 127007486189767) (lf 1007733) (lf 116560312827956)) (node (lf 58827831877675) (lf 1744981) (lf 8389599329) (lf 138552827412566)) (node (lf 11437260579666835947542) (lf 121510733455565) (lf 3440955) (lf 11437260579666835947542))))))
set_option maxRecDepth 524288 in
private def p2223141 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x214629385310ef9213e21c843b0f55213607383e88b6f1a1c2db484b83c60772197c2c1065d1fee23187fb089520b6289882d0731212601080250725211e0e581dc8c2711b416683050c260e12422c1c907d51896236844a8c2b19fc31245f98bf218522fdc6050bf5210e11e82ae90830e6423187eb854e18ca314c6290fd6077a41fc4bd107520f641781fe907710ec2264491892211620fdc1fb08d120e60ff832903f916ee2dd804e901b0bb41ce46c18d7a1b043628527101919163238644906f023405f483589c61104231483380ee0b141c847ff8a4604b42b545f18ffe17c2418c14d08c9167e0a6851308ca167c33645f58cfe17d232bc67f0cad20be31a85f98c8e17e2416c62f0d1619b2415c37105da0b341cc824d07091ff63fe881e9053149440b482781320e6a410c82103bd2096166838490470dc41c248218c5a179a40fc371070d207627684649037053423348198a2e10ec25e84810895164e34485928b6316c402745af8b5e010a360c6c10b0e1af240bc3710b2301f41c3458f8b22163a40ac2ed0731204e166844b0c4e0e12408c17f03060f741ed80c701960c7418c87e082c305840bc464d84f61932196c32b0659203e1a382e49017201c26b84d91015203636085770d91202e0df804b101309ec2af48078ab6157413c81bf880e06fa402c27703d1200e0d0804a82af055c0bb4801833e012a3ffc68d0c9118c633f86308ffb09341cc462d8d1a18b23fdc5b90c9118062de86670c0116fe17684628b3b013c2ce85be8bcb09dc2af45a78b4e1792229c43908c5113e227850108a51fe60de805c8bd31a2c2f4464b8d16192a2e4c6470b9119f616e838c8b43168433e45e384d609422d1c5a30bc51fde2af855d0812102c3fac4d900951fce3ee85e684cb0a6413247f18c9611942cfc59f0ca917be2d385ee8c9b09e402545a58b4a18a2313c64d0cd2189a3f7c1e10c521fae32385ec8c27184c311c68b0c45078e25685ea83b7076c28281e28fd3169430a47db899a15723ecc2f107320d5423147d18ad218c433f86908cbf0ddc21182f10731196613b855c8ca7146c29e45b98d1a194a2d4c347009515ae21c844c86570cf419544b9887612f425540d18d1a197a067c0cf0f2e152c3cf85470f3a1f6406844af89c61e52195c33f0ab5034606880cf0f2e151c3f540d1819e1e5c2a3879d0aa21e0c20286bd0d32101c025826f06560344127432b819e1e5c2a587db0f3d0ca604e809b030d0c8e2fb82a78cd219620c3c15302aa06163e8800081a306642ae40cf830e1e7406780d1095e061435e8699054e09c4025833d0ab50a9e06780d1095e061c2ae879c830f034406781870312061435e86ab0d3215142a4879f0f060cac1948323002a017402584b901aa0a9c07a825089730344067818703121af435586990a8a15243cf878306561fbc00a80d507cd12b62d1864c87d702640ff43658a1213fc16683a507090a960a681fc849b16a431640d1819e061c0c286bd0d561a64152824d0f3e15142a6879d0f06034c068805d0fae012c258840506ca0f92126c2a5019e061c0c286bd0d561a64126879d0a921e0c06980d10fde16e402583e5069612c2126c24d0abe0a9435e869901d21f5c126855c854b12b415283eb0f0615343cf87db0ad912b6067824d054a0fac3c18549095a1e72152c24d019e061c0c282a50f06153425c879e895b12b42ae44b98ad60942152c6bd0d561a641f487ef0f3e15143ce82a5080e012a126c0cf030e1af4355824d09721e7c3f4879d0a921e0c1f587ef885610a402e47e989721e7c3ecc26b0e821f643cc45a98b5218823efc001025e1f7a25cc0cf049a061435e86990a8a15343ce878304e2012c152c40507d106fe202804a819f033c12a86ab0d7a06fc3cf87e90b7212e425980cf0d321f9c3ce85490f060ca402e82a504ad1fa60df879f019e0a9c12b47e784e21f5a3f2c27104de012a0dfc0cf0d7a1a642a2879d037e09542a2879d04e21f9a0dfc4b70fae09c412a40cf8d7a1aac34c80cf01ce06fc06987e50b721e7c2a287e70f3a1f5c25b47e5896612e40d1833f009506fe06780e70d7a1a643c187e90a921f92067c6bd0d3206fc06a80cf0f061524193879c8fdb1d042c48798864f1f5c2ae41bf8d321aac35e824f020e06fc25984b9067e0c9c00a87ed01a20ca4025805d034206f409147ed8f0603642a480e90fd7157c3ce43278d7a1aac19583270f0601742a682a50f3d06fe08386bd0d561a640df805d09e60d843cf84b70a8a15343ce878301a21f5a3f4c7830a921e7425b86bd0d32039c137804b067a1e0c2a4855b0f391f9e35e86990a8a15343ce878304de0c8c02545b989ea13cc02e45b18b72165602185950b611f963eb879c8fc7138c232458f8b1e00023f0c0010fbf010c2c786870b5d1f7634685f08fb71e6414c87410fb31624293879a8faf1354269804a84cb099412847d58a3607723e9c2cd0ea10c9617b832505851f4602785930d1216e23e7c5b9009d1f3616084b08f97021c1c84717826a07aa10ec21d0e2d0efe3e58773077e1d3a3e5c3ad07621d4237dc2150e2e087437b42158422085437d47c98f921e9c3d7846d0f751f263e487a108ea1e923e4c46f09021eb23e3c7c70f921d741d687608f930ee41d387728f8f1dac3be83a30f35) (q (ReplayFast.packedGroup 6 0xa02448c485107f04b441f488f895a16623fac4d70fe916ae2db80178b56005a446c4410bf90fd61fa8384910701f41c447cd85c211620a4c445029211921e1c88306090b963e682e4834f0f0c1c6416d834e05b2445c401071d222622d845f092e0b92443c52d0e4d22161bc8398910718b4308488186e20e6243fc35900d521f622f8613096d175e3da843b0f4d013e089804f0bad21ee0728073004121e6266845e88a310e4239845090ef002c02f487585c20e32439c37500f60e1a432c2a70b310d4e1a983988ccf10042ad855f0cce200a42dc70d09ce1c22426c3ed04b2157a425c55f0aba13640df4849883e204a41ec79909ca1e5a2d6c07f00f616bc1b7858f0b5a052400b816a90671f6c26684970ab6116c0cf81be9057206c3eb8806903b0dc43c041ad8b36192422641a9835206b40b447798a561de240dc4071011204e1b8839a90230dc42d9480f820a0ad2333c27b0c9a0cac1a483e90cce0e4a401c55f107a156a3ffc4010abe156c0d1884910b61ffc26684d70096039c07883e907260d7c19747ff8802157c2ad81a31092216c3ff80f100960cac1f4866780e6199a3ffc1a3080221241c7839307960d240a2804b058221323fdc44503090fe61fd83f90b290e060f0850d070211423f7c07d0fde16461dd85908d8b0df419d466d8c9617a4228883303c1111e22385ff86f617f21b0c14b029206120a1c45d08b206840a142db899a0b6c42c855a865b053433640c986fa0dec064818485b713642ae819f032e117c25984b705b60d8419642498bfe18ec18082488d6f13342ad855d08b20d1c359c0f5081d1abe3578761074a1d42357c3a307561d32355c4cd08b6156c2ae819f10b11a9e17688408d3b117422c863d09ae200a349c8270e4d1a3635086c50ba21ed2345c2870e95174633f840b08121f5c326855c81a31744068830109551a262a785550f2119fe2ad855f04f61f5a33bc3ed0976156a000c43f087a10e40168385103e0b3403d80810002183a33ac3f9059e0e12339c673042e087c37b46738dca0844373461784b6185a338c54f0a9a1cca1b1c3630ce21e0c21287728ce3106c20f877086c71e7c3c084170f210d6e1ad8363062519be2a485470f1119b6220881c8cd7138c25446678212035a323c7b90f5210ec225430986d200e418446398f521bd43d8872b0872206a31bc2dd06190ed61da8636895f12bc3cb4065890a122c3d3401f80ca007a1dac6390ee60ed436b463d872203cc1c64639875a0f0436a4087801e021a31bc79b0efa0ebc37046358e0a1c041d6870e872f17f423383970401184e0908612810f021c0f581e9033e008a30bc1cb043604b40ee4613832a050a301c12b0ad50bce23982f285a7148416942d1874a0b4200ac69d0029178e34c863480bf1a8430b405d8d4a184a01fc2930bc500be3498602803f007c0174027803e00fa00bc05f004e005a006c00d00b9002e005805c8013002402e40158d5e005231ac6ab0029185e35980148c271adc00a46038d4e0052029c053002901460288014806700cc00a405580aa0052018c0310029010e30180428003180c00045dd8c061772027c667009d0dae333836a867719dc19d45ad8cee16b2302c6890c2d171634485c48b6719fc2d9411d8cfe04722fec68b0cd9176e34586388bb31a2c2fe459b8d1a166a2e8c68d0c6d165e302859680df181403745cb8c0a172a2e0c6470c7916f632386348a2719d428945b58ce6144a2d9c66f0a25166e33585128b3319c4289411d8bb204722cbc5db023903862e880e080df1704037404f8b7a013a021c5b500850dbe2d980428003166c000436b8b32000219dc59700010ca61a5804a8603154c40842f58a42184a148c4e705210bce291884a85d310e43fd42d388e2204a014c0290651061e015818685a3148441541c784862192098c4730ffd044e03081128233006c0984091805a0bca040c02d05e9007600e82d2807700741684017802e00ea031c06306d5010600c8080804b00944074035806a0c02017c02f008101ae035836e8043008404840938042024a04ac021012901a603481c6807f00bc01f406780ce04620b1c03302c5029e01880a685cb0094172416580660592173c02505d1051601282e68047008c0a241438046050a071c06701c50cbe19d832e8cd300f405e40ff81fe0a6443046658cd21992433c03d017d198634586608d2b133c258833b08b116de2db804e81ff1d8434a80fe8d7306640c641af835e06b40fe4695847e1da434a86b910ce09ac2ae855f05620acc0ce834b01de012a438c4390ec5164e2c9800090df1dbc436c5770ec103fe07f876a90d7096403b81de8c0f1a24303486984d61572433c76d0b021d8205cc03d0171219601e83d1017918060a9844508c90a4627484eb009e180414848638ec203fe2c3876881c703fc07181188d0f1a1c23148618ede1d842bb876890bf0ebc3b0475f86ee1d7a343c50d0739137616f845889b7136c02484dc8c171a1c305485d808e011426f485b8802157c41ec3e707ca068c073832b009514162828503013220f404c83b30739216620584090095215e1d18822902710e440942138426074414381fc8cdb19b428947f980661fe2412c3b706e6209238ac1cb03921c5242ac5250a461d8a425c12d10961ffa429c6b300b9) (ReplayFast.packedGroup 6 0xcea0b5c08d03d104e63f58466815b0bbc1788184815709f413f804a807315742ad827d04fe16a201bc5290f6214b4395852b0f0214fc10486c90d4a072401b82c5027200e4371824304821bd43a5814d01561dbc1b88525015a1ea40b5875b05be07043dc844103b61fd43df8479113a19542fe85510f22212c2a982710e79076e2ae855b08b603d440041c190661ada0b5c76f058a0c0c176847f02d6119c234844109c21ee434a84cd05c905ae1d283710caa196c31187e90b7a208c182839908621e7a055c7b10e561bd40a682c503921b2435281dd0f220ddc05580ad0f521aac17087b90eb611042a882ed08fe17f432a8466815705340e486c90d4a1404291816b0f521d6c176847f08ce19742fd81c103f900e609c80370a521ec4296872b0a561e0429f854104121b2435280390e9602ac291852502d61ea43b7875b05da14140e0c2870e7a08bc3fb40ab81320b140e481db048a1dbc1b883a900fa07041c486210c561f742e581ff055a02aa122c7a908720b1436486a503ba1e441bb82450e7a08bc2ae855f097621643df84d508da1ee43238551111d08be1378271045d0916143868903fe17ec289422f90b2012c1a4855a83bb1ffc200855f0ab609bc13883490095076e04c82c503921b2435281db0ede1aac17082e30f721d6c22082ed076607741bb87910ffe1f9442541dd8d921a941ce862f0bd217f42a88791109621ac44541db8132072436486a506e20ea403e81c10712096412d86210aba157c39e87dd0fea03a40ff828504a100e629587810a5a1cac04c8139006e0b140e485290f62082436486a5047e00e437a875b029a08042f9862302d602b43d4880b05c21e443cf876f06e60fbc2c8416b8a4614940ee87a882731f143df81db02d617cc3e2852d0e56072429487b10a561e0410486e3013208040a686f5047e04e43a541dd85c21dba0b5c16b0f521f1428f8037058a14ac3c0862303ba1b8c09c874b00721d6c170876f06e20ea444141dd8f7e1f140edc241107d00e629587810a521ec41768037058a14b439581c90412090411f86e30dea02641d9814d08fe00e410085f9060d07061b883a900fa18a41c4416b8f8a1efc263826082870afc01a41398b0a1e7a056c7b10872112439581c90d8e1ad437a814d025a11cc22886490ca216e43ee85a70c721194100816b05da0bc40d7809d013216aa01bc52d0e5607240ea85290f6214fc10480370f8a172428f824304821bd43a5814d03b6098c0ee85e70fba07f414282870e7a02b43d482f3098e1efa056c45d028604e4309824f04ae039c14140378a5a1cac0e485290f6214ac3c0853f0a82082434e80ad0dea05340ed80370e7a070425d822f0abe09143d482f30262096c324874b0fba090410080990dc5091636486a509b21f6c42588590f721e4434487bf0ede11041b985fd08f2138c32a8464845f12ec0a681c90d921a9412c81dd05e6179c3d487dd0fea07f413d868a83831bd40ed87b10e5605340e4855d08b209643d481dd08e617ac2d182a702d622a431c40378a7e02b437a81db0a521ec4296872b029a150434e81c903aa14ac3c082090d921b1c35a86a50d4600dc2ae855b10d2116412c826f04e20fb43a582450f5207740df8859009602a423985eb0bda1e7c1b1876f0666168c2d283a310ae0b440b4881f059207042d64037815a1bd4296872b039214a43d882090d921a9425d803704b209c417987f50f5100de05685410a7e1a740ea85290f6214ac3c0852d04121b24352855f006e0a443b787a90c7a21ec19387bf045e1ee2056c5290f6214b4395852b0f0214fc2a08209047e090c056874a806f0fb425d83710e5607240ea87b10d921a9437a814d03b60a443d4843908e604c4324864f0ca216e42cd85a50b4e18e41b2816b05d600da148c45d0fea184c074825483b7049409688ac815b1a740e481d50d921a9437180991156076c39e88170b8e17cc0ff828505221dbc1d480ad01560ab40ef48178dc622ac0ea86c90d4a188c2f481df04b215742af83ed10f61dbc1d4881690f70e4442c887b0332095234ec6c90d4a148c29287a90d3a1dba0edc1c9050e096c0ff85f30bd2077c0ed8523024a22b622e87a88b93150437188ab0a561e04296872b013207240ea85290f6214fc10487c50b92179c05687dd0ede08040ff83910c7a0534142887b0dea08fc456874b050e1cf2456c25104ae065c14145c98a3e14b439581c90a7e08240f081df024a098c22e874b0f5208fc09686f4815b0ea41b885e70bda18b42e4839d015a22a617582ed006f00dc188875a85230e441c6887b10b209440cb825684c314b439585290f62082436386b504c20a4445448ab80ee01f41c8876e85230724236843902620bcc0a6864904c616e43ee8465040207f407e829084c309843898235107d0986296872b03a214a43d8820904c20bcc454c6f5047e20fe2c1874a845f138c236843b0476090c11787130dea1cac41f87f1829a1fc235cc25104aa06e435c48a7827e116a452c5230876223c41f403b866a00ea451c0cf0aaa1cd2450c88f08951af635e800b0012178a3efc1290fbd073621f81cd0bf906ae0ff81ab0401227e24d803d062122763dc87b10fc711043f1489b8016003401843dd86e60f7244cc3a71025225e24086ee912b16942da48938346))) (q (q (ReplayFast.packedGroup 6 0x200e20480aa900309dc0f3855d0bca06841a584de8fff1dec083c5870ee5036612a810701b109a61348267009509c6138826f00951fe62af855b04e217422d8c3190b611b063cd83ef0f191936360864c8c071b04301462b8d8218aa001c6c10005077636081dc81571b0405545d18d8217420e0c6c103810c9e36083268b971b042e541db8d82076a2e4c6c10b91171e36085c68b5b1b043ff45ab8d8216b22d4c6c10b55169e36085a88b3f1b042d342db8d820b6a005c6c1001500263608008801b1b0400645418d82167a29fc6c10a811416360853e837f1b040df40278d82009a025c6c10095133e360850488a31b04267440384aa093c0838450832711bc28d812f0ad6064c3ea43ff8d82100c1ff804a8fef0ddc20b8814878b0f141c840ed81da05aa3f7c3b110191d0e36080ab0aba06840f6442b8d82003443b44298d8210a421588528e5b105c42846298d8204fc453845d069218a22dcc5b90fba01e428782008aff068c0d081ee8afb022411981e88a17142c2be857f0f31142e3cd85810f75141e3e285770f390fae1d58814848f091c3e285490f21091e2a2854d0f1d08963de85450f7d062636085eb0fea1cb426685590a0a135407480f30816091c3f7825104aa033c0f68209031204940118191044a08c411b83eb0a0e161c3df854d0f15141e3c6854d0f850fae14280cf099a12ec1f5852f0f910fae28384ff0a620fac22687a70b161d0a1f5c4ad0d0219243ee850b09fe1f1c29e87290efa0fac37042478bd6091c3fa86710fee1cd439e85270b0e1cea0c5c4b7096206ec0c5472d848e157413685eb0fea1cd413b872d0b1a1fda123c5550bd61fd434482470fee1e0c2c385270f191fde39c85550f151fd63608405080e02ac19345eb8d8217ac2ad47ef8d8209b4193855f0fd703cc0f447e98d820b8443a845908ba18f41a581a100950f8638983078e1a030e2bb870480f3053423f846680df16542c98079018601ba10cc2190ded04660a68153023103ee1f083db01f60c1a3f3c5870e091f9604f805082b7056c0bb47e18bfa1a3c2b447df86e20e9416947d78df2074437b46e78416086c373447188e211b43ab45e38d8200242f146c98aa21b1643288348d570dc41d1882d0a260bc417785fb10710f0e1d1837108da0bb416683690786205201ac03505cf0c44189834105cd0d8609683608cdb00f40bd4639807a05e2000c37100010b9623c82e480c3072403044c5841e2112117c4c5045d10462918890881b1034023841080031404000412b8a4619b200dc01b025502b601680ac86c314943f7428380560d8203ec52505050186107807c809f01840274591887618e2117c523045d073629181cc888f14942c843a78aa2111a148c47705210afe1d382be8c2f149443942bd8a46185a14dc229053500ee15e803a806f149c01b405f8242017a353c31106b20c52352c6c10ff11a8e135855e8d43023434ec23703d5078e0f188468d3308dc1e6808d10cd1a5600982e68d1710e423246878746212233fc377084a20521aac2ed0d0d0d4e1aa835281ab035412a466781aa0fa21d9c4770765194605f80bd00e2029a327c08d071d050e18981430629193613d85048c8f09b41274639897a12a2314c1eb03ce03c4314462b83d6079c22d845d01e20d24314c1a30095184e1d4882887670ecc3534603869603d4025437b86f61b122fcc26f0ab917b62fe867b0ca517ae282827f0abd0f9e28084ff09820c6425440d18aa2034212bc25707cd098e0e4852304c500860788020857715542fe403985762212001c0030071077600181dc8157000c05545e38006226a2e8c0030fe9070600181c0864f000c19345cb800617420edc00303b5172600188028b8f000c42545ad800620aa2d5c003100d16a600186668b4f000c33f42db80060b6a029c00300a5014600180508063000c018405580060152019c0030065167e00188588a83000c405453f800619320dfc003037d012e001804a8a0b000c3eb44cf80061f9a122c0f501d2094a02fc195031500be001827700a6017c017823100d206742ae402f80be09dc2f28003005e079c0f4819b01e62164122809280bf09dc2af800304ee017c01784cf064e15743fa834b09be06840f3405f80be0052268c67b0a79133e00a8277099e0ae402fc23500bd133e13b80ef0abd1216077806688a303a406c405f80be161c2f141a981e606460f481ed0472008a095c2cf05921f7a093c4390256049c0d48190873b0e741a8839a824f15ac301812683230d843e78169032216520d4c14b03521192095c12b024f049c3f0443186ee105c1cc436586ee105c1cd435f8752209a19cc07b00dd0cde05d80bf06530404053431f8aa211042da430780da0332060c0c104a1098e21c882c8007000c1314305857a0c7a179c09d0735001e2c38014800b121445240038006149c3504003800e001400180150b0e1a62172c4e30882167a0dbc1b700d10afe28c881e855b0cdc19c88228537057414d820685130a240fe429185da20d203ec52506e20ea403e8821104d098e13186a4850f0c4443f831484c71a6400380050006098a141c3a306e2209c126859084c715dc00a42618882210212bc35f07d109160f481e70aba157c04481a1065108be097883a83831344267804a830b053422182010136) (ReplayFast.packedGroup 6 0x16ac3a4411987d216ac08c406f83a210e41b885990a26228415382cf0592118c232860105e20554014806f0f9d041e1458305020e22b4250430588021722083c28b067e11ac1ec849f093614c42b887150782041c34f86b10d861cec3d787b50ed61df43d387bb0f36154c1b884bd0a661ca40e885990bfa034c45082a70cca18bc17882ef059e1f8c335815500520c141cd861b08421672083c531117e0fa408c810710650fa62c4858b0f3104664358740820f12e42a985710a6620fc08c810707d122fe39c85870e69046625c8553023112e63d985870f2d04662b883d907d2161c3cb8793097a04621f4c8b30f4a19ec122870d07d2179208cc1d10f321e5c3c9876109c60dc42cc859b1142034c25682a70cca19e416782f10ad61f8c33584b9048a0c140bf8118893f0a2c456849e87fb135c202855a81bf037c1fe45dd841a1c3a08cc61b0bba046245ec2a105460952408c8110ef922ee3d682138e8e1c9c10986f084b71d1c12d870c89ef016402b84f68cd71104335471184621c42459c84b11661c9a45cc1c5055d22d645a87ae916f154c45948b584261ca238dc5530e3522ce0e885fc872f19e43ee8681054e19ec10b814d03a20e5a3b1c7530f421d8c43d8774878314c43e342b7847a0ada19fc8770ae6224206bc4010abe156c13680ab06920cfc06b8392803710e42b5801b08950ef61e083bd0ec122c60df81c50561212610887268feb06f415843e9846209dc1f481be8dab1fd42f5463f9076203c42486d487fb010c31f83fc901f0f34327410f821e203a196c1c90a9610e4096820d065a0e0432a471b8396166a35ec00d0d790e0632585e9070217f20b9c231027a05ca276c73503961c12016c0ab0ac100ae016802b08cd0d56050803084cf110c23141fb87620bb40fd835482db1bfc108871a8297052c0b6424f84ce0664127442b829a0cb40e4832305110c96192805484ab002421541b989da21020c6c25104aa06e40c648af815602da42ac4390b7d1d163cb858d0e8915d642a86ff0a421c1a2b9c5730ae922b629f88ab90161fb63f6858b10d7161c3a3471590d61c543b5487b86e22052357c87b0d5d214e3d4881d8aee1e4a091c52d024520663df86f50e560724172476d8e321c7205bc1ed016e079a3a7c28f0e3d1abe3b6876e843b1abc3a7821d0eb9024e0f681e70476024a109c14d0425101e20387c28faf20743b7474d8eee209c36d46cb85ca1b2a38cc719102a1c8a1f5c7650eba1d841f5874c8a2b214c28a87c08f570744394407180e200c238ac5170ec51b3e40c8796837712c40dd84b68443084411086ce87d304f40f343e58f4e148c38740d787ca035c1f441098e2a1f5a06bc10901ad0ca63cd86e107761daa043c0bf010e0ca405d44e59156139c27287aa91571eb427687b29153149c28348a78e42084438348a58a7e1d2a44ec53f0a0d1d2e3a5889b8af61e642bc87408af715dc2bd87468e971e7c3df858d0e9522463dd85770f35089e0f681e7044e024a447c0f301ea07b237cc0590df1222e28d85190dfd22160e882e4910710041454711901a07a2384c22303d11be602d82a88def146c28b87068a8b1cf43dc876f0f7e1bd438987b10f021cac0e585448dcb1c0438686f90dee1c2c37f86e50e221c221d4c3a90a0d21ee43d876e90ff1e643ca87970e3e0854376487b8eb60e943c0476d8f721d6c3df87810f620bb41b8844109c6210228ac5190a2a1db22c2c72b04221c4a174c2ed05d10cbe19787470b0a1e6210ec3b70ee508560a687e284170854394820b0e91085610a821c8aeb15d43cc48778f7e1e7c2c387c290e71f142a387be90d7148428c87a690bf217c2a7854b0e6d217e39e85530f7121661b8800481af01cc06b471183a215161b882e48a3f151428a851f0e1d15163e0851b0e21142e285854490a7145428e876a8a8b15143e240e5893a0a2a06bc0e501ad03ae38985770e1902f61df87590efa0eac3cd4095817602f40758094909f1104232484b8ed20dc43bd47678ece11043b245078ade141a3cec80d0446079a2a2c5450a961eda36ac23302d51b163df877b083e1e62130c77b0f7e1eb43d9816309da09820b1c7ad05da1d5a091c1630245141e28387bc8ae3213c3d184410f4115be2b787bf0ae21e622b7c56f0a8d160e3cf876f07461e022a3c5810f3d142e2a285470f71101e3be841f0f3508de0f381ed046e024a1d4c52705150cbe2c185810e810a36146832f10be1b4a197c3a307521b5a146c7730eba0eec36a428b8a161ef43e085870f39061e0c381fc84570a2c14687ce83df04fc11881ee80bb002c02e40d388821b1201fc1bf04f2101c01f829301a60ac415a822b00cd095e28b853c81cf10042e3855b099a174407380f104ae0fa4197839282b704d40ad4849868e2032423c377082e0eb41cc4845827a07ba41fc7270b0e1c7a41dc08d0789123e24787e890731bb4245879890671e542c387ac9057156c2af827b0ba120a61f7844680bb0024006805c800f0024005800690430d2c0254253833601a2122c46f042214f20d8c3711059038e1a581b1056a0ac4077824100960664071825283630d2c0ce804b048a06c4034481f847e0ac415981c501de012a40bc08903d1203613a82730095202e3dd87490b1a1e6a399c5530aa21cca403c55d0ab6)) (q (ReplayFast.packedGroup 6 0xd8437140958d4616a40df819d007e09ac0cc80d503420ac415c8297052a029c242805d07a206ec2a1809502460c2c19240618aea107c08682410aee1c3439380610dbd0436135857105620ae4142829700ce15dc3d687b30a961a6c35686bf0e1a107c219810d039206ec378820d0d5510ce2bb87268853149c3a085ab0a0d0dd6293889d0e810c261b887fc84cf12640d9c2390c51069624b81a4831f0bbc13340ab85da0c22037c8910f85001621483750f8e0014387877d0e7610cc037872904460a2c2f282770156079a037c7af0f4e10e438a876b06e21e6c35886c30d3e074414585e50b5616a43dd87c9037e1ed425d818f0aa6138c03785fd084202742e4417b82f605dc0d981648853202c1bac0050e820dd445484158a7e16ac2df43758e0a1c3429385770e2506961e88542821b1e94290810c820f07441828826800b00143d7810708721b2421987a6820f00143e3879b0e761dac08386c9034a1f0c2bb87ba834b072c3be841508520a2c29f84830f921eec3d381a506e214943d786b10d861a7c2da859b105a16942de864905e2204c1ba87cf013a14cc39446c9800a202a33bc7a9099a1ee2309c0370a85001600287410c2622a230dc82f0989184e29f85ab0ae1001600287950a4e13e63d885770f59001608387410a4e00140e3c7810ee606c62bb877a800b149c00281058e721cd42bb873c800b11c41b885250a4e10540ea83d9039613e428385570a7e16ac2d4885f097617f42cc862f095a1fdc0d881050aee1e4c00281c6820b1ea43ad8005820a00120d8c52503621e9408281310de113e60e583710a4a0a3428385ab10be16cc2fe86910c5e14b42c583e9059a15a42bb874e88e3149c430444b8aee1dba217c77f0b021dea1adc6130dc50b3637188270e55071e236875110aa1fdc16684f90c5e192c312410d8f4a11c4225410587a200f424e835b085e043408281c68b9318bc409444b8f4a1d5c16687f705a2112c317406180c2213403e444b8c9619dc225457d868a01aa1bcc37905de20b21fdc6650b31041e08387af07f610e43d3861b086714fc14543fb820e1f1c3cd877d0ed60dc4292873b0f5e1b0c34f861b0f7615dc14588770a661c8c2be853f02321ca432486210c5e19543e487b507f21f6441a87e30b920bbc014861708660e6a1fcc52500fe0fec1c343758a4a0dd419c859507f21ade03f83868afb072c2fe84838aa61b9219cc4cb025e15aa037c52100dd037e29080de830b11140c241fb88f607ea17ac37105e9091628b824481c7038c434427584ea15f210ac479042907fe0e78338837712741e881ba830f07fc04e809b030d049e239812681bf120c06f42498aa20922091c5290245006e291801a8703148c1c0439788fa0e5a2acc4410d910bd61db82f48857180c458421b843610aa071c55901c519d602487428b7305342dc43758a4219d219cc37506710b6e16d86b68fef0e9443d4173838a05ca1f4c46107d111be1b9882884af11bc12b47f387561fda3f5c4010719082e0ea820a8e9b088c40246038346180a391c71b0dcb16ac3da41518b2a16bc3e781510b1d19b611e866c8d2701fc1fd82be82a313ac0a884648c37041c40545c98a4a1eec3d786c30d621f243d384bd003513b62788155109d041e454852709da041a2c5c28d10961dec36f86c50d25153e3d28521116515163a6872282eb1dbc30d87be820f14b408385c91151041e29388a9114a22a42028527020e162c0ba823b015622bc2a1417590be04242ba874b048214ac0ba85430a8a0cb41e885770a9d186e3d487810f621e7c3eb82f50eb5162e45485270c360fb429388a9020e1d040ba852b0dc905d60df85a9033a06842028505047e22c42c581748dcb15d442f8545065a1b942bb87690ef61b7c39386c500f91d06293874a865b15d4196879488ff1d0423f84770de11d063ab84790dd118ae24f813f02f605dc0e18164893f04ec31541bb8486150a02fc1bb00be12da1c4c19f00950da621c82cd0bcd0cb63c987610f3e1c1437687970e3e11cc19642bd84ea1faa083c107071216b415e42f585da0da417a42138de21ce43d687a50e1a1d1c24f8212857b041c29382bc815710140df80ab0b8f06842ae42bd8712229415e43fd8b8e0ff405542bd820e14ac15e458b85721be408186a4857b1fcc2c581090712041c23582bd093a153c3a081090a9e2164429454f8e721efc3d687690f4a153c21c852103610af62c5838910660af43d648598e9610e437f855707b216ac42f83e107d2216439e87810eb61f5c0e5858890b321b42bb88558d2e1aec3a880df0ee520ce429800509db16ac3a5400590de217c27685770e7a1c4c37a87d70f72072c00244ed89da1bb4382877310b21e5a0d8c7570f320edc3bd86c502c606c23f9c52d020d179e44a8384857b162c1c487390f7e1da43d2870d0de2212c2a785210872072c2cd86490bce04c415e84bb0b521d1a37fc5230a421bfa3a0c7b10dab15dc3ca458b820e0e242c5861b8e9616fe11a88008b171b541c4458990ca16fa24fc7f30579118e3d284e70f510fa627284e30f710ba6166875a81bf0dc416683a510aa0ba432a84cb0992037a1c4c8a9020d021e046823b079e021a182c5bd0b6900ce08f803281bf188c41180df0711041e083828b023304643dd879b0b1a) (ReplayFast.packedGroup 6 0x1194287820103fa03f42218469029218b42d181fb0132026c056858f002e052a003c6bd0012095400680068017197c23a8377102a0bb43f7842700510026004852700b90026005800d0012059400a412b825a04aa0b2c5770d7900a604d802908d2119c27587fa814b179432c885d0149056e2bb86e282af15dc3ad4135846218a208fc31b09de12a2072c60301ea117c1a382c10096065c25b40ab800a1e2a02cc059015502e60228412816f1f5c0028035816e00d43ae40b7806a1d7a05ac54b0a9a1e22059c52303bd028e04c83af06c902861e7841480b3184431687f280671b043b5403182d6200c327402f8096174426e401380b20f4414580b90062012c009823d007a12540ad811f0912020c01782fb05aa0c3a018c013092a0282009c0590146004c11e8805016a09dc11e81e702e20ae2009c0a304ee02e402c83c7079a0f44009823d007a00cc0e281c30096122404180b5006200bc07280b702de02cc29c829d040d02ce15182b28067028c13b823d007a05e4019874d0fea02c2019c0b90cda04f40258135047a00f40bc80a304ee016404180b50066120c05980e4823f09dc1a183450ac1039616a800d05ee1312059c16f0166059205cc013047a022408b80b881670a7420f40b1847a00f408f81788147122c02c40a1827a0714336405983760a2c02c8013007a08f405d8083011a0284018802f01ce045417b800d0536070c17c82fb01460a8435282970a71028e00980e7007a08f405d8083011a0284018802f022a0bdc00681c304ee02ca02cc03d047a004c05d8083011a0284018802f04ee0164025813d02e607143ce866d092a05940de80b280b30b54186836d0afa0d0c2b040138162004c24e82e900b218fc05080a301bf09dc2f280af8aba02961a5840e814308f4044809f822e219a038c7bb0f5e1f8c3da4059802608f402c80a100e2027c04480af014609dc1138171040a0aba051c0e50025027e02c8013093a1d341454071816202341c88711068e203a02cc013093a02c411e803d00b21944057844a80b3004c24e823d022a042c1458277056500d61b983710ee100c609a8277046d004e04f80b1047a00f40188059014a028c08a862b0d3201c4009803480e302c411e8031022a219c04f80a3007a042c0bd81e5056500c6215809f016208f401e808d01060224057803100e2080c18882f705f2178c05381c301bd00c60098135093e055c005803105fa0b9a101c07105aa203402581c50405027e058823d007a12540af809f0bc60bfc22d80830a6e14d4053409f892a08f401e815b0162027c085811500a2219c17d808906260c441a0880d1172012a0afc15f038605e2262c36d061d12e63c5879906ca1dea058c23d07a202c4225448b87a20a2a244c23d1009080e2418179055e080c0b2448380b6015c0e181790d4a0aba22dc23d007a219c1898311022e0d044068845009500c601880a7026a05640bb444b900a0a2a216c005085a15b2215c23d100a06ec14540ed892e0f2c3f440bf811e08ec1e780ed017d0f061b987908383150c11c80370e2506ce24e81b28317070422f81410276062c19e804a85d300140378005056f15cc43b424584ee02340f741bf8ede0ba43d441a3833a068c15a41198282116a002c527051604642988527000a0a2a06bc115056d001629980d7000a14bc01f4005915614fc2978571037e035c002871507821f2425c88bf048a154c40082090a7a19ec22585871165091645f84b90aa620fc2b8842b0b0e1e9438688b30f5a19ec122442b8e0a084444587950ec21e5c3c98705085619e412b41bf837e035c19688aa8127223c04943bd877a1b4c1dc86d6873b01dc05c415589d6055208fc66d023e05920d5c36f0b5e0cec1ce809b0355112e2258760837f0a64135855d049e06fc351444b8f2a1104225415582aa1a2a1cec5b70b1e026c1ce444b8ee61cd438f8371116d10ae3b987350f260dc421544478912122c374422180ca1eec11087a480cb019444b86f288671d843e9879288431e5423a879885e71084179442f83a220b2215c43b0e3510a63ca87610ea21fdc3b940b3856a02cc1584221890e1bc2105c20b0df61c3a10cc22104321b32073c23d0cd1035e06b852701ce172c145437988860de2073c5271155035e293828b01ce149c44184290a4e0a2c2d3855b0abe035c42e88928853149c441852705161a8c455441f822a210a20ac08507210dd60ee87ea8043100406b855f03ba00841c940ab875e11e4055406b868601aa1b0c32b0ccd0d7e38387750e42131436c435b8ede0d6c3c0432d8a5200fa192c5770ead0c2e41e879e852f12741218638852b110425541c78872189c312417586e20d7a0aec7bf08ee1aba091c7b910321c4a086c45d0342116201fc52b007d038e07186a281bf05740bc409591761ce201fc53b000a1d0401f877301be025421740df807e071a06ac895088d00fe2938741007e1054283403f8a4e00fa04ac29904d61a8c2028061903e038a01fc50708520dd43a0853b000a0f642ab85a904d61a8c40d81bf033a00fc03087950ec21a5c35d87930f3212bc19680df047e10ac3a882b9052e06ec033406180c2112c3b440618e8214ec00286a30b5206fc0ce803f07da206c214837506e20e8c03087130f521cac0ba81c9012a082411f82410dea)))) (q (q (q (ReplayFast.packedGroup 6 0x3c40cf81e50501018603080050a16217c010c093065a0dd42af83cf04e20d840104061831602d412a826700c209b40c580b504aa033c13380610371095633782550f6d0186351886905320d2c030426d8aa21d12134c7f90a8213642fc40b5816a1ee42a8879084cf1e2c2a887b284ab15443c7424d89e613d4003415b82b61dba101c6dd0d961b6a0dfc003018506e62c6873e83670c6c2d8413985da04e440a41a98f020ddc3c8407580ea01420c5c7330e6e15543c4417b87821dba08dc34b0c0605ea044c6ed0b0e1bc2019c4450bfa046c23340178316146429280890e1e005c28a87150066022428a818b0a3214940d4870e80671744447808903161464292870f0a2a1794019408381061a7200bc1b30a5e005a0d4c659006702244554017836614cc0c58519011214943878715027e1bcc0d487af08f206e40d9800500661e3428a80170e761e6c358869f0d86140c28084ff0e5220c432a865d0bb619842fd88b50e9209dc001855d0f6a12ec2e8820307ce047c25580db0b2a0604180841d0f9d06e604481b3031614640d481b90f6a138c29787ae8373022428a818b0a32149438780030e2906ce044818b0a321e6c0d485770f85005e044871503161464292870f002e1452057c0af0abd06c613b859f03720c9a044c089031614840d4852710a5030e0d881b2811302240c585250a4e1c4c0c58525018606a2044c8a90a5614b412a81bf047609dc0f480890ba2196208cc497023106fe44d824c82330464017827f037d095612685650e960954146824d0aca017428184ff0a7e000c1b1826706161b5c38f8735051e1f4441342678aee06a212ac24d0352093e2bb8772849b09342938780849b062c293815d0e9508de1b186ae83531e640c585190f7606a41968236848f14ac3bd42378f16106c10e42278af6087629387be8353062c28c87bb0a52062c28c87bb0a4a1c3428e87bd043a149c3df805d0e7214843d6803f0f16089c2bd863104ee1a4429681a9051e1c9a113c52b0a5a162a10ec18b0a4a1c3428c87bb047614743de85210f4a140c001852b034a0874293852904ce098423f87ac840f156c359855c840b0c8c15242038a0213fc261817f095507ee2ae855f0ba21154447418b90c6076a001c017099a17ac3ed800301ea062a08cc4d90231076e238876a837f08ec40b41bd85660ae40da8068837308d415e41b3899a1f6c2ad80f50096067c07288888363134c2ad832b068e00320aec79f02ba09ec13c81b1005f125c01741b182ba09dc38985250a7e09ac39e86890a0a135c3c8841707460dcc3ad85290a5a156c19587b10e560d1c176842f08be110402f87b882bb14fc3c88417072a0dfc3ed87b903621d6c3ed852902ba1ec20d8c53f0f22105c1d18373029214b437a85290e561ec43df82150cb616f41668241034906663d487b10e561bd40c8c20d039204c42f882a4831b022c07a838e82cb0f3c11d808d0175056e1f78790829312740b2871302921dbc1e5861282930dfc196837f0a560594389815b0f3e1e441b183ef0a5a06ec0a44165893a08e402e852b0e7a1e0429481bb0a5a150c3d886e30e560e841e5876f016e00fc0d983630d121ea42908439020d056e295858282af0e54357839b09ca1f420a1c757104a1e92035c06b028503ae29380ea81ff1e2c39387ad0f66072418f40eb8e960cb4206826b10d20d2c40f829901d61e443c185770f1503ae196840d00ba03fc2948869069609ac40f828505320a4c0c6837301d61e7c3cc88a30e0a1c7c27381c90a4a055c2b486910d1e16cc00a84390f2e1f6c3c940eb865a1034434834b04d6207c14c80eb02af14ac1b140eb81fe055c1dd80a9065a0fb4206805d0a5221a41a5826b103e0a1414c8293031a03ac348815b0e2614ac0a4415b86e615340d485690aee1bfc21c885b0e4e072406a40eb8c2a11bc0754157865a1034434834b04d6207c14c815702b61b7a0abc0ff06e60cb41f6840d0a5221a41a5826b103e0a1414c8293031a06ec295821d06c60594348819102ae18cc153819905a206a433b82910f7d06a62a6856908c61f6c2724199864a1d6a0abc3990fe6055c0b1419183621e020b2c37300ba0cb4318876d0322059437e87f70e0105961b98869039214942d9854d0aa2059433b4191887211043b187db0ef21fcc3aa418d89f21e52030c26900c105ee128824f01d2012a071c26b0d4621a407184d3103d05ce22185fe828b0a8c150800680ab05143e5805080a70ef4194405180a20154029800682df12ec26388690f89059621c84490f220fbc1b9837f0eb606fc1db82d30bce12ec4348246829714841b44149816e1e041ad824d059904ee39881d10e3904861ff880e81fb10940dc40d9899a156c22c834703b502b63ab86df03761bc2039c52700e6023c0568541009615841a4838c815b02b42e381e6815b08d43a54073871e19d42a0405d84da157c039805d01271004196407384da15742af834b002e003c049832700961ae40398674812701140d4405d84da15742af834b002e100c0cc85410096024c0798121032100a6136823b02d6079c0f4832d0112020c0148195009615741a5855e805309b406c8646802f09b42ae855f0fb6174426c80e9111e04ec0c640158aa22232006c4cd10f9002633c87dd029a085c34082a708fa) (ReplayFast.packedGroup 6 0xda03bc441023d018e00281c080ab11b419c405188da0552027c53b056d013604280508083109c04e88988073000c36f401f8a4e007a01bc5450e320e6c40a80990da100a615c80290565007e266850680230b1444f400f86960acc15880ef033a012a006c395082e02ac362400180061eec15b800f00061eec15b80050f160eb400680010cbe14bc3d6400d801a007c0f883cd00061eec15b800505160e544258017075a16f434180108003003400f81f1079a000c3dd82b7000a0a2c1ca884b002e0eb400086230b4a19ec008c53d006e1c342978010806f001413b85e5006209d420740318bca0d2c2ae400180060a2c3dd82b7000a00341e687690002036c34980df0e19000600187bb075a0adc002878b082e00341e68769002e0fbc42b80390062026c1ca884b05e6211c1458303055602a4356869b00020ccc16782ad066a14143d287db04ce0f6c31d85db0c8210dc08985d30c16163c04081d3088a16ca000c0030f760eb415b80050f16105c00683cd0ed2005c1f7885700720afc018809b072a212c1798847003e0a2c18182ab01521afc356869b009a00dc03184370c8619142d0853d00021c3402080130b861bc4305847d010100063dd83ad0f16105c1f78857007200c404d82f3108e07c435f86ad0d36072400884610102183430786070b2a164c2ce801d025e05f40a780010239004623580110f9100de30e861f0c1600dc2db404d8226013c2e985d50c1600de2c785c50c0e165404081d3088a054c0be8041003a04bc12b85970d0900c61ca8687097200143df4029836a094a00fc0030f76085c10886f100261c32006c00d0de200a4001801f006100ce04685e50466201c2bf854080631eec10b8757091a0eb435f86ad0d361eb40b1814d0062194c29e82570e1a1404281828b0f4a04e41fe84170f1500c610b86810cf2002415387dd0c5a16e403c809d0a1a143c0c28353035e16ea014c0030e4e1eec29982b6801b000c1ca83d3001a007e3dd852f056d00363ab80030f760eb43d6816308f60a2c15b85cb000a1ecc3c5844106ee105c42381390c5e16f4341801f0a2e146c00687a4803f00143c580150a7a07cc007c5330e4d0036122870c800702a42948029001e000c1d083c90ef600c43ab803f0f161e6420b87690f5a0fbc16887a505da10c42de8373002e003424c8527026a14b4283870d00230b6c07f400d8eae00fc3c584170ed21eb41f782d10f4a003400f8010801b1bc43d6847f05561da43ab8017007e1e2c1f782ed086218bc311885705960b1c31886430c660a9c2ed841706120dcc35f86ad0d360f741ed803301ba01b42c7833b0ba6186401b800d064203e407b84a70a4e055a01bc04d06ce044c21b4031844e1e6200fc0610312030a006c5db06e60f741ed803300da0cec14186190b7611a427883208007221c29387bf1152003c3b48529007e1e2c1b987ad0006150c1048243047609043788747029a00c2001c529001e00fc3c585270f7e1534454876906e6005c01487570f5a11ac295877b074a19fc21282610c5e188c2ed874b0b3e1e641f6885702860f6c162849900060c5c006400f843a226c45485270f7e090400783cf00521d5c29487ad0a56172c0ee85430ef61ecc3c5846b003d003e1e780290eae14a43d6805508fe021c3de87eb0f16003c293852b0b961efc3bd87b3003f0bb41bb844101fa0eac3cc400f879e021c3de852d00aa00a400f80a10a52003c041808b0a86128c2e8826908be024c2ae400f80aa1bc4007870d0a5a1c9c01487570a521eb401b85f30bee17a415380770a0201e40b18246806f1d1c39386f1041a1eb40a681c9051200da03bc0870f7a003c386852d0e4e0154378820d03920f3c1c8807703be078412d812d0e7209a43d240878a4e15ba041c3c5066d01562968727001e1c341e780290eae14a43d6838d0c7a01543d2852b0a4e141c3bd82ed0f7e1fac3cc86c50f160eac1bb854d04c5015624c810d10421162008c7bd0a9202ac112400f879e02341c880290a5a021c007808d04760f3c350816b016a04f402882d9031a012a007c3cf001e004405080830c9e04fc1a38054810f023411d801f017e029c295808705c605ac1c481ea814f059411d83cf106e0404050883b014d00a6443802902321e2c294803f01da1e94090870d0f5a0f4418180a9034a02b40e48439041a11cc09541a5805204643c58529007e048438681c9000a03b43d287bf06061eb405485f30caa02b40a6820d08e606ea090c2410242023413981e8823314a43d68029048206943d284390232148c1e8854308d614b439380a9060602b4106814d0392149c29587bf0ef615341bb85fd0be619540ddc1fd0ace1a2a08cc02904821c340d288a9012b06c44004029865e091c3de8747060614a43d680a9072a00a438681d5109600fc3c581bb015a14b43738727029a0874018c70d0392005c2a682890be617f400a84390f66030c3d24029872a14a43d681190f4a10e4014873904760f440dd852d012a149c2f98031007e1a242a7876883ab14b407687a503aa1d1c18185290f5a02a439381bb015a084c23982390f66086c10e4239847209bc22885410ab508e62af840b064d06b60e4812d035906e600281038042141a067c2b90562040c242402180420cb205ac2390e2d008601085ac8127)) (q (ReplayFast.packedGroup 6 0x1744205880881fb179401980be8173012405c400d801a1dea037c0030a5e01ba076c605020103ae00187c080bf017c22f40df802e033e2ad855d08121412062c5170b0e1e4a05ac2dd034d02ae3da870b04221c92048c60f0c1a01540948043018a044a03ac0e30b3501863cd877d080e105c002878c80bb0f8c1ef811b07e603fa01cc6730de61774394403585320242001c8a90a4e03b4010800303920744053805d060d000e29381b90042000c030854d0f1600e42e58034807306e42938021000615343c5867100ba1c0c294878700c203b401a80390d4621a403a80eb09761e140c886ea806b15e439f40038a4e000c3a5401f822a173a001c5270a5606e4010852d0072007c00180350156033c12780cf06ee15dc3c1401f8072149c29581b906c603b4010852d0a52005c2e5802f016a15a434885f50cae02ac00f80ce815700bc2e585be803f005c06f801f0a460f8200fc7a106be1e8c05583cf048208543a98543093a1bba001c039003e02d42e585270a5600842968529020616d42de80fd0006162a081c1b90072007c05a85cb00ea149c010852901fa1eb421c87a481fb139c36a407585b612640df403981da149c0108285051e0244053401f8a4e14ac0dc836301da008429487e10ad21a4430a86310072007c0ba87730ee201a423781030e0100e629480390ae2172c023c8710ec900e6293852b03720d8c294802f07d61d9c24b82da805f20ac20485410a0a13642ae401f8072149c295802101fa20ac1f6824f06fe00e434886310a4e14ac0dc8363004214a400f8207008e012401785770851007e01c80ed0a52174426b801f09b203cc07780e900ea08fc120820280eb180c00f837f0c621854293852b03720d8c296800f057206f40e180eb09320aa437c854302160cc41d08399070a0bac16282c308ba04dc03a4103846a19642f282bd0ba103f629380210a521b5421c881c80d301a43bb40d5820603f201fc03f01aa06ca004c0d5007e0022005c03f01aa002a091c0d5007e06aa090c03f030d00ae01f802a803700fc06a801a823f00fc06a822a823b00fc06a86aa81a3035401f80d0823703541bd4119807e0354093411581aa0daa089c0d50b25043601f80d50491032606a803f0191041606a833a820703542c7410181aa00fc3e74043807e010a07fc03f06dd03f601f85ae81e3035401f830081db14b429380210e4e15dc38f40e38f561cea052c0050149008e34a8022811b004c119804f000a02340728277015e157408b80e281cb14ec14540658a7614f403286f100b21e92046c2330a76023422540e3857206740de40d58d52035407186b081ab035429386b481ab035435440e38b0e1ab206ac5770d59028604987bb0f5e1bcc3da88850e75025608a87e501cd024613586a300c7046c2ae403f8d7e00fc03185270d8d018e35d85770d7d016628b84870a7900fe36185870d750086076876f0a561e0402c8021007e0d8c0e087bf0f3e016424c849d09261ea43ad83c30f6100fe01f849300c500863a5809500b200840a4887280431dbc3a5809107921e0406a809107921ea43c0875b0ede1e7c3df8507004214a43c880a10f61024629583d480d310e43ba4057856a01a40db805b00ae10b2047c091069e0d441ed4025899a1f6c06c88790ab6039424d802480e7067c078804a80b303f4039849700b2036428340738e960254283874b0a5200fc0bd876f0dea1ea4039871301fe1efc296808f0d12029c02c87bf0a5201cc38987a90a5a038c0b78285033103fe106852d0e55023e3d8843908e604b4291872b011e07240a683810102177c0b4865509f620c2039c74b0f7e01640d8807281fb03b4295876f0f3e1d6c3c087bf0e96141c0ae80210f52056c17a85290f61025604a805881db01643a580958b96141a047c72b0392166a039c5470f89016607e85070f3e1dbc3dc87bf016a008429487b10882016403986f5029214ac3ad878103520d8c23b808e80e71ee43d8844100421e7c3df80b508f214ac3c081a906c601cc3ad808f85da0eac420407382ce1d2c296824101da03fc04a87a90a461c4a02cc76f0a521ec402c852b0f01016605a87bf00421ee422086e30202009c37a87910f3e01641bb875b0796023c389874b04ee01ca047c7b900c2023c3d485230a5a2062080c1490a561d6c3c081a906c60eca07ec37f0206141c296852902f6005c3df87b101fe05243ad847701f903fe39587b90f7e018437a8123110a017405340fd8a5608da07cc2eb073d03de440862f0c46208a06fc7750a461c0206ac15d0a0d02d605a852909c9033e01c878b0f321dec38687270c36028a061c7830dda1e5c3c9871f0e0a0ddc25e843b010102fe2a08603033a033a05ac5270f7e14a41f487b0815b12540b040a988fa0054268402984ee00a40f3408f85c2125c1e5831506220d64054402d805a150413e80ac805b00b42e8808f04fe0e4c22b81ec805b02d4016845f03ca158a05ac393005b0b8c01640ad8a8205040f685410282102c2e8838b08bd02ae3d182910f49013602680ba815315f43e640a78a4e0412050c3ef05e9021609480850399024e049818a81330a7c11482b08127001442f4087839e01ec0f040858a121434288838081070ddc083402b80560542005c3b10015020629181ac80f3149406a4037872a) (ReplayFast.packedGroup 6 0xd3403c80b100c202bc2aa805081bb02241088126817b022408380db024e08441d480a78ba209ec0074089817e1c7c0938587109101fe10f808880df083c05340438266027c09580eb027a04d4010813302620014061855100de028422080bb09861304298801d819a076c1f78373002e028406580b100c203b4057813f06f218ec2cd807f07ba18841818387003a0374021407f80c202e405880bd00fd04fe05785e6827b00bc07d41358aca036a098c0fb026a12ec4348079039604c40564133889204ca060c54b019a106c1b983ef0fc216cc14280fb0c7609ac06083dc825310ec0c1812902a6165a09cc3cd0cf903de17782c901ed04de22386f1091a1d5a09ac12b01d504ce06180bb097a027a098c65901f504ae06184bf0175049e38687e70159018e084826b00c5035e06b80df00350236286808c82170f642074067880a019a046c50f011900fe2a8803e8013085c0044049821621fa00cc0190091048e3968004823b15741d4403184ee00c2043c525010d01de2a8807680ab148c02a40b5881202d208dc42101990466453809e822b05b40ed410f8b0a0082085c8390199022604480d080b706241d440038006016a055c0030155041e001820a8073000c01c401b8006006a081c003044101860018060801f000c0074075800601d2071c00301c503fe00185d680a7000c0294071800601c207dc003115503b6001881081cb000c45e40db80060cfa06bc0030a3d02f600180bc81ab000c34640d180061bca066c0030f35032e001869e818f000c1eb40c380061ed205fc0030e5102ee00187ba8173000c3ac40b180061df2057c0030f8d02b6001870e814f000c37040a380061292050c0030f5d027e00187a68133000c250409580061f22046c43d087e048a045c0030e521df439d81070dc1020e001877d0eb21dac3ef87a68103000c34f873b0f6a032c063807280a30de41f7843900f617f42da811d0bce02740fc86550b820b3c02887e301da0f6a03fc2ed06ee20b2002c00500cd017602e83f107bd00fe255803f095101ee1bb8305073501e6053873a804300843e14073863a0c6406a406d824a21e2035c4cd0fb6141419582df00bd019e3c587830006161c3c6405b802e1dac1b9801480af0c8407d404f874608340e483790872098c09685fd0b32144c2cd85e705e217843178655095a17bc31082cf05e6021c1fc8118809b01b406e80cc801b00343cc404980f601fc06a40338546035a004c47d001214f200dc6f707c9001e1d0853b077e1f1c1da87ff075a001c3c982e101ca0e4404585d110ea102422f80730ab9001e3ff83ad000e013429d87c708921e640b388390a760a2c3f6833f0b9600143c188a30a66030a003c53b0ffe0eb41da87c7077e0e84376801b000e0b74025808b00661fb2003c53b0f8e1ffc1d686ed000e0e841c64033847a027a00dc7ff075a1bb429d828b0a76001c45582790abd001e29d83b5000e08f445540078a761f1c00385410515001e3f683a1077e14ec3e383b500ae013431a851b0ffe0eb40e28799000e1e54210801b09360ba43c98783017210e41bb88a304f2012438f81c90066166417884e9054e114a024c279038a026402740338f2a10e428d86970392084428985990bf60a9c2e582b1095e0a140c78120803700f4035805b003602c2003c799038a012401e8495091e02b40af866d00660a1c3c9871f032a04cc0d08147058a0b5c1c581c90422025405d8007012e0bfc10083130be60d5c1ae864b096a1b3a02bc08b01de219a026c53b076a0efc04688aa803700f4116801b00961a9c16b803302b20d54026403382ee066c0bc401b85ba0db418a400f8a5e14c42af855d0976006c0078299053e038c39d87b50f761ebc2718441000a1e342a883ed0d3e01843be83770066037c2cc85b30cca18ec07f40338d3e157c2ae84bb0036003c03087b50f5e11041f682990e761eec27180050f1a1df41bb80d10c92015c0a2834d053e038c39482850aa21e9c42e87c9015e00cc38783e50ab200542d9856b05de17cc08681d70241015e2af855d0036003c14c829f01c61ca439d82850f6a1ebc22080050f1a15443dd86e100ae217405780bf0412040c379823107ca14c4030877d076a020a02bc00f0f360a6414f80e30e521ed43d78441000a1e342a883ed01be174420580f30ed60dcc03c80a103de1c3a007c00f0f6a1eec3d784e3088200143c6879b00ae1c3c119822304621b8439486f308f220c432d85bd0146214202bc79b001e00143c687b50aa20fb41a587bb00ae1e9c06f85d108161dac1b985330f5e110439481c905ca042a02bc7b50f761ebc271844109761124236885d09be06740d185330e52015c033823d0de61fc4098405789ee043c2b6401b8abe0fb42ae84bb0b961f6c19387a701b603a407780570e1e14bc3e4801b0532094200dc7af087200143c6876b06e61e6c00b873b0aaa020414f80750a62006a040c1cb000a1e342aa8373056614cc3d784390e520204085c0790de608f4370401b8f8e192431086170035015e2af832701e61c24074826501c61ca40c480ef0fb61e9c3cd85cb0ed6005c2ae84d506961a7c29781e90a62214438887af0412015c0308439050a047201fc18102fe00fa021c0430c1103b607683208207081410a40ff81e20a5206fc01701be))) (q (q (ReplayFast.packedGroup 6 0x2ec07d800b026a008400285cb006a0ddc0668061015e005c0ed807901c602041f78555085e03dc04580750bfa01ec17880130c92188432a809d013602b402a80710055002e00380a1016202ec07d80b90b96076c06680610785002629980da800f002c07d80db000200c413b85e5000a159400380170216011407980ef037a1d34014820900a600f405b8009007e004400686f10f5a02a43d94011807e03ec06d800700020024052800b0bca00c4002810b01de00a401e80c70aca02dc029802704ee01140de820901d20994079874d002e196409d81fb111e115c14381370a7a19ec33c804d0c5a105c01b400d802e0032004c001001603ec06d85e500620014003810b01de00a401e80c70aca02dc029802704ee01140de820901d20994079874d002e196425d83ed099a14bc02d810300ca026433d86790c9618b4004850f111e04940118287089a01443c940098c46031c0298017008e17f41c28069058a0a1c01b84170865001e00580fb01b6000401685cb00120824111803d000e14bc01a8571012600443d286f10f5a1dec39387390a2e0e5c02c4011818a001c081853d0d020a9c2c38048801703ec06d80010062179400282310012042c07d80010bca08c415e400981f603f432c400181f6036c0028565024e035c00f802f105600fc000807f007a001c05b8533002a002c34d86f10f5a1dec39380a900121ecc270804a8017036c09380fb01ae007c01f800100fe00f400380570cf218b434082a70cf600bc2b280b700160012006c5870e3e1bb43ca88a30ec21e5c1b982e4800300fc06d80fb003e20ac1f6802f01ae049c00285650a6600f400380b7002a010439387990f5a1dec3b4800d00fa1b7c00080250f661544220882d0bce0bac0088162804b03ec01780d90096093401281710065010606d801f01f614cc0178565007a02dc0038039007e035c093800500ae19ec3408679054e18b4005c5870015005607d81090532018a005c5e90e3e1a5c3ca88a30ee607240b9801500161f6c020875080af194c2c3811a802b1e5400a8796807b14c406d401f81b614cc06d8005003e00e40938727039200fc04a87a50f5a10e402b87b30aa203ec06b8799007a1da41dc83730bd900f600f87990072036c0938727039200fc04a87a50f5a10e402b87b30d3603ec06b8005019e00d425d8739007a194c2988006807b154421c81c90cf61a04342864b0bd217642ed86610bfa0e9c1538129032601dc1be84ed0226032408f803d00ba092c12f807280af036c07d80d7024e00142b285cb0a6202dc00380350ca61ce415d867a803f019c2c3803901b603ec06b8127000a1d841b98531000e1e4c38f86970ec2228c02b87730902129c00f40678b0e036c07d85cb0072035c09380050a62015e00387930e3e1e5c3b988a30902072421d8066808303ec12c85050faa0b7c036402981f608cc014401f8a7a19e431680410cf6188c038806f0fba176c2f4864b039217f4042843d011a04bc26587d503c2021c227825d0706041400f85cd0c32108c02b408987f612aa001c0a1017e0724001408189920b3c0e3806e808f005c02382bb0e5d00f620c803c809b1e5c38f87950e6a074400a401f8c46185c3118373070a0b240e6801f06e6188c2ed8387009a0f72025c4cd0ab61f6c07a84b30962065c195804a80e30dcc1fb86b680df0dcc16783f480cf0ddc2f640518ea61dd43f987a0807b107408040398752041c01e85050072047201ec03d007f14bc06d403d80de102408a806706e6005c06e8107007a033405d8089015a072406580a1007e01c403c855501b601ac2988119012a02c403080af087201ec13181f705e20142038c107006a036a01fc0dd0142102408a806706e6005c1f68333019a022405681c9020e02ac02184e3088215442d9859b0c76198c335803f006a0304087403f863a154402184ab0c420dcc0658079030605fc0788081003210741c3803f086a097c070406f8072156a01ec0db007a0374083852f014200d400280dd00f2155401e8039020e033c08a80bb019a0fbc05c83b706e6035c04480ad0392032c23b814b013e20ac00782590a0a0cac1a3805f0156000c27184410caa11942d981f50246043201ec0dd007900e601c8089043201bc056403981b60ea400280dd0a6202c41bb80bd007202e404480ad039202ec00d810700e2172c06a80ff0aa216641538291010714bc05040718a62001405e803901ba12ec08a852f0142020c1f780cc807b02ec0758581019900e606e80ad017a046400d84bb0112041c18180db000a033407280ab09b603fc01c83950a5e025401e81db016a1414007403d8176028427185510392032c1bf837307de000c2cd85b50a2622842ac86550c92170416782c9011e01c4300844d0c1a07e404881ff022500e606d800501ca02ac2a880dd017a03fc26d8209020e00e40668089015a072405d8119003612ec058806106ee16cc2cc859b0bfa190c25686210c5e00f40888097022a02bc1f78387086e076427e844c812f003c2828603027100f60028377007a03b40ed83cd001e039c2828097068a03e431b40ed86ee0fbc1d18813070e025c1ce40e581ba082408380bd01b603340028089015a072405d80cb0232006c1d485cb099e193408a852f022e0acc1b9809501420a1407282990a62) (ReplayFast.packedGroup 3 0x84002802f1056029c00680df001e0ddc29980150a0a09ac199833d068e01e4248805f0aaa028402180c30882138c044817f0039000e0038003026a14cc0104003800e027c01f80a10872025401e80b1019602ec07d80bf0016010c06184e3026a008400283770aa2003405680390392000c00d80d30b1217f42cc88a106fe00d417882ef0be6199403c81210b22047c303803a8007001c05f800d015a072401c80050aa20ddc05d80a109c610e407d801703b6000c06985990a26228432a82ef095a17bc1678601045e00640598259001d003600380fb04ee003a005c007017e027c01f80a10872025401e80b10196)) (q (ReplayFast.packedGroup 2 0x30c29780d900d6028a002c00103b6036c0028373002e02b400480bf0392000c068855101760b94041400d81f609ac007400b8002076c00b80ad019a000c0688009017e032c07d809f01b600141f783730a5e14c401a80a10162018403c8555009d001e00680da800700f407d8007017602c40018449026a) (ReplayFast.packedGroup 1 0x1d480070012000c07d803900020344056800501b600bc06b800d01aa027c05d800f00f204b4208825903c50016000800301f6002c06d800d000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223141 : (runProg 6 (evenMask 217) (s2223141,get4 s2223141 0) p2223141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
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
  intro h64 h112 h120 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223141 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1346 u59 59),Z2361,Z3610⟩,⟨Z442,Z1528,Z2658,Z3862⟩,⟨(R u71 Z717 71),Z1798,(R u57 Z2916 57),Z4053⟩,⟨Z1019,Z2126,(R u64 Z3278 64),Z4131⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1391,Z2389,Z3707⟩,⟨Z503,Z1569,(R Z2695 u120 120),Z3934⟩,⟨(R u65 Z824 65),(R Z1875 u5 5),(R u57 Z2954 57),Z4070⟩,⟨(R u70 Z1102 70),Z2223,Z3333,Z4147⟩⟩,⟨⟨Z190,Z1420,(R u57 Z2499 57),Z3759⟩,⟨Z580,(R u65 Z1673 65),Z2756,(R Z4008 u120 120)⟩,⟨Z889,(R u70 Z1944 70),(R u123 Z3088 123),(R Z4094 u112 112)⟩,⟨Z1174,Z2242,Z3410,Z4165⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1488,Z2594,Z3803⟩,⟨Z656,Z1733,Z2806,Z4029⟩,⟨Z933,(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125),(R Z4115 u112 112)⟩,⟨Z1293,Z2301,Z3509,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1375,Z2372,Z3641⟩,⟨Z459,Z1541,Z2664,Z3868⟩,⟨(R u71 Z727 71),Z1824,(R u57 Z2924 57),Z4057⟩,⟨Z1048,Z2141,(R u64 Z3282 64),Z4135⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1406,Z2422,Z3713⟩,⟨Z527,Z1586,Z2721,(R Z3963 u112 112)⟩,⟨Z854,Z1892,(R u123 (R u121 Z3027 121) 123),Z4074⟩,⟨(R u7 Z1120 7),Z2227,Z3341,Z4152⟩⟩,⟨⟨(R u70 Z279 70),Z1450,Z2541,Z3775⟩,⟨Z596,Z1701,Z2765,Z4014⟩,⟨Z902,(R u70 Z1950 70),(R u57 Z3111 57),Z4099⟩,⟨(R u57 Z1220 57),Z2259,Z3437,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1510,(R Z2619 u59 59),Z3830⟩,⟨(R u70 Z668 70),Z1744,Z2812,Z4036⟩,⟨Z973,Z2028,(R Z3237 u59 59),(R Z4119 u120 120)⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3564,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1379,(R Z2378 u112 112),Z3652⟩,⟨Z468,Z1558,Z2677,Z3883⟩,⟨Z739,Z1849,(R u57 Z2928 57),Z4061⟩,⟨(R u6 Z1073 6),(R (R Z2167 u105 105) u122 122),Z3318,Z4139⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1412,Z2437,Z3719⟩,⟨Z557,(R Z1635 u128 128),(R (R Z2747 u113 113) u125 125),Z3973⟩,⟨Z866,(R Z1902 u69 69),(R u123 (R u121 Z3037 121) 123),Z4080⟩,⟨(R u71 Z1139 71),Z2231,Z3373,Z4157⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1477 u89 89) u125 125),Z2565,Z3783⟩,⟨Z616,Z1715,Z2786,Z4020⟩,⟨Z911,(R u7 Z1976 7),(R u57 Z3122 57),(R Z4105 u112 112)⟩,⟨(R u57 Z1229 57),Z2269,Z3451,(R u57 Z1229 57)⟩⟩,⟨⟨(R u65 Z396 65),Z1517,Z2650,Z3839⟩,⟨(R u70 Z676 70),Z1763,Z2819,(R Z4044 u120 120)⟩,⟨Z990,(R u57 Z2067 57),(R u64 Z3267 64),Z4123⟩,⟨Z1322,Z2331,Z3572,Z1322⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1385,Z2384,Z3665⟩,⟨Z484,Z1564,Z2688,(R Z3924 u112 112)⟩,⟨(R Z787 u112 112),Z1860,(R u57 Z2949 57),Z4065⟩,⟨(R u70 Z1093 70),(R Z2191 u59 59),Z3323,(R (R Z4143 u112 112) u120 120)⟩⟩,⟨⟨Z161,Z1416,(R u57 Z2490 57),Z3735⟩,⟨Z574,(R Z1639 u128 128),(R (R Z2752 u113 113) u125 125),Z3994⟩,⟨Z878,(R u6 Z1920 6),(R u123 Z3050 123),(R Z4086 u120 120)⟩,⟨(R u71 Z1150 71),Z2235,Z3384,Z4161⟩⟩,⟨⟨(R u71 Z312 71),Z1481,(R (R Z2588 u113 113) u122 122),Z3789⟩,⟨(R Z628 u69 69),Z1724,Z2797,Z4025⟩,⟨Z926,(R u71 Z1991 71),Z3204,Z4110⟩,⟨Z1283,Z2276,Z3481,Z1283⟩⟩,⟨⟨Z428,Z1522,Z2654,Z3858⟩,⟨(R u7 Z700 7),Z1774,(R u64 Z2861 64),Z4049⟩,⟨Z1002,(R u57 Z2078 57),(R u64 Z3273 64),Z4127⟩,⟨Z1330,Z2340,Z3578,Z1330⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1365,Z2362,Z3613⟩,⟨Z450,Z1533,Z2659,Z3863⟩,⟨(R u71 Z720 71),Z1799,(R u57 Z2917 57),Z4054⟩,⟨Z1022,Z2135,(R u64 Z3279 64),(R Z4132 u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1402,Z2393,Z3708⟩,⟨Z506,Z1570,(R Z2696 u120 120),Z3937⟩,⟨(R (R Z840 u89 89) u113 113),Z1886,(R u57 Z2955 57),Z4071⟩,⟨(R u70 Z1103 70),Z2224,Z3335,Z4148⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1421,(R u57 Z2502 57),Z3760⟩,⟨Z586,(R (R Z1687 u105 105) u113 113),Z2757,Z4009⟩,⟨Z892,(R u70 Z1946 70),(R (R Z3104 u122 122) u128 128),Z4095⟩,⟨Z1194,Z2251,Z3412,Z4166⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1494,(R Z2615 u59 59),Z3805⟩,⟨(R u70 Z661 70),Z1736,Z2807,Z4031⟩,⟨Z949,(R u71 Z2002 71),(R (R Z3210 u122 122) u128 128),Z4116⟩,⟨Z1295,Z2302,Z3512,Z1295⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1376,Z2374,Z3642⟩,⟨Z460,Z1545,Z2665,Z3875⟩,⟨(R u71 Z729 71),Z1841,(R u57 Z2925 57),Z4058⟩,⟨(R Z1051 u69 69),Z2161,(R u64 Z3283 64),(R Z4136 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1407,Z2424,Z3715⟩,⟨Z550,Z1587,Z2722,(R Z3964 u112 112)⟩,⟨Z858,Z1895,(R u123 (R u121 Z3028 121) 123),Z4076⟩,⟨(R u7 Z1127 7),Z2228,Z3351,Z4153⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1451,Z2562,Z3776⟩,⟨Z599,Z1704,Z2766,Z4015⟩,⟨Z905,(R u70 Z1951 70),(R u57 Z3116 57),Z4101⟩,⟨(R u57 Z1223 57),Z2263,Z3439,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1511,Z2647,Z3833⟩,⟨(R u70 Z670 70),Z1746,Z2813,Z4039⟩,⟨Z975,Z2034,(R u123 Z3256 123),Z4120⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3568,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1380,(R Z2379 u112 112),Z3653⟩,⟨Z469,Z1561,Z2682,Z3902⟩,⟨Z760,Z1850,(R (R u57 Z2929 57) u59 59),Z4062⟩,⟨(R u6 Z1077 6),(R (R Z2168 u105 105) u122 122),Z3319,(R Z4140 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1413,(R u64 Z2438 64),Z3721⟩,⟨Z565,(R Z1636 u128 128),(R (R Z2748 u113 113) u125 125),Z3974⟩,⟨Z872,Z1905,(R u123 (R u121 Z3038 121) 123),Z4081⟩,⟨(R u71 Z1142 71),Z2232,Z3375,(R Z4158 u120 120)⟩⟩,⟨⟨(R u71 Z309 71),(R Z1478 u125 125),Z2567,Z3784⟩,⟨Z622,Z1716,Z2787,Z4021⟩,⟨Z913,(R u7 Z1977 7),(R u57 Z3123 57),Z4106⟩,⟨(R u57 Z1231 57),(R Z2270 u112 112),Z3469,(R u57 Z1231 57)⟩⟩,⟨⟨(R u65 Z399 65),Z1518,Z2651,Z3840⟩,⟨(R u70 Z677 70),Z1768,Z2846,Z4045⟩,⟨Z998,(R u57 Z2070 57),(R u64 Z3269 64),(R Z4124 u112 112)⟩,⟨Z1324,Z2333,Z3574,Z1324⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1386,Z2385,Z3670⟩,⟨Z490,Z1565,Z2689,(R Z3931 u120 120)⟩,⟨(R u1 Z806 1),Z1866,(R u57 Z2950 57),Z4066⟩,⟨(R u70 Z1095 70),(R Z2193 u59 59),Z3327,(R Z4144 u112 112)⟩⟩,⟨⟨Z163,Z1417,(R u57 Z2493 57),Z3737⟩,⟨Z577,(R u1 Z1644 1),Z2753,(R Z3999 u112 112)⟩,⟨Z880,(R u70 Z1938 70),Z3052,Z4087⟩,⟨(R u71 Z1152 71),Z2236,Z3385,(R Z4162 u120 120)⟩⟩,⟨⟨(R u71 Z313 71),Z1482,(R (R Z2589 u113 113) u122 122),Z3791⟩,⟨Z633,Z1727,(R Z2800 u120 120),Z4026⟩,⟨Z928,(R u71 Z1993 71),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4112⟩,⟨Z1290,Z2297,Z3486,Z1290⟩⟩,⟨⟨Z431,Z1523,Z2655,Z3859⟩,⟨(R u7 Z701 7),Z1775,Z2863,Z4050⟩,⟨Z1003,(R u57 Z2081 57),(R u64 Z3274 64),(R Z4128 u120 120)⟩,⟨Z1339,Z2342,Z3579,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 Z1367 123),Z2363,Z3620⟩,⟨Z451,Z1534,Z2660,Z3864⟩,⟨(R u71 Z721 71),Z1820,(R u57 Z2918 57),(R Z4055 u112 112)⟩,⟨Z1039,Z2138,(R u64 Z3280 64),Z4133⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1403,Z2394,Z3710⟩,⟨Z507,Z1575,(R Z2698 u120 120),Z3938⟩,⟨Z845,Z1889,(R u57 Z2956 57),Z4072⟩,⟨Z1110,Z2225,Z3337,(R Z4149 u120 120)⟩⟩,⟨⟨(R u70 Z277 70),Z1422,(R u57 Z2503 57),Z3762⟩,⟨Z587,Z1693,Z2760,Z4010⟩,⟨Z894,(R u70 Z1947 70),(R u57 Z3106 57),Z4097⟩,⟨Z1200,Z2253,Z3413,Z4167⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1508,(R Z2616 u59 59),Z3806⟩,⟨(R u70 Z664 70),Z1741,Z2808,Z4032⟩,⟨Z950,(R u71 Z2004 71),Z3211,Z4117⟩,⟨Z1312,(R (R Z2323 u105 105) u125 125),Z3515,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1377,(R Z2376 u112 112),Z3644⟩,⟨Z463,Z1546,Z2667,Z3881⟩,⟨(R u71 Z730 71),Z1847,(R u57 Z2926 57),(R Z4059 u120 120)⟩,⟨(R Z1053 u69 69),(R (R Z2164 u105 105) u122 122),(R u64 Z3284 64),Z4137⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1409,(R Z2430 u112 112),Z3716⟩,⟨Z551,Z1590,Z2730,(R Z3971 u120 120)⟩,⟨Z860,(R Z1900 u69 69),(R u123 (R u121 Z3029 121) 123),Z4077⟩,⟨(R u7 Z1129 7),Z2229,Z3353,(R Z4154 u120 120)⟩⟩,⟨⟨(R u7 Z296 7),Z1462,Z2563,Z3780⟩,⟨(R Z601 u5 5),Z1707,Z2784,Z4016⟩,⟨Z907,Z1958,(R u57 Z3117 57),Z4102⟩,⟨(R u57 Z1225 57),Z2264,Z3445,(R u57 Z1225 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1514,Z2648,Z3835⟩,⟨(R u70 Z673 70),Z1754,Z2817,(R Z4040 u112 112)⟩,⟨Z976,Z2038,(R (R Z3261 u125 125) u128 128),Z4121⟩,⟨(R (R Z1320 u89 89) u122 122),Z2329,Z3569,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1382,Z2382,Z3658⟩,⟨Z472,Z1562,Z2683,Z3918⟩,⟨Z771,Z1851,(R u57 Z2947 57),Z4063⟩,⟨(R u70 Z1089 70),Z2170,Z3320,(R Z4141 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1414,Z2442,Z3722⟩,⟨Z566,(R Z1637 u128 128),(R Z2750 u125 125),Z3977⟩,⟨Z873,(R u6 Z1912 6),(R u123 (R u121 Z3039 121) 123),(R Z4082 u112 112)⟩,⟨(R u71 Z1144 71),Z2233,Z3380,Z4159⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1479 u89 89) u125 125),Z2580,Z3786⟩,⟨Z625,Z1720,Z2788,Z4022⟩,⟨Z916,(R u7 Z1978 7),(R u57 Z3124 57),Z4108⟩,⟨Z1269,(R Z2271 u112 112),Z3470,Z1269⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1519,Z2652,Z3841⟩,⟨(R u70 Z679 70),Z1769,Z2847,Z4047⟩,⟨Z999,(R u57 Z2074 57),(R u64 Z3270 64),Z4125⟩,⟨Z1327,Z2334,Z3575,Z1327⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1388,Z2386,Z3689⟩,⟨Z493,Z1566,Z2693,(R Z3932 u120 120)⟩,⟨Z814,Z1869,(R u57 Z2952 57),Z4067⟩,⟨(R u70 Z1099 70),(R Z2194 u59 59),Z3328,(R Z4145 u112 112)⟩⟩,⟨⟨Z187,Z1418,(R u57 Z2496 57),Z3739⟩,⟨Z578,(R u1 Z1647 1),Z2754,(R Z4000 u112 112)⟩,⟨Z882,(R u70 Z1940 70),(R Z3076 u59 59),Z4089⟩,⟨(R u71 Z1153 71),Z2239,Z3386,(R Z4163 u120 120)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1486,(R (R Z2591 u113 113) u122 122),Z3792⟩,⟨(R u6 Z638 6),Z1730,(R Z2801 u120 120),Z4027⟩,⟨Z929,(R u71 Z1994 71),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4113⟩,⟨Z1291,Z2299,Z3496,Z1291⟩⟩,⟨⟨Z437,Z1525,Z2656,Z3860⟩,⟨(R u7 Z703 7),Z1777,(R u64 Z2876 64),Z4051⟩,⟨Z1005,(R u57 Z2083 57),(R u64 Z3275 64),Z4129⟩,⟨(R Z1344 u59 59),Z2353,Z3591,(R Z1344 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1369 u89 89),Z2365,Z3633⟩,⟨Z457,Z1535,Z2662,Z3866⟩,⟨(R u71 Z726 71),Z1823,(R u57 Z2923 57),Z4056⟩,⟨Z1045,Z2140,(R u64 Z3281 64),Z4134⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1404,Z2395,Z3712⟩,⟨Z526,Z1576,Z2700,Z3942⟩,⟨Z849,Z1890,(R u123 (R u121 Z3026 121) 123),(R Z4073 u120 120)⟩,⟨(R u7 Z1118 7),Z2226,Z3339,Z4150⟩⟩,⟨⟨(R u70 Z278 70),Z1428,(R u57 Z2505 57),Z3763⟩,⟨Z590,Z1695,Z2764,Z4013⟩,⟨Z898,(R u70 Z1949 70),(R u57 Z3110 57),(R Z4098 u120 120)⟩,⟨(R Z1212 u120 120),Z2258,Z3433,(R Z1212 u120 120)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1509,(R Z2618 u59 59),Z3823⟩,⟨(R u70 Z667 70),Z1742,Z2811,Z4033⟩,⟨Z951,Z2016,(R u64 Z3220 64),Z4118⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2325 u105 105) u125 125),Z3563,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1378,(R Z2377 u112 112),Z3651⟩,⟨Z466,Z1547,Z2676,Z3882⟩,⟨(R u71 Z732 71),Z1848,(R u57 Z2927 57),Z4060⟩,⟨Z1057,(R (R Z2166 u105 105) u122 122),Z3317,Z4138⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1411,(R Z2433 u112 112),Z3718⟩,⟨Z554,Z1634,Z2736,(R Z3972 u120 120)⟩,⟨Z863,(R Z1901 u69 69),(R u123 (R u121 Z3036 121) 123),Z4079⟩,⟨(R u7 Z1130 7),Z2230,Z3372,Z4155⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1476 u89 89) u125 125),Z2564,Z3782⟩,⟨Z612,Z1710,Z2785,Z4017⟩,⟨Z909,(R u7 Z1971 7),(R u57 Z3118 57),Z4103⟩,⟨(R u57 Z1226 57),Z2265,Z3446,(R u57 Z1226 57)⟩⟩,⟨⟨Z391,Z1516,Z2649,Z3837⟩,⟨(R u70 Z674 70),Z1760,Z2818,Z4041⟩,⟨Z978,(R (R Z2061 u112 112) u120 120),(R u64 Z3266 64),Z4122⟩,⟨(R Z1321 u122 122),Z2330,Z3570,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1384,Z2383,Z3663⟩,⟨Z474,Z1563,Z2687,(R Z3923 u112 112)⟩,⟨Z777,Z1852,(R u57 Z2948 57),Z4064⟩,⟨(R u70 Z1091 70),Z2185,Z3321,(R Z4142 u112 112)⟩⟩,⟨⟨Z141,Z1415,Z2457,Z3733⟩,⟨Z569,(R Z1638 u128 128),(R (R Z2751 u113 113) u125 125),Z3978⟩,⟨Z875,(R u6 Z1918 6),(R u123 (R u121 Z3040 121) 123),Z4085⟩,⟨(R u71 Z1146 71),Z2234,Z3382,Z4160⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1480 u89 89) u125 125),Z2586,Z3787⟩,⟨(R Z627 u69 69),Z1721,Z2796,(R Z4024 u112 112)⟩,⟨Z925,(R u71 Z1988 71),Z3158,(R Z4109 u120 120)⟩,⟨Z1280,(R Z2272 u112 112),Z3472,Z1280⟩⟩,⟨⟨Z421,Z1520,Z2653,Z3854⟩,⟨(R u7 Z697 7),Z1773,(R Z2855 u120 120),Z4048⟩,⟨Z1001,(R u57 Z2076 57),(R u64 Z3272 64),Z4126⟩,⟨Z1328,Z2336,Z3577,Z1328⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1390,Z2388,Z3690⟩,⟨Z501,Z1567,(R Z2694 u120 120),Z3933⟩,⟨(R u65 Z821 65),(R Z1874 u5 5),(R u57 Z2953 57),(R Z4069 u112 112)⟩,⟨(R u70 Z1100 70),(R Z2196 u59 59),Z3331,(R Z4146 u112 112)⟩⟩,⟨⟨Z188,Z1419,(R u57 Z2497 57),Z3749⟩,⟨Z579,(R u65 Z1670 65),Z2755,(R Z4007 u120 120)⟩,⟨Z886,(R u70 Z1941 70),(R u123 Z3087 123),Z4093⟩,⟨(R u71 Z1156 71),Z2240,Z3390,(R Z4164 u120 120)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1487,(R (R Z2592 u113 113) u122 122),Z3801⟩,⟨(R u6 Z651 6),Z1731,(R Z2802 u120 120),(R Z4028 u120 120)⟩,⟨Z931,(R u71 Z1999 71),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4114⟩,⟨Z1292,Z2300,Z3508,Z1292⟩⟩,⟨⟨Z440,Z1526,Z2657,Z3861⟩,⟨(R u71 Z714 71),Z1778,(R u57 Z2915 57),Z4052⟩,⟨Z1013,Z2117,(R u64 Z3276 64),Z4130⟩,⟨(R Z1345 u59 59),Z2360,Z3593,(R Z1345 u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223141 ok2223141)
