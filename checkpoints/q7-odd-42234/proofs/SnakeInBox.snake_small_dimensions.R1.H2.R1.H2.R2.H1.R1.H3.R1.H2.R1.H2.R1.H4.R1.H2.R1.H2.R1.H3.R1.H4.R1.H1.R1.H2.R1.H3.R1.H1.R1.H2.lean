import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s1650183 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 139652339056726) (lf 141841429446674) (lf 141841429446674)) (lf 417827) (lf 122609976533143) (lf 2105529)) (node (lf 50031738724379) (lf 140200686117051) (lf 69825498701903) (lf 3219847)) (node (lf 1008911880453079196) (lf 127008023060679) (lf 108203214782563297027211302) (lf 3195211)) (node (lf 129204361715875) (lf 15906611405) (lf 69826572574799) (lf 3473791))) (node (node (lf 1679517) (lf 35737953443865) (lf 15101272279) (lf 8255266875)) (node (lf 4093878293) (lf 106115691421873) (lf 122610245099679) (lf 3293453)) (node (lf 95119098552483) (lf 110514274869385) (lf 7584161833) (lf 3391835)) (node (lf 12684992683) (lf 16040714443) (lf 131407411994831) (lf 105564391079976))) (node (node (lf 1220629) (lf 855787295844155546) (lf 122610379350171) (lf 115457101795695841518534718)) (node (lf 2080595991) (lf 6644392003) (lf 106390194929471083827036192) (lf 3211553)) (node (lf 126455515504802) (lf 58829040083011) (lf 109412288176133265261609034) (lf 3457383)) (node (lf 7449600047) (lf 123709085556937) (lf 111225898279995991999184944) (lf 1917034))) (node (node (lf 117658348617879) (lf 499741) (lf 6510321741) (lf 8657969249)) (node (lf 1318945) (lf 13423386818) (lf 811075) (lf 3391803)) (node (lf 8560118009301034123428) (lf 5167996997) (lf 925805) (lf 3539315)) (node (lf 62126769446953) (lf 6241804309) (lf 1007735) (lf 126456722931776)))) (node (node (node (node (lf 13020446866) (lf 131956025983066) (lf 13020446866) (lf 13020446866)) (lf 3825623077) (lf 122060220711062) (lf 17248887001)) (node (lf 87421711769747) (lf 140200551866527) (lf 69825364418591) (lf 3350935)) (node (lf 6644129827) (lf 127008023109831) (lf 131407143297191) (lf 3342673)) (node (lf 1053937981860438178) (lf 6376005711) (lf 69826438291535) (lf 102264782405656))) (node (node (lf 1433759) (lf 12416524441) (lf 14564384921) (lf 1711438235333132348)) (node (lf 12684861595) (lf 106115691323553) (lf 140202699579551) (lf 3244303)) (node (lf 11544101029) (lf 119310502125705) (lf 132506789404841) (lf 3440993)) (node (lf 15906250925) (lf 8781650092566125297862) (lf 140203773452495) (lf 123156577386536))) (node (node (lf 204821) (lf 4362575931) (lf 999920078253801626) (lf 140203773386943)) (node (lf 6375858207) (lf 13624729795) (lf 123710025179345) (lf 3195179)) (node (lf 57728185999397) (lf 12175328519692063703115) (lf 130307900137643) (lf 3457387)) (node (lf 16040468655) (lf 1080978823360118984) (lf 141303419363561) (lf 109963645616186))) (node (node (lf 84628054252200188107210772) (lf 105565801365660) (lf 123709890977997) (lf 17249067249)) (node (lf 53330676293661) (lf 56629748359235) (lf 7315677253) (lf 3350935)) (node (lf 8560118009301034107016) (lf 7315529805) (lf 893005) (lf 3219847)) (node (lf 106114751783081) (lf 1531274456747098180) (lf 1007715) (lf 117661166649416)))) (node (node (node (node (lf 110512261243017) (lf 131956428636256) (lf 110512261243017) (lf 110512261243017)) (lf 1387141674337452052) (lf 5973401625) (lf 1040507)) (node (lf 120409073901723) (lf 1144019871287591070) (lf 123710025195679) (lf 3547567)) (node (lf 93469629776035) (lf 1646665) (lf 1071984270166769830) (lf 3473749)) (node (lf 3020251173) (lf 6375989319) (lf 132507192090831) (lf 119856968712216))) (node (node (lf 1204243) (lf 94905178124558541550665770) (lf 14564270233) (lf 2089087)) (node (lf 14832378013) (lf 9445602264933595545776) (lf 1843297) (lf 3277079)) (node (lf 1324114368627269666) (lf 128107132035209) (lf 16175145161) (lf 3375461)) (node (lf 8707709976289488486564) (lf 62128917192781) (lf 8855513644349823500462) (lf 139649252048936))) (node (node (lf 10470228117) (lf 499771) (lf 122060489179290) (lf 140203706269886)) (node (lf 14966595743) (lf 4899512387) (lf 9445746397716005191888) (lf 3211569)) (node (lf 101716168335525) (lf 120410416439491) (lf 1071986469458493610) (lf 3441009)) (node (lf 12819226791) (lf 745555) (lf 132506789224625) (lf 126456320278586))) (node (node (lf 101715631349897) (lf 69823350956091) (lf 121510666272924) (lf 17248952545)) (node (lf 106113677910169) (lf 56630687948871) (lf 1603340847951921188) (lf 3547567)) (node (lf 58827831861283) (lf 13758980293) (lf 131957302051020) (lf 3441021)) (node (lf 132503030833321) (lf 1531274456746983444) (lf 811059) (lf 128656283091016)))) (node (node (node (node (lf 368669) (lf 139653412798566) (lf 368669) (lf 368669)) (lf 1515577) (lf 6510288921) (lf 8523833451)) (node (lf 1946378261) (lf 96718788228421268288241712) (lf 140202833862863) (lf 3178765)) (node (lf 3020234789) (lf 99135754527527676485877828) (lf 7047274569) (lf 3424599)) (node (lf 7315267629) (lf 14966989007) (lf 132507192058031) (lf 131951596797976))) (node (node (lf 10134659219) (lf 103916399583387) (lf 51133398212635) (lf 115457138711704186634747966)) (node (lf 1302559) (lf 9445602263833815416992) (lf 53332555735073) (lf 3195163)) (node (lf 127005338427555) (lf 8560262138234951729288) (lf 1080992019110232232) (lf 3506533)) (node (lf 7449485359) (lf 12396716473473078771788) (lf 1974385) (lf 1753174))) (node (node (lf 118207768879251) (lf 532541) (lf 761947) (lf 8658083905)) (node (lf 12819095703) (lf 598085) (lf 9445746397715736690848) (lf 3473717)) (node (lf 101716168319113) (lf 1053955576194228418) (lf 7584194667) (lf 3391859)) (node (lf 1450033) (lf 5839151171) (lf 8892402629997261095088) (lf 109964048269376))) (node (node (lf 7969822186296669536392) (lf 69823216705567) (lf 69825498701915) (lf 1157564758318907584)) (node (lf 123708011454621) (lf 118210990497987) (lf 1892455) (lf 3424585)) (node (lf 102815948431523) (lf 14832771277) (lf 1957999) (lf 3359103)) (node (lf 1080961229026328744) (lf 103367511432038939215151126) (lf 8523800663) (lf 123159664394326))))) (node (node (node (node (node (lf 1335443) (lf 123159932829786) (lf 1335443) (lf 1335443)) (lf 417811) (lf 122060287959238) (lf 1908953)) (node (lf 50031738707987) (lf 140200686117039) (lf 69825498701855) (lf 3227907)) (node (lf 2885984291) (lf 118211393151171) (lf 131407277777095) (lf 3342667)) (node (lf 129205167055019) (lf 8707854109071898132676) (lf 69826572574767) (lf 3506559))) (node (node (lf 1679533) (lf 106115288604825) (lf 123709622509721) (lf 8255135803)) (node (lf 6241624093) (lf 106115691389105) (lf 140202699612367) (lf 3326221)) (node (lf 94569275629730) (lf 119311039013063) (lf 7047028777) (lf 3440987)) (node (lf 15906218155) (lf 14966972615) (lf 131407411994799) (lf 109962437656616))) (node (node (lf 1677893651) (lf 103366643761306) (lf 121510733373595) (lf 141304358887647)) (node (lf 4228112411) (lf 97322144410151951708749891) (lf 106390194929469984315408416) (lf 3277089)) (node (lf 1384489) (lf 58829979623499) (lf 109412288176133265261609002) (lf 3506535)) (node (lf 11879702699) (lf 132506252353741) (lf 111225898279995991998988336) (lf 1966192))) (node (node (lf 117658348609682) (lf 106115557187757) (lf 6510321693) (lf 8657969217)) (node (lf 53328528793625) (lf 13691822274) (lf 811043) (lf 3440955)) (node (lf 8560081976655523119240) (lf 7315497035) (lf 7584194637) (lf 3252619)) (node (lf 11215908654132681343016) (lf 5570600981) (lf 974947) (lf 128655746220096)))) (node (node (node (node (lf 40134926082057) (lf 139652607492186) (lf 40134926082057) (lf 40134926082057)) (lf 4094058533) (lf 1777753) (lf 17248886969)) (node (lf 120407194837147) (lf 864796144299262110) (lf 123710025195735) (lf 3449251)) (node (lf 11208532131) (lf 963883583378350274) (lf 130857454854342) (lf 3375445)) (node (lf 1053944579064430763) (lf 7449747535) (lf 69826438291503) (lf 105563317338136))) (node (node (lf 1695903) (lf 105565532782744) (lf 15101272265) (lf 1711438235333001276)) (node (lf 14832345243) (lf 141300197728433) (lf 8265145767599913156766) (lf 3260687)) (node (lf 1368103) (lf 128107132035269) (lf 15638257865) (lf 3473761)) (node (lf 12684992677) (lf 1712209) (lf 140203773452463) (lf 126455112319016))) (node (node (lf 237589) (lf 4362575931) (lf 122060556427418) (lf 140754603065566)) (node (lf 10805829787) (lf 111063963566275) (lf 123710025113761) (lf 3260715)) (node (lf 57728186064937) (lf 120410416455883) (lf 131407411765419) (lf 3285391)) (node (lf 11745452199) (lf 1080987069898670284) (lf 141303419363505) (lf 117660227125306))) (node (node (lf 84628054252200188107194376) (lf 103916332482716) (lf 123709890977949) (lf 17249067233)) (node (lf 53330676293657) (lf 56630151028807) (lf 7315677221) (lf 3408193)) (node (lf 1400875) (lf 6241755205) (lf 892973) (lf 3375485)) (node (lf 132503030849705) (lf 1531274456747098132) (lf 1007699) (lf 119860189937736)))) (node (node (node (node (lf 11275534473) (lf 139653010145376) (lf 11275534473) (lf 11275534473)) (lf 1387139474911428628) (lf 53332287348809) (lf 1007723)) (node (lf 120409073868947) (lf 1144019321196232862) (lf 123710025162959) (lf 3383707)) (node (lf 1351717) (lf 44535120453701) (lf 130857387475110) (lf 3490133)) (node (lf 4094009387) (lf 7449862223) (lf 132507192090799) (lf 123155503644696))) (node (node (lf 1812111379) (lf 94905178124558541550665754) (lf 1008925627905540248) (lf 70927023726687)) (node (lf 12684861589) (lf 9445602264933595545760) (lf 53332690051153) (lf 3424537)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 16175145129) (lf 3391845)) (node (lf 1433647) (lf 62128917192777) (lf 9372026984762365821102) (lf 1523770))) (node (node (lf 1237015) (lf 4094124077) (lf 1810525) (lf 2105473)) (node (lf 10671579287) (lf 565315) (lf 8302034753247350751392) (lf 3375413)) (node (lf 101716705222823) (lf 129207314800843) (lf 129758144315562) (lf 3457393)) (node (lf 16040452263) (lf 680003) (lf 141303419117745) (lf 128655343566906))) (node (node (lf 6789122479188201341064) (lf 69823350956079) (lf 123160135041180) (lf 17248952513)) (node (lf 123705863954585) (lf 12027664488512367419458) (lf 1603338648525766692) (lf 3391811)) (node (lf 10994520702001000833058) (lf 14832738507) (lf 131957302050988) (lf 3473789)) (node (lf 132504104607917) (lf 1761367) (lf 679987) (lf 131954818023496)))) (node (node (node (node (lf 630829) (lf 131957099724906) (lf 630829) (lf 630829)) (lf 4362543145) (lf 5973286937) (lf 8523833435)) (node (lf 2214830101) (lf 96718788228421268288241696) (lf 140202833862815) (lf 3195149)) (node (lf 3020234789) (lf 99135754527523827993837576) (lf 7047274537) (lf 3473751)) (node (lf 4094009381) (lf 16040730831) (lf 140203907735759) (lf 139648178307096))) (node (node (lf 10403094675) (lf 105015911211163) (lf 104576584825608357357961290) (lf 115457138711704186634616894)) (node (lf 2214846487) (lf 4765294659) (lf 106390194929471084095537232) (lf 3244315)) (node (lf 95668787273890) (lf 8560262142083443769480) (lf 1925227) (lf 3359079)) (node (lf 4228243499) (lf 123709085573321) (lf 62129856946257) (lf 1785946))) (node (node (lf 118208171548823) (lf 4362575917) (lf 6510321741) (lf 70927023743073)) (node (lf 14966579351) (lf 630853) (lf 9445746396616225063072) (lf 3506485)) (node (lf 128105521160357) (lf 1053962173398212802) (lf 7584194667) (lf 3424627)) (node (lf 62126769446959) (lf 5839151123) (lf 9445818464107209818288) (lf 117660629778496))) (node (node (lf 7969822190145161576584) (lf 11732417495893935505438) (lf 53332690001999) (lf 3162371)) (node (lf 123708011454617) (lf 127007083520195) (lf 108203214782563847118798918) (lf 3457353)) (node (lf 129204227498147) (lf 15906513101) (lf 62129856929895) (lf 3383707)) (node (lf 1080969475564880044) (lf 103367511405016791359471638) (lf 7986798679) (lf 126458199326806))))) (node (node (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (lf 3959840803) (lf 122060287959190) (lf 1908921)) (node (lf 10404224882845128286226) (lf 140200686117023) (lf 69825364451415) (lf 3260675)) (node (lf 2886000675) (lf 127007486173379) (lf 131407277777063) (lf 3178833)) (node (lf 129205167022243) (lf 1695823) (lf 69826438324327) (lf 92369177608216))) (node (node (lf 13691617436) (lf 12953526441) (lf 14564384969) (lf 8657936477)) (node (lf 10805813403) (lf 106115691389089) (lf 140202699612319) (lf 3162383)) (node (lf 11275640994) (lf 114912455614601) (lf 62129453998121) (lf 3318163)) (node (lf 11879686309) (lf 16040714439) (lf 140203773485263) (lf 117659019165736))) (node (node (lf 172051) (lf 104466155389082) (lf 122610245001371) (lf 141304358887615)) (node (lf 6375596059) (lf 13356277955) (lf 141302345490653) (lf 3227943)) (node (lf 26940786663461) (lf 58829979607107) (lf 131407546245323) (lf 3359083)) (node (lf 11879702695) (lf 132506252353737) (lf 111225898279995991730552880) (lf 2080894))) (node (node (lf 1253401) (lf 106115557187741) (lf 761933) (lf 8657838145)) (node (lf 53330676293663) (lf 13691846853) (lf 7181492323) (lf 3522875)) (node (lf 8560118005452542083208) (lf 5436448837) (lf 7584194605) (lf 3449251)) (node (lf 11216124826914795126824) (lf 5973254165) (lf 974931) (lf 131954281152576)))) (node (node (node (node (lf 145138219417609) (lf 126458870415456) (lf 145138219417609) (lf 145138219417609)) (lf 3422855189) (lf 6510288983) (lf 17248755897)) (node (lf 120409073885339) (lf 1144019871287689390) (lf 123710025195727) (lf 3482023)) (node (lf 11476967587) (lf 1035941177416278210) (lf 130857454854310) (lf 3391829)) (node (lf 1053944579064422562) (lf 5302214727) (lf 132507192090855) (lf 109961363914776))) (node (node (lf 1695919) (lf 1531963) (lf 123709622395033) (lf 1711434935858593852)) (node (lf 10805813397) (lf 106115288670369) (lf 9371954918370892693662) (lf 3293455)) (node (lf 56627600613411) (lf 128107668906181) (lf 15638257833) (lf 3490145)) (node (lf 15906218149) (lf 62128917192783) (lf 9372026984762366017742) (lf 128654135607336))) (node (node (lf 86321931657363) (lf 4094124077) (lf 999920078253801626) (lf 140754603065534)) (node (lf 10805829783) (lf 1613893) (lf 141302345474209) (lf 3309867)) (node (lf 89464347790445215167578120) (lf 120410282221763) (lf 130857723322570) (lf 3375473)) (node (lf 12819226795) (lf 1080987069898670280) (lf 141303419347153) (lf 119859250413626))) (node (node (lf 101715094462601) (lf 105565801250972) (lf 123160135155916) (lf 17249067201)) (node (lf 10625612834976808796184) (lf 56630687899719) (lf 7315431461) (lf 3440961)) (node (lf 32438613270563) (lf 7315628109) (lf 132507057873101) (lf 3391869)) (node (lf 132504104607919) (lf 1531272257321074708) (lf 1007667) (lf 123158724870216)))) (node (node (node (node (lf 13423018121) (lf 128658296356966) (lf 13423018121) (lf 13423018121)) (lf 1387141673934684180) (lf 53332287348761) (lf 1007707)) (node (lf 837756402579759250) (lf 1581121) (lf 140202833862871) (lf 3211529)) (node (lf 2751766563) (lf 48933166964805) (lf 1908841) (lf 3359063)) (node (lf 7315234859) (lf 14027448523) (lf 140203907735783) (lf 126454038577176))) (node (node (lf 1812127763) (lf 94905178115550791936065562) (lf 1794139) (lf 69826438225983)) (node (lf 14832345237) (lf 9445602264933595480224) (lf 53332690018385) (lf 3490073)) (node (lf 127004935774371) (lf 7969930299079227113608) (lf 132506789159081) (lf 3424613)) (node (lf 3288719399) (lf 12396644407632502292552) (lf 9372026984762097385646) (lf 1572928))) (node (node (lf 1252017190694215698) (lf 4094124061) (lf 6510321755) (lf 8658083953)) (node (lf 12819095707) (lf 5167980613) (lf 9445746397716005191840) (lf 3391797)) (node (lf 97318121824393) (lf 129207314768067) (lf 130857655943338) (lf 3482023)) (node (lf 16040583343) (lf 679955) (lf 9445818464107210014928) (lf 131953878499386))) (node (node (lf 7969714099905612644488) (lf 69823350956063) (lf 1826911) (lf 17248821441)) (node (lf 123708011454623) (lf 12027736546106405347394) (lf 1603340847549022244) (lf 3342663)) (node (lf 10994736874783114616866) (lf 15906480331) (lf 130307833036972) (lf 3506557)) (node (lf 132504104607913) (lf 103367511432038939215151174) (lf 13651140118577370775602) (lf 139651399532616)))) (node (node (node (node (lf 147339658756124) (lf 139653681234026) (lf 147339658756124) (lf 147339658756124)) (lf 4362543129) (lf 53332287234073) (lf 8523833403)) (node (lf 4093911069) (lf 96718788228421268288176160) (lf 122610245099727) (lf 3244301)) (node (lf 335909) (lf 99135754527527676485861384) (lf 62129454243913) (lf 3490135)) (node (lf 11879686315) (lf 13893198023) (lf 140203907735727) (lf 1376296))) (node (node (lf 10403111059) (lf 104466222637226) (lf 104576584825608357357961242) (lf 115457138711704186097745982)) (node (lf 4228128799) (lf 6644342851) (lf 106390194929471084095537184) (lf 3277083)) (node (lf 126455112851618) (lf 8560262142083443753096) (lf 61030076801099) (lf 3408231)) (node (lf 7449468971) (lf 132505178595529) (lf 62129856913489) (lf 1835104))) (node (node (lf 118208171532435) (lf 4362575901) (lf 794717) (lf 70927023743041)) (node (lf 14966841503) (lf 112713432342723) (lf 843875) (lf 3522869)) (node (lf 101716705222793) (lf 1679437) (lf 893035) (lf 3473779)) (node (lf 62125695672361) (lf 5973368901) (lf 9445818464106941382832) (lf 119859653066816))) (node (node (lf 7969822190145161560200) (lf 106115691405487) (lf 69825498701911) (lf 3187075)) (node (lf 864779649745649816) (lf 118211393167559) (lf 108203214782563847118798886) (lf 3490121)) (node (lf 129205167038635) (lf 14832738501) (lf 69826572574827) (lf 3408255)) (node (lf 1080969475564880040) (lf 103367511432038389123694614) (lf 2105577) (lf 128657222615126))))) (node (node (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (lf 3959840787) (lf 118761685827734) (lf 1777849)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 69825364418639) (lf 3326211)) (node (lf 3422904355) (lf 127008023044291) (lf 128108608413863) (lf 3211601)) (node (lf 837765199746654370) (lf 5436465227) (lf 69826438324271) (lf 1245208))) (node (node (lf 148439304618014) (lf 12953526425) (lf 119311441666201) (lf 1711438235333132380)) (node (lf 10537361557) (lf 141300197744825) (lf 140202699579599) (lf 3211535)) (node (lf 11544076450) (lf 128107668906183) (lf 16175145191) (lf 3408225)) (node (lf 12685025453) (lf 16040845519) (lf 140203773485231) (lf 119858042454056))) (node (node (lf 1946361877) (lf 1548349) (lf 122060556427466) (lf 141304358756543)) (node (lf 4228112407) (lf 13624713411) (lf 123710025212065) (lf 3424553)) (node (lf 31339370061861) (lf 12175328513094859710530) (lf 131407546245291) (lf 3391851)) (node (lf 12819243183) (lf 1008921229322191048) (lf 111225898279994892218925104) (lf 105565599039546))) (node (node (lf 13745439023113) (lf 105565801365676) (lf 761885) (lf 70926084087873)) (node (lf 35736342732825) (lf 1630279) (lf 7181459523) (lf 3277119)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 7584194605) (lf 3187075)) (node (lf 106114751783085) (lf 6241689621) (lf 974899) (lf 139650862661696)))) (node (node (node (node (lf 145140366901257) (lf 128657893703776) (lf 145140366901257) (lf 145140366901257)) (lf 1387141674337452068) (lf 5973401673) (lf 140753059381432)) (node (lf 120407194820755) (lf 1144019871287689374) (lf 140202833862875) (lf 3514795)) (node (lf 11476983971) (lf 1035945575865442498) (lf 127558852591782) (lf 3424597)) (node (lf 1417261) (lf 7449731147) (lf 140203907735787) (lf 117657945423896))) (node (node (lf 13825851550) (lf 34638576115739) (lf 15101272217) (lf 1711438234393477180)) (node (lf 12684894365) (lf 7121298999747529801888) (lf 9371950412022486253726) (lf 3326223)) (node (lf 56628003282983) (lf 128106595131529) (lf 128108608430249) (lf 3514795)) (node (lf 15906349229) (lf 62127843418185) (lf 9372026984762366017710) (lf 131952670539816))) (node (node (lf 10470203538) (lf 4094124061) (lf 120960977551514) (lf 140754602934462)) (node (lf 12819112095) (lf 4899512387) (lf 123709622460577) (lf 3178801)) (node (lf 97318121824421) (lf 129207314784459) (lf 130857723322538) (lf 3408241)) (node (lf 16040452267) (lf 712787) (lf 141303419314385) (lf 123157785346106))) (node (node (lf 101715094446217) (lf 1564735) (lf 123160135155868) (lf 141304358772929)) (node (lf 88521357631641) (lf 56630687883331) (lf 1603340847951921220) (lf 3522881)) (node (lf 58827831877675) (lf 14027432139) (lf 132507057873069) (lf 3416479)) (node (lf 106114751766697) (lf 1531274456344330260) (lf 811091) (lf 126457259802696)))) (node (node (node (node (lf 13423149193) (lf 131956831289446) (lf 13423149193) (lf 13423149193)) (lf 1387141674337337364) (lf 6510288969) (lf 1007675)) (node (lf 1286173) (lf 35738356162593) (lf 123710025162911) (lf 3227913)) (node (lf 303139) (lf 57729796874311) (lf 7584161895) (lf 3408215)) (node (lf 4094042157) (lf 14027448519) (lf 132507192058063) (lf 128653061865496))) (node (node (lf 3422740499) (lf 105016045559963) (lf 52233044189259) (lf 115457138711704186634747998)) (node (lf 14832607389) (lf 9445602264933327044768) (lf 53332689952801) (lf 3162395)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 15638012073) (lf 3457381)) (node (lf 4228259887) (lf 12396716465226540220488) (lf 9372022478413690945710) (lf 1638472))) (node (node (lf 87421443301523) (lf 4362575917) (lf 6510321755) (lf 8658083937)) (node (lf 14966579355) (lf 5167980613) (lf 9445746397716005126304) (lf 3424565)) (node (lf 101716705222821) (lf 981897982156300482) (lf 1941613) (lf 3359091)) (node (lf 8781505959783715651750) (lf 6107619411) (lf 9445818464107210014896) (lf 139650460008506))) (node (node (lf 7969822190145161576596) (lf 69823216705583) (lf 53332690034775) (lf 141303419248833)) (node (lf 123705863938201) (lf 113812943986883) (lf 1603340847951675428) (lf 3408201)) (node (lf 102816082665643) (lf 14027432133) (lf 131957301805228) (lf 3539325)) (node (lf 864788446912544936) (lf 103366625961301253300994070) (lf 8523800679) (lf 119861129461846)))) (node (node (node (node (lf 1417373) (lf 139654083887216) (lf 1417373) (lf 1417373)) (lf 3825541145) (lf 123709622509769) (lf 8255266907)) (node (lf 6241394717) (lf 96718788228420168508112928) (lf 140202699612375) (lf 3260685)) (node (lf 368677) (lf 128106595147973) (lf 7584161865) (lf 3359067)) (node (lf 11611234469) (lf 14966972619) (lf 140203773485287) (lf 102265856147496))) (node (node (lf 84672462880915) (lf 104466222637210) (lf 122610379350219) (lf 115457138711701987074490430)) (node (lf 6375612447) (lf 5033746499) (lf 106390194929471084095471648) (lf 3178785)) (node (lf 126455515512999) (lf 1663051) (lf 61030076801067) (lf 3424615)) (node (lf 4228243495) (lf 132506252353743) (lf 111225898279995991999184976) (lf 1884262))) (node (node (lf 86871620378770) (lf 499757) (lf 6510321693) (lf 70927023611969)) (node (lf 8191210140627843104918) (lf 112163609419970) (lf 876643) (lf 3359035)) (node (lf 6789194545579406164104) (lf 5436448843) (lf 7315742797) (lf 3506547)) (node (lf 62126769446957) (lf 5973368853) (lf 9445818463007429755056) (lf 123158187999296))) (node (node (lf 1269787) (lf 106115691405471) (lf 53332690001951) (lf 3195139)) (node (lf 1008894837821505688) (lf 127007486189767) (lf 108203214755541699262988326) (lf 3162443)) (node (lf 102816082649251) (lf 15906480325) (lf 69826572574823) (lf 3441023)) (node (lf 483379) (lf 122610110881991) (lf 2105561) (lf 131955757547606))))))
set_option maxRecDepth 524288 in
private def p1650183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27162908938938718e44e0c2710f6926fe3dc85f90f890a3e40c85f90ff50a361478029051902763b8872908c618ac04e84bc82b70c2c1cb83a50bb105660ad8159067926f61d9857b0a3a156c2df49bb881a24ca4dcc7d304961f8a4dbc37b078d26d6332896a920b1374482417187a2105c0b847598eb217d24d9c59d050e19324d8c2d90f6d26be0f5859d0bb926b625484a7005d26ae20b83d1126d26a6254802e934f0a1401749a583fe1eca440c2d9110213bc346875c93470a0c01749a1805e2184254864e933f01243c3499b823a266c4a3499d81b210223b3c4dd09be2052352c7670d49266e44a820e93330b1c1ac46e789f61b9c277493d8bea24f41fa4997804e0154355874b0d6126560ff820e93270fa439b84f292df17ec4b7499184a2263e3b8862c931b184c2ae86269317184449349898c22189a4c3c1e10b8d261628b84ee9307158416c89818c4e23341f4470f8eca1c3a4bfc59f0c9525f6330851f0c4e25ee41284f08e6b1d9439a46b38eca1aca4bcc9790f01256e30885611196256c31346f98eca1be24bcc74109f524ae002803d125525de30c863892eb0014183805f081125ce26e8561121525c611182ae8edb1dbc3b6496f87ea13ec3a0871a9283104c4a0496d8af215323b6c76d0c4d25ae12c862a92d31d543a9489b87660c62389c713113608424b3c2710c7125962ac84df09e11aa635480268e5b1cbc39649638c26156c3134961800a024c495486f90de150a4afc56109dd257630b82510c5522ce30b88b292b7221c3b549598eee1b7410747798ef2255e3bd874c92ab16d42a6495391ba18aa4a8c8dd0c6d253e25e862b129b22ac393494b8af6252627284fa928f047444149318c3224c20a2c1450b81251602482129287105c4a0c3b309751cfe3b2873e927f04741078895110924f638b876f0eb124ee39384bc90a317ec1e782ed05b20fd442883e8917b22f4497493983c2170249bc2d907d124d6330862692670f3c1f449318afa18da497c3cf07d5038e07184c0925b0d64223492b86b21142377c6130c591a4634886ee92530d64227492788fa18da492c3cf08ba0fac466862c92470ecc33085c6924318b4412c8250e69247e1d985be923b199c1d985c69237194c32549198b0a13f248bc2d709dd24562ae862c92271574314491188be214e1e983d5107d19fe3b4867e8d031a041698852908f211c01348b5809222d234cc6990039243e1e7890d80920faa485c2d909dd19f645084ee8cf719f433d490985da0fd2483c0490421241616c817189de1cdc1f4416f82de05c421e843b0102020c1a28343107d18f632e82710c791bfe3b386fe84d30b1c1b882e284cf09a400f826692071664480c1390a1923fe325864f050a21fa470c30911c123f6285850f0b3204ea47dc8fb0fda10843f448fb884a10ac3fc48f986fa0b8a479c8f30a3e14843d148f78b32177247ac5170ff501ae10f800b00d523ce3f985230f5d23c647787ef0a461eaa477c5190a361e8a476c0cd01b20ad2475c3a1072a1772474c0fb00f510b621684d891cf0bfc28548e58b5200ba43ac59910e9238e2ef81c90ba91bee3aa86fa91c3165c28548df8c4e2376449876a91b7163c435488f911e0fd238cc7650e3122f642883f48e2b1dec38a46e7910e1cc213dc02704f61aac3a586e68d5f0bb427d4389871222f2344c0270d121aba46cc25104651a2e34583f08e1b1c343b7872691af0b1418648d58bee162431b48d381260912363c7650d8d234631588cf904a1b5a466c8250e1d232e2bf84dd09f5232623e85f90c75231e25388c58b52192a461c3010a1523060e8802e8d171c3c261868b0e5122fe36a86ea917b0e2c31b46d58ede1b5245dc48b080922e637b87338ede1cca35ac72f0d691ade3b386b6872718ec1c986388d4f009c04386a70d731da435c48b783ea0ada45ac3cf07d922ce125862a916317d4369877b0ead22be24e835308a122b62ca864c91571dbc3b648a991261b4a453c4a1081122961aa84508dbb1a4436e48a3844a07d40b3468f8d1e1c4a450c3ed0e6f1cdc3aa8710913f084c44ec71311371cbc36d48998dee225e3b7870c912b1a3436c48938ef61de2448c49f08111b163b186c48dbf08c4349c6930dbd1bf634786fc911f1c643b2877e911b0c04287488b8d7a1b2e3a586ca911307fc128820e910f1dec39d488585b213ca441c4dd09e1220630f83d10be921fe1d2886c90fb16ac43dc3a5005d21e60c2855490ef04d4296850e90eb165c01748738b1a1552438c4df0aba1502437c76b0e8b1dec3a2486d83aa00ba435c6690c9521a612c86590c51219e2bd880c90cb0dd42274863812200ba430c289050e00ba42fc0490f251d063aa8740905320a4000485d851212a4328485b8126112a346c68d0e6d2146428871490b30bb43f64857894a2156251802e90a719fc00048518d261c2a41ec001023e20f2427c54f0aaa06bc1ba8024909b0744088484b869e0092424c5a5005d211e353869b803a1a0434d467b8cf60002422c3550aa5210e0228841809620fe000883d803a19ec3b3869890770d4c41cc4a3088d20de2b0883584b218a2419c301080520c616c87ec905f17ec27d482d85ee20ae1a882ca9053009c33f87690d4d209e3538026904b1a2c3b84823858e1532410c01102c9) (q (ReplayFast.packedGroup 6 0x23240de847509061204556840b082e26543d287a30d3e1af42018a87060208643d5860f0afe14c43d749958ee210d4128899504322a724cac1bd0dae07fc4ca8a8f04222a1c08a83df0d7a1ab4365853f02e92ab622e895d0ed6224c31d8481090618e412881ff0d2608c40de82330ee21b5c387843515521a7c41386bd010e012c10a83eb020612e2555c04b04292a1e0ff8a89150e0842554c3d5008a0faa528c22d122629443de4aa78e821a8a552c4dd127d223e243888f11a929463ce8aa7043211744ae8a51153b102c3b886d70e6a1dac0ff8251023a183c10a8515009601141ef83e50d5613dc27184e10ad615a441f4a51954e087c10c845d12ba09443c3876b11261dd43968a9b0ee21c6436b870f0e6a09dc13c81ff023a2a7410a8045154a11f41e78a5107f12a963b88735154a1fa441384310db2183c356851511512a963b887350ed610a43078515154a209a553c45d12ba1dc436b87689537120454d4aa591521b6435584f3040a1a0236cc4e309c219fa35ac47d151512e61e983d50cfd01ae36d86b50d1e1b6437d868d0092106400582d9153a01ac25c831c9547043c0c34a5184f2294245fc249117d2a861e78800953f0b641f64a9d85b2148c1f485ef11092a6e1c484ba953310344974a9785b213da54ac57f0fc12a4e3f1857d0fc92a4616c83f0951f093408c8994951b109419e48bf8092284c45f821082f705ec2a74a8b879e0fe2544c1ff049e012c10846c98d721b240ba8235150f00cc0434a858d92209a541c00b06392a0608e84f68d4f02640de86a694ff0e7c4cc4a7d8b1a142a22dc45f08b61a6a454c5ef07c613ca44fc049113e24321c3c2c11152137c271867f00021b0438180ed097e0d7c1c3834694f70f4c1ea867a94f3089c3c34a7792861e6220ec3b3083a12ea486c419121929d6024878494e715641d9857d0b7d0c5618a8313097529c607684c2825b04bc096882894df1eec23c87bc94db206c1d987f094d70d1c37f869894d3103420787ec94cf078410d829894cb13942c2872114c71df431b4a61874a0c2a52fc27904ee211a52ec083107d296e10c821094b3137426f87d10b3e1f4a52bc1ff0e4105be378874502de150a35dc2010d061aea52ac4dd09c6292a529c61d0c46202a528c277132d293e3dc840d0f79293607686878d0e1b0a525c38d05ea000437a4a4988b60b6c1f44a4589c22912523c6bf01d922a61388765115218ea522c4e310511d9612487649487187451f4a419482290c40184850ff1290e23c847d0fed2906409880108ee202a51fca210f6528f61cc83a3067528ee0c2857294730ec41d68846946f184c3e04a358aba1f02519c1cf03a60442518c1390a2528be4fd854c945b185c30987d280c3036c0304a2b8c2a184c403491989ca17dc48c4a29901e115c4034a2780be101a512c7b31442288e2fb87be9443270431d4a17942e287e2ae881c943b1f0c49887c0943715ec2a04a1981ae025250bc99b103928563b3855d09dd266e26f84ee931715842ae881a92b70e9c2da8925805212b2489c6170c221f5a433c867101d08863ce82210f0d232e30a86170f9921460ce854e906f094430b85610ed2233c314477b804202523b7c54d0ec215da091c10d02451da608e88888ecb07fc10d811d041d1d8e1aa82ca8ec315340d185548247067c091411b8236220a3afc65512b51d7628d899a8eb710344924759881e21423abc663106d1d2e32b898a8e5f145c46547258c26244a374c1c314290076374801c80031ba400040278e4a009a34fc74b0d3d1a1e3a586868d0b1d2c34246838ec61a0a34bc7630d2d1c063b487008d931da436446ad8eca1ab2390c76f0eb10b0e3b782c28e3f1dbc39046e18ede1b82355c77b0d551bc63bd871e8dcb1bc4372471d8e5e1c722fac7610be91bce3af85f48d5b1d6c2fa46ab8eae17d2351c75d0be90b0e37982c2804f1ab4013469f8d56009a00ec6a300391a7634e801c8d0f1a7c00e40018d0e0002342c68500011a0e341800082df18840b7495b8a2e256a440c4df110124fe291893e92fb15844be46e789ba1b9a482c519120925ce28e8972937b19844de498b8bf2262a465c5f7119518f630e863c93c708a44f149c78a2e271a4edc22913b5251e28d894690d3184443448718c2621c24efc19f13bd26661b88998942b06740fd4a1381d6087414d4a11816e11cc507c02304d92836008807a94170d4c2a64a09874e0e642ee4a078bae0e6c2ef4a05862616fa3aac3530b4215323a4c7550e91280e008807c9403224c49846d78eca1b5a3a3c76f0e8d27fe05282b293fb035c11f49fb8ada15bc01246a58d4a009a4fcc4950c9d2526176894893ef118c130862a93eb120c31d49f3808e098410846a1803a1c9435049f18c2627be2ad8628899f133c2ef47538bae0dec2ee472b8ea61d5439549ed81a20ada4f5c8ab0e2d27a6058802493cf1844314467f8cfe00024f2c1830479278e29b84310c1d278601d80a7009d277e086812693bb043c11e47798ef217024edc011086201ea4ecc61508ae189a4ebc537084a183a4eac5850c6d274e0c2823c93a30be420349cf848e0ac24e6c0cb014a03fa4abc0f50122037a39dc9570e75272e2e08629139322ac3a74573848a08f4054884e8ae315c40118572938f13742fb857f09f9) (ReplayFast.packedGroup 6 0x18dc28b84dd0ac2065c3a8874f0e6a22ac44184ef0c4e18a41b580a3033609da0cbc6110caa15fc2fb81310c6e0e440cb86390d2e032428b84dd0ac216fc35286890e0a1bd40da84ef0d1a1dcc313836709660ed20dac39105760d94179847d076904c62bf851709ba195430885610efe1df43c087350e7e22ac4b4888309de271c09886270c5217040cd836b036a028c34d86d110d2078a0cbc57f0bee145c26e86550c2215840cb86370efe1e0439a8969140a13ba0cbc1970afe17dc28b84dd0caa18442b087510e9e1d3439a88ab1126220c27786270c5218e40cd82d701461a5c13bc69b04ed065e2bf85f70a2e137432a86110ac216fc2e083af062613bc398868d11261dcc31c86270c521a5c13b80a3032e1a6a34bc57f0a2e19542b081bf036e271c39d85c08b8723fc20145bd84a21164108889d07d5159e25385a90ca114fe069805e84ef0e4406488268087010c1018210849b096410e86d70e6a085c1078047008617c410084f109e615a42b582d1107d064607d807c829b1634286414b87a210f2013c0270f390316081819102e9009e00782770f86052c128861d03fe047429085610c521dc43b587350dae1a4c44984f1046609341c980c5004e209a0a5c2770c6a1f0c30e84b1106e159c3b887730ed61cd436b896911260474290856102da0534556814b15021a6c1c482d90e0e0ed213bc2510c3a1f0c13b863b0efa22ac29f42778f86159c30e876b112618dc2c081ff04a21dc436b873504ee09e4413811d0a42158401384f08acf094430e853f8ac218a20a5c5bf0296170a01ac035151512e63b586f1087512d6372877688c71a3c3794461843a241a1efc31f058a0b7a1c5c521070f04744b24369913a0fb21a0c5590f810af631b89310afe205212ac493005d093e34686a2849b187413b85830c7107762728720837b0074384416d83fe093c555414d85b6158c540414980920fb20a3c46304aa18aa0a2c5670c5104c64e38561028a220a08cc2c706e20b7a08ac6c912b9003e00787c481db137440c409b8dae0842007c00f0f79009e08e8a870db1003e3ce82510c3a07fc1c3800f13ee11744ae876b0d26224c119863b072618e406281ff0ed61a4c11881bd04661dc436b80270d3e209c36686bd0a7e0f5425c8087022a2aaa041c8cf12b9003e00789c08033087c483400f8ce6003c00c845d08f21f0c0ff825112ba1dc436b876b0d261dcc3a489690e1e18d4240827704f218741b486a90d72020c04d80450096021c11a80ed0ace07740b685c309721a0c25a86ad057a0fa2076c1ff12ba1dac349861d04a209e4025848106d21ae423c8045010e08d413b869f0d861dc43ba872d0ee61d241388341147204241ef86ac813708540a48147022a12e41f584b50b8a1f0a041c1ff04a211e430e888904222a3c5448115008a0d0200dc8cf0421006630e81ff043e27cc23c825108ba25743b887730ed61b5c3a48693111208445478a9c801f2ac4557800f08ae18743b588930c6e09dc13c83d10105003e55787750e5a18743b588930c6e1a4c3b886d70d8e09c413b827904a207fc076801900360464126845d0136011420b838b06d21a2435480c10d721c2434b86c5097e021c00783b7046a15fc0ee85bd02da04c40a6438b8b021f0a076caaf0eea1cb43b5889303fe09443b886d708ba03b4025811d042903b630e863703fe094436b827104ee09e4230811d042a01141ef86ad0db21b041b480ed071612fa230c461018212f2558c25103fe087c55787710dae241a557c45d12b925e62c482eb12f223521ecc3d907e92ab60ee85670b812a76021811506811a8635086cc948b08745224a71879e0fd2535c52b1185288630e8a2094cf10944194a4d8492299a273c2710c7509360ff824d09cd270e30e89c28d0f293422343b1897a12ec05d80ed07621a1a509c2710492284a005c00b0635293606b844e948f0db434d4a4583fe22fa51cca3914e126561298629032a08c21b4c27904ee209a08dc56b023508be31d827704f218ac31384bb1536094c1b4884681071dc43b586f1087a10ec041822f071e291435646df86de0f1a29ec24b01d60a6a1c3c7c50f3a26541c387bd045a244c36f43878f7a14f410f8995045a244c22e895d0ee21dac3ba86f10e5a1eec23c827903fe0f44356843b087a020404183868a7b1e743de8995045a244c29e46df93ee1eea04dca9b097a1a9404d8a468a7b07fc128853d13ee11744ae876b0d26224c11886390c760e4c0de84830dbd27de22b847912ba1afe46e863a8a7b09c413b827903fe094422e895d0ee21dac3ba86d70de2224c3968a89151e084402487bb08f20f4431b843b0d5a0e3c29e82c114d60d7c25f80c181da1a9435f4035818200d404349f393ee233c4f946c98eea1cb425e455f8afe1f0a273c11904290d0613b827903fe094424086350d52209c341869b0d920d042af84e70a8111862408a9b0712118452684c087b70f6c01a83f8932b26543e24a51817a12f24cac22d122629444ca87bc8a7f07fc3b8876b0dae1ab434982330462042429f8175003204640438a87808a085236fc1ff04a21a7c35286bd150e2574314846508ce1a6454781950dbe1b4a543c1ff0ee21dac36b8693150e08ca4cac43503fe094422e895d0ee21dac36b8693112608cc11886390c76))) (q (ReplayFast.packedGroup 6 0x2d52525c4df161d139e30e84e68db7087436d41478c2e051a509c65f14250afe15f8a4a94ab0b0452a4b1b8c2e2c6a08dc51b02351cee28e873a9217137c48549778b0a25da294c5990a512b962fc8ae4953b196454e4b5f8b3e144a551c1cb15452cd61ce8b34830f04340c3453f807a14fa5adc2cd06652c162fd87bf0bce178c2f08b5b0af216a42d5859f0b2a1914324802f0f821f0c582828901aa1ed43d987570ee21dcc39a86d70e92242c3b288710f6e1e7419f89e308a21e1c3dd821d082216f25adc26f0bc22d6c5af82850512033c06e80d90f6a1ecc325886b04b2194c33586010bfe1f0c3de8561148a1d6c3c3804100ed2d7e2f385e3005e2304141850d0f6a14b429582590f3a1edc10d893e96b717942f08b5b0f862d7c32586530cd617f43de850b08ba103417f8b5c96bf17942f0849907461ef4285845d081a19842958b5d93061eda5adc86b0a4e0e8c28548e791ce00ba5acc5a910fa23042874b5788ba26ea5aac47d12612d4e32b898896a3185c1288abc969f19941fc4b1b84a218a214fc4dd16350796001804e836f0a6c14f81b703c92d36140864c969714dc19e4b4985b22d1e22e8b24968b001c1854b4392a618e25a0c45d13112cfe4a68988967b17e423e83cf08ba0fd44f589888d871b34361833a9677137427e4b3982520442574c21d15d11ad620686b4966f159434c4b3585920c3234ac45b0d292cce3b6871684bb0974598c4670c550b5623282d507d1077e0ed81de965f012410b4b2d8c2e092c3144b2b86aa111a594c09304852c9e2ae84f0837b06f41db4b258ac22c8e58b84ee9303156c4c0490b8a3e242a590c093089d2c7e4de845d0e9e22ac4b14b1d87660b642df83af09dd2c6e22e841716330b6448284ef0bd62c5e34687730c4d2c564ee813a962701f403d803900c52c4619d86c306792c3e2ac854092ef17dc4bb4b0d830a154a426c545035a21342b94b0b850e169c328490f8822243a584c1d5052600ac2d9490b8ab2242a354c381016e009234fc661106d081638f861b0876052c31d838f018600cc04c81c10d3e1aa441386bd0d061b6404282050e410d9e39a86d706ce13ca294c529160f04dc28649178ad2245a582c2850bc2178c2f2864d0c9e15e423a84a9094a035c24d87b90f761ef42fd84570f7e167c2ca87c10f86156c33086270ee61dac3a4816f0a861ecc0b58244960700bc2548393850a193a0dcc5ab050619320b7c61f02dd02fe31c8393017e06e44134b01878a19dc26d43d985f600220efc1df108d0aee15d83d895ff02dc055824095fb186c242863695f702a404a419f8ac2220a0c3c19f030d2be605880fe95ef25a448e4af588fa12ea1fcc2590c5d06d616d82d303690e461fd839107f12bce08b820104250da6024836895e310ac5604aef8a66183a041c08311112aae2d18aaa95db167c32648a18a421a5a1b4c52305b222841b4425784ae047c10b45f189421012005c51b05da0b64005404784c2011c10b4487890e23521b4c11d06d217c444242d185a2138427945d38ba605a2034c0eb00d12bae2bc854e95d3117436d85f312192b9e13a884695cb186c242863a95c70f5c23b83f895c3117449946b58bf21ad256fc447074e153256ec5a50946194205fc0bd017e18ea56dc1c703f5172632885c90c9d2b662fb800e9397078412c89ca95af22ac3754ad588a613420eec61303b92b4e22c86150c552b461e8845907d52abe3328aae959f060c2aa4acd83aa0a42565c183050e0912564c6590c22116424286bf15392b1e12c865905312b16136823e8db70964024845d0832084436d86d70d1e1dc41f585eb13691c4e02484110e26243a561c6630ac218ba548c41b152101ae024806a92fb04744be4ac18ce62afe298860e86d304742918368957b006c3144abb8276143255cc13b0a25051612f8144956f11e430d863b087a09bc03f823e832310bc0c84ab58d5a263a2dec3d10b79294623f8a50870f14841c345bd809216f24fac1c903f109e630e827913e92ace23b89408147028c050892e956307a40eb45c783b20eac2e34aad891e193a555c1830a9d259e30e896689d322ac31388970e4213a41f44a9d8c2225aa547c0dd01ae0902035c11d00d6084a1b4c2d9110a084c2f78368907f15ac27084e3107d1cee17684e50e752a1e08e852103c20e243768298948701f403c80cd020128e620680eb121e281638684bc93ef0b6408e899293e714ac18549c7850219b432749658cc2250439487270e3222ac1fa85eb0c4d242606a8450920f012c467c2db05a620fa44ec6ab0ed520f606a828a905f034408048298cbe11f4521475f8cce25023a6c5fb12111cee2bd882e8da3008400f85748d9b14c419e46c785de0bc44144149879e10440a446c5878a0cea361c2c5061d1b061e284da8d7308fc0d082448d2f096410d811d071112ce29084df0afa13bc1dac9c5075f1ccc3a7438789be093c1c343898e6a1b5c27883678be2083a189c0d101f90bce12784ee85af112c13bc451016e0dcc01241e389c6080435641b5822e20f20cdc25f0ad618a20cbc4e304021c82098c6550c22158426e85170bee15fc09886390c6e032434b819709f61b9c3af873d0e7e0dac39988ab0ea2220c31485bf0146066c34c83890d49065e32a857f0bee184409886390d2e) (q (ReplayFast.packedGroup 6 0x7c239446d88061014192815f10f60b241ce866d07e61914236802901a616c42a5896c8a8f15843ea446d805e169c0e783590042008c1b9826d089608f41adc03d01290c963278b5b0c95057e5c6840305ce194c336846d0ee20d6c0af85e7074a0c921adc40508060fcc1ce82c906b60d5c010802306ea09b427f86450a96169c11e894b005d13fe3288b870a9d11b646b85610fca202430a896a864b10144c5846d005e016c2ab832482bf21ec5c686010bfa19b432982e702de235c3b887350df21cfc0af857108da151c01783a511ea15544ef86e909fe203440b87ef1137147c16c8417113513fe4a384ff1457146428b87f289ff137427784ff0256058416c87a28a8f10141f980d901a619442a3896d848a252e4d28b6688db169c32881cd0aa9057e0af86530cda21ec5c688d70ee217f4173816f12da0bf417c83cb05c611b419e48d78c4e18541fc87dc88db05bc329866d171a25b420287350e7e0c9402d8011005e28ac313876b0f7e137456d85790ca20a1c5aa43258e7e1c3c336816f17222e4c26e851709f6252c2bc854d0f81057e43d8b8d08da1014300866d0ca60b9c0b78021004609b45c288d706420c9401480d900b6034c0fd8651047e15e42d888cb0aa6189c4ef8aa30ee2057c387873f17262b6e26e8b8e864b0084336802304da2e3423684050c02194c080832500be000c01e802f024e2b6c1d58383059a28ac3138b950ee128ae5158b0b11952e5639a870f17222e4c26e8984972720343f08ae90f292e4640887e515d21e6256dcb8d0c0219b4329816f172219141438adb11821534465815f0c4e1dc43b587350ece2d564d286ab07a22d544024b91971a1804329816f0ca208fc2bc85a70392074c465815f0c4e1dc43b9873f12d21d9c5c788170f5614842df4b8f89f6146c28b87ae971b117422c8802864b0164027807c86430c84192838291af0f3446b8382970b23d41cb830305c20e0a43dc4050cda114422380d3007a02ac2298a1108e602541c0887b171a0bf417c8b85005d2e36336865305ce05bc4b6c96d102e2e2e408829f0fe521ee4c585e7161621ea4b6c56112da20343f087ef07f2105c1d9851f05b21dc45c4c6f9063125b62b084dd0a2e25b42b0829f0f7925b63ec83f90ee21cfc4a584fb12da1fc2420c3d3022e21025c3c0d9039a00ba5c2c009050e2e0e0bf823c97032dfc228844701560de42394b7f872a0dbc1e54b7d84d2114422380ab06fa11ca502c41901d628144864069809208740344b7b830615ca5bcc0b304d92dde2538b758b4a192a5b9c5a70c9927e60ea85b091eb129c410c2fd0805170e19c833b06ee0b8a24ac66b092a27e20b7c16f160a17942f0882111ea129c2e18b73092a192c2d2859b074a0e844c58403081610945ba898b08ba24143db4b75881623ec482845308b2111c4014b73894e194c335866d0cd219142ff8403073a0bf42f38b730fbe20443f68835104a25ca5b9c29f0f6d179e2ab854d1315170e41088f5094e178c2f085c30cd619a42ff880d102e100c53282fd0fdd170e2e187e1104223d4253816f0bce1254325880d074a1b6c2018b6f88521e522e1c82111ea129c0b785e30bc219b42e184950c961094406859b0fde299440b49a3850a268a47ac16f104223d43df449588421254202864b08062d6e06c887e91eb179c5ad88c1005e0a0c0ea81c7050e1ed43d988f50f7a12545b1c66b0c9523d647a86db155e1e1c3b887350dae1d943ce822916c619a42fe87c302c2044c0cf4b638c1e275c29987b712e61f0a5adc28501b212a43da840511eb10842148b630f7920860b78643960a1ee20b7c5e30bc22c640b7864316b612641d183a707321fe4326845d0ca619a42fe85ff0ffe23d4532882096b72c640b786430bc6178432786510ca619ac33485fd0bfe15e41d2839b16921fe43ff8b1d08ba23d4410c7e916b62c92321c4a70c9e19442ff83a5080505be3df8b1902de19ac33686690bfa1804410864316de19425b8c7db0ffe1e9412c856104361d725b7c5e70bc617843dc87bd0f861ed44d4845d0a2e158453286db169e07143db87870ee21cd434b819f0f3a044c5b6c01102d120862f385e30bc21ef43e187b508ba145c2b08a650db62d3c3db87870ee21cd434b819f0f3a044c410464382de17fc30085fd0cd219b433585e70bc617842bc864316ce2da43de87c3005e1ed428b856114ca272c0e486db0f6e1e743c38b6b8022059a5b4c1d3005d2d9e3dc840500b61ef45b2c7b516c71b6c3c34b618db61e3a0b7c16f0f712d262ae85610ffa163c3ff416f8c9e26a4326859d0f8616e4327849f13f219342bc85e10b4e073c4c5816f0f7a24d622e893482df1ef43b586f10b72262c23a845d16921ecc3e0876b0bca178c0b787ba96ab251c3d34b4988ea17942f0824500fe10f43dd4b198bf61efa450c8a10f552c3e28c8b18853f146414f4a658cc22d22035c21f00d512ce2ac84b290530a5441440278c62009a50ac5f714c916be29d8a148b5b196c587419f8a2e067a237c5ad005a16ba236c46d004211ba58cc4dd16312c7628f8b1c950f086c54349818c2626025a4c51f169101ae291806a9397198c4e544b38cba12ca414c5f91051265630b899494cb1864532400b8822002a2dec1ff0b792b262fc8ac88a7b199429e4b0f8bf2) (ReplayFast.packedGroup 6 0x188440e4c8f805209a4227877b088e11d413782cd0a2a323c648852b18d61f140538c70870f0f3c1c340a78caa1f0a01dc03b014d324651680290ef609bc141849f0a56324458c876700fe324c3d989a511b21b942fa4c9398b20f3c33187da992301fc4c587b3134a3002647c0290a621dea646c7f5103218944004c6f8ece31bc6434c8b931618a2644c8251659321e3fa8819143e0a7c409477b85c20b94002877a990b0cac1bb82e499070ddc2ed431f863e0b141704c7f98d61d9c618851518fe14cc4c58c81187a18ea640c81f0fce285c412875698ff31ac61887c50c7631f662a877e98f704840d84c2998521f0a63cc3ff061531de0bf811098cf0a24017444d98ce1134003826f059a145413482e1161a111c06e802f04fa0a1c63ac52b0a6211d463587c518e231ce32a8c3498e330c43b387c518df18ec3bf8735131613ba259c817102a12cc3f04c6d83aa07342a74c67800e0b8c134802118cd31ae51187c498cf319c634c0dd01aa1122633c003012a113a632c02b005a0a4a631c00f0fae1f44630c1310fa9029e053809498bf07fc46c4c5d80f201ec056804e98b71f543f28811148a1e6262cc3cf0ffd315e1e787ca98730cb418f8402889b30e4016802b000e000c17182690042025414984a30899315639a8c5098a700b4015829098a31d9c616c4f30b5e04743d6428f985a0a3c4004c4f8a620b8261bc767131630c46268c37137a0a3c15ecc3d057926f640987f5103a206450b83af137931364c5881f102e206c3ff8c43051e16143734c4b82623126406847d0ff5311e40f87ff08fa2042622c9691849310e40b82ed0fe530e600382e304d20b84011852b0a6e30e2147c5f7051d30e6227823b025200b461c4c41986e207c32b8810986f195461b4c3f902610344004c3d8efe30ee39a84ee987304fc0884c378cc2204a61ac81f0cb21f92619c2bd185f30bc4004c318c22184c40e4c2f96ae204a616c5fb051d30ae13484469853198c33087de984f309c20684110f25309e3fc84190f1d2c6658c87b8984b1edc3e187c10f7e26f43de45e993161ccc4558c230bd213ba611c8350c4e308622e87de983f02340598242983b0e042a64c1b86fa0b2a60cc025069e28ba60bc0d901a6091260ac1d10521304e069803d00c5304622c8804981f0bb41e783190dfa1bca135c021004609aa606c677178521064428aa907e221041f44c0b92660fa41e887f6885b0f142164207840e1aaa604c59f0ca1017602e840894bb100c202830900b600ba040c08114b927a618089e8980f09a419b4c058bca24da601c5e3023a13c21dac38b0ab20ed2600c251163612d41194bff88aa24325fec30700110a6e12c829a97f70c1c2894bf9874e03744364bd18bba17540d481f6948f0c2401741a582ce05940d281fa93d314bc288484b872e0c2a3e6c49117a11bb61e785f91279066611282b1056607bc4f440bf8896111c046884a813f096432c86110dda1dc43bf8ac7053621a44b58199017e027c523431389b60c4c268461f8c42187c3e64bf7871622543b44bf58eca13744584a618a1a29842874181830200ba5f9c5ab0c99173e2e784d497e30994131802490df137c392855d10dd2fbe0bc823c97db0e9c0174beb8b22164c0174be9847a08fc0be8be7811a0092593c4df164d2f960d58126808708740214061880201825f1c4d509b20de41e44be188ba26325efc52b066e0ccc218801297bb195c5a04bdb87421144448844717b302ac1ad49fd81ba27f25ebc1d302752f56308861510152bbe112867315dd2f4e1ce82c906ad2f461a7802508d6022c2254bcf8a5a1432446c52f11192f362d5865086b7034c1ad4bcb89aa17342694bc988b226225e3c08d048514d629a8b6a978b03542254bc381f613625e0c59b0c952efe02e8008977b00bc48180089777036401f4bb98aae0eac2ea41bd827200ba050c45d08fa1d6420683cf0bee18443bf877d0f061c3c38c88ab0e5a24cc49783f5131218ac57a82db01420bc42b581bc967f17742eb83ab0aae2cfc25d46c38d862ede0ae8012976b08a45014bb38baa1b7e1ca86de97630f3c207898280af015c0044baf8c0617f42684bad8c0e059a5d5c42516692ea64b388dd16592e9e02e808f007d2e962108402970b0b645c24ba38c2625444c64ba181aa00ba419c42510652ac606e850d0a160e8c460448982162ac409443fd891218ec06383fc909b0d541a7808d012600944268008973f18141584b9d891a00ba5cdc8dd09cd2e6609c81108c4b0b6420783cf09ba1d343128716972f0d4c5cac355061523a611388e88c670b6420785f9079e137417685190c4a1c5c39e874d0c6613ea312c733112e13bc31283e8972314c41e2842b15821344113822500262e3e366833b058a23e25c3c2d905da2e1628c86e6920b0f3c207890496cf14c4215833296b716742cd89a696ab0dcc1ac48339066057a585c40d08ee12ea56dc7e10fbe1f943ed84dd08ba15844b6c3cf1297227431348f5823a1e7a46bc7690f3921ee10d879c89ff0364145446d88a2111c055809482bf100c20283250bfa057c5be8b8110f60e7459a82c9067a11b432880d9118200bc0e681c711ae01640088009022204a401181ad09fe0d6246bc403080a0c9430085fd00be004c29f800302c2112c09383730bcf)))) (q (q (ReplayFast.packedGroup 6 0x6141224cfb8ece262c61484ef0d1a1dcc687862e99bf16bc41287249303205c40a8ceb1301328e2be87c298ef31dc0174c69894a00ba631c54d12be16d261ccc3918d2337c3d94c4d98d6312e3e287b3186e003a492c02d124930de32b87bc944f128424e830d144d26f64de8c4d189630da61cca1d19f61dfc39a899a968f235c3d9431f863e0b3428a82e10a6214dc2958c3918822d1c4898c630bc617dc40b8ceb1649318e6208c6298730b8429585370a620c7c61c87c5051e328a68dc98b0c5234663b8873519992d1e6208819103e204c26e8913168d29363e1879d149a1ed268bc00f0f65345663587b3004e1f124aac95f15be255218fc31f1a2714ac1704cc78ee21b5c46b4cb58f561d943f04c7f8f8619843de431f85262ab4166851505c60b8418f802100460cb42988537198e31fc336864f0c9a09ac25289f505620ad411380fe98ff2ab463f8837906e23d43e787d10f9613746884837906e30a465a4d11879e344265ac6171a0e1dc438789bb0ff632d43ff4837985220dc4084d11881a264a63fcaad197230a4686845d106f1ea43ef821b106d226653487c90f9e1f443ea88990f9529a65348c7f0fd1343e22e87bc9a1b11744084aad8cd62ab25cdcb9b1165342e489862a9a13244c31582510fae2a743e34d078c5609443e789b50f8d341612889fe9a0718ac31389b90ab61f5445987e4952b18742738a950c6d34062e882b699ff1f2413887d895c31ff4570880e9873122c61c4cfd804e1f5267dc0270fa532e622e87ce92cf1f4413887e08abf157c31b4927924e259c65c87ce95bf0d4c56f4bc383ce06c20c0c181178533e60c08110952b2a543f24bc38a9e2da45e14cf78896113c2518998846b203435787ec82eb08d411981bb02e922661d982ed15c2226418c4cf58f9633c44ae49ff84b21f1a054c0a913fd33ce3db874d0f7d33c622e87f899df257c0174ced85620ad411189cc946300bc518800899d71174406495f8a9a073c2a9455f8abe1efa076c0ed12bd33a6090811099cf18bc31586170a8d33964ae87d499c7023c0044ce18ac22c6a66fc825163533663288cd9088d337609887c299b704c43f24cd9874226625cec4911739335e07a8b0099ab06042a7417b8116023c0bd8024924f1f9c3ed87df1226249a0bdc17b001131c63fe880f18e22322669c11d0f39333e40e8a17104a2632195c32d06561342666c7c1146a266a638c7d304e21f8a591c62b131a26e2411c8230afe15f440a4823902e161440d444d8f061cb43e189430fb10a4e1498ccf1046191c16282c7089a0df422982cd0a2a0b9464285310a6e14ac666846f18e2007c2398cd304fa30d45914cd3805e334624683a8964730c44c58b2298e309bc012808d08d61144620847518d631c2666c007050e0a0466681fd08a202ac11d8237004a04940d84ccf91f211325c9c76717250b7e29882de97db07340e381b090470b1c2a98c6d104608ec22880dd17d91706277868d0e661dcc3a785c1131a206a666c28710a9332e0be855292bf257c40f464781ba191a664c49f198e21fc3254cc7893e100a662c0d9005d330e21f854d074e16d265cc74b0f9532b630b825119722572333c00506aa32b232ec6671986204432e87de9987196c32f87e48ccf204c40f86670fcd33063d880190f3532fe00787d6997b204c3f38a050f3532ee2358024963f1fa43fc87fd0ff62c7c3ff4c9992ba32643134caf8cda0a2a153c1d50c950a9615282a709b12f0e0888008865f19bc5e14293865e1134657843f1956037414980dd10a932e625a8230996f00fc0044cb589ba2c92659c37d05c932c632c86570fbd1db64c5876c8c8f00ac06a899908a10cbe226837d05ca0cbc19688f9190a0c7c13482cd0c8e114c28a85310a561f144c58a2d014e2c8a259c4b30f5532be226826911f20014656ccad08a12c8e3b38b22972730ec3b84647945a0014656845308a203743238649093e128c24788c1005e11cc28981c70506018c05a80b10bb601d44c58537184e30a43138771134a1c3c5c9893316e132b605580d501292fe642d8008889b1134134844717f21532655c1d50a9932a6049800898df216c63784469947029c6514c45988a1e02653cc41103a1fd440f8819163e204a652c0a70f89328e01387b2980307fc6004ca18812100c214853e986b30d463986630fcd327e3fa840f1001326e40e87f5103e200440c82ed079e13942bd896e99331f4c2ad87d4992720742ad881e991f1f6c3ec87e10e761f9263ac02d051531be1638008937b26f440f4c698bc613ba45cc8b9150530ae40087f5143e2064373c2ed0dcd00e601c8008889b31bc1348c69063e113413782cd0a2a326463a8c2b08ea00bc24e848d074e26fc6208c71157314b455c4c7f882e1fe263acc6f193230c41348c6904de0b3428a85310a66149c0178447093a123423a828f0f8a31543bf8c930c7531be647826904de07540e8827d050e071c2238c85063e0b3428a8c7508ea145464d8c6f0a2632746398c7e993b207440f8a17100220643fa8731110e1cea637cc3108ea122c620851318d631ba64dc5fd0bb5323e6478c9a993309a46348c98993709a4634829304d2326641c802e992f20743fa881f1026325626f8a649927195c3f6880d0c4a1fe2648cc910c3a18643e94c918fae) (q (ReplayFast.packedGroup 6 0x10fc235848d098e2e7461a802518c611bc0f34341823210fc23a82cd0a2a1d3c2f4849f093a256c2958c630f8a1f0c6358767143a1dfc39a834109dd256e6598118906f2fc412045e98bd20a4c556874f023211041be8453059a1454239801f016202dc17285370a5624ec11f88368bd31d3c08c847506fa27d449282e305ca14ac4ad8cc30bd1182e15a860b055d27d63a78119087e11d41be8453059a14545ce82e512be14ac6678c31193e1db43be41e783ce0ad409e81a103ad1d3e08c837d0b9f14c417242df839e072c28942c78b0a2e8a0c0c6970ee1046608c82c70302111a15ec5b31571060616f8119058e06040028293059a145415e85cf155a33dc2528a1915f6007c052874f0a6e24ec4c58c29145a2f9a49dc66d056a27d4326474f99ee286401082e48b9f0af416f8119058e06043a782c7059a173c29b8ca508ea145449d45cf8052173a4e7c767187524ee4c58c390f891d3e23a8b9d0a7217a4377c49d094200ba2f4cc41172514e61d385b285bb124401742bd85be0464163818105260b3428a844f0d0e02344e782bd0ca63104614864d0946127c2bc802f17e607244c58767065633b429b824714d22c6427787310e721a34443868f0ee62b843778cf108ba08d215ec9cf02320b1c227808d0d0e0b7c0c08293059a145415e893b094600bc16e85370a5a17a43a742dd859a145429c82dd0a56009467d8177048e08f229cc539184b17f45f94be79962308a3a7c74f184925be64787e292770af44e78119058e113c046868705be060449d896f0a6e14b458fcc31192e26063e181310f7d25be01684ad105e0b1400282cd12de14ac646496f802e180c3028407009e01f402f493b88ea0b1c3438c3c857b273c08c82c7089e023434382df08ea060414982cd0a2a0af4251849f0cda19340178bf30af207243b3832b0a6e33b45348247163e0f3c4c0896f05da337c3f8432b800e049429c82dd06550af64e78119058e1a1c16f847503020a4c1668515186232044c58c830a6e14b411281e9194e1d9c5f38247055e038449d8c6b0579320e61882cd0a2a17f43028b9f048e262c6414cb1904a30ca49dc7f31a1a204420b876d1275320623a8c3d805e0e9c24e8b93858a001c55c87c518620b3428a8c9f0efe1cd44c5876709dd273e16f8293155a329408c82c70d0e1234017818105262ab4618848b05be11d41668515139e320429b852d13161d9c1478b93187a34b2640caad1862122c23a82cd0a2a326c64089bf1439327e1478d2c9937262c3bf8735186532363e28cdd0965273e23a82cd0a2a19d4646852d044a07a44e78be6991b262c33a8c31059a14543028b9f048e320e619868d18ff1dcc6454c3393362a043d64b9f847a070c158477b8fe21eb43fe8797079e31541b4432b97e20cac01242df82320b1c16f8531000a0b940108a19089d0b7e08c82c70d0e1dec16f8c33173e31f665888130cca1f9a5cfcc330ca6046416381810d0e1dec61882df0a4e14c423a8293059a145463e881d0fea204c40c8a170aba1174312868d10021dcc24e862d005e091c0f68b9e98fb30cc16f8c3698670464163818105be149c29982cd0a2a1d9c61687bd0d1a11743b9898d0f811dee25189b3005d0b7e08c82df058e124429885cf8ef6113a16fc119058e1244246802f12be122c1498aad0a4e14cc2988475059a145416f85cf18663234627c6590fb61f8431287d8986730c4147847501f61d9c6198c2d0e621c546278c6f98aa1fa420d878e98ab103c208878c989f1ee42f98cf298671d9c61687310d5630ae1e787b897df19643da4bc38c661f6216fc119092212340178671058e113c04682df05262ab44af8527091614cc2988475059a14542e784cb05ca008c5e1826d04792f0e618828f0ce207b42ed8579185631f431b45cf8ce2321430184da89a7173c2694adf8ab2137c2be8b1c8e9b1f8c40780690f2d0dc6131832b82ee2f0a18fc3cf0e990b7e0e18177039e320c01241818d0e2b7c677411985260604329831f088e0dc416f864f18820cac08c4a7f8012098c4e9431f863e06041498d3714fe1a1c5f78aad094600bc4d98c7e97df06046278ca49727327c64d49bd986e1f120c0c293059a14540c089bd048e2fbc22383711a260b7c4c58b9319b230c46454bef863e26f40c08a7f0d0e2fbc251802f146e26cc12382cd0a2a346a4d9c66913652fbe4de8181048e344c23a82cd0a2a313c5f3cc311a62208c59086370bee337c40a4b218efa22ac64549bd83020c7c14989bd18de2fbc5f349bd94fe2c8434389bd094600245c1cb83005d26f653f868708ea0b3428a8c3118aa34d44ee823d02fe00bc1d183a7093a1234289828f131626f43b385371a5e189c6868c2d0e621ce4449868f186534d653f8d3498ab11d416685150a66149c3df8c3118d61f1462a877f0c6e2fe62c287c083030c7c5fc8d3710b6111c22580bf012206ac1a98181001134de149831f1a6609a469a4bf9863e0a4c4e98bf905260c7c4e98d35088a08fa69acb21001134ce58684451a3934c666f881c9a5f1dc43b587351126285c696c8230c6d2f9e223844b06e22f9a695c09104891de6498857d0ef134a61d183a70a2506f60de8c769a4f05e40884d258f860e2c3ce4d2390462542690c8170caa20624f7c25913dd347e67987b89a3b) (ReplayFast.packedGroup 6 0x1df41748cf10b5f11f418f42e9828e094c4c4856905d10bae1e787a4825f0ba43bf8719025e120c18f87b885d317dc13c879d025f17dc26e812f05d20bac4234341912e343c49b424d8bee041446d85330a6214541a085890852003c3e48cb90f8e23d43c48d09049a1dc22c4cd6708090d0608288db122617dc29985310a2a0a54007879f0f9e32e447a87c9017b2b9c26e8b310bee0b6420b81bf10a622144c989790e4e1cf43be87350be612f4097863b013a01ac05e80c085d317dc27d8589108d08be0a382530bee0d04117420798e216144934105999a17242988515020a203440c88150fde195c2ae82d917c220944cd41058a621edc28a85330b92333429889cf0ece0b6450b85f7145a16e43e082d90aba16142d78b850e621ce434682e705d60ba444387450dfa1dcc201891910e2150c5ee840b085204143d487cf040e1e4a50bc5c9145a14543eb8a1f142e204c346845d15071dcc128862c939f0a3c4e787f10fea1fb450c8d651976195c5d149cf851e0b6454189cf0ffa203c6878ba988fa1d624e7c55d0b0a273c373877119e22d4c3fc4a83985e1cdc50b43b98cb22ea21afc2d918a1081e541820706be1c141dc4ccd8b9214c428a8d690f721efc14787670f8a2fe43db86af0e7a1ccc16c8ccc9ad3108445d8d6788062cd45ec4d658fe216143fa4bdb8cca1f622e4c6690c9617242bc85310a2a2c643dc87bf0f6e28d416c86e693f3192c3278bdb13f12f662238bd908a134d61f5804b1a6925b622e896c9ac71eac3d684e50f4a1eb41e78cd8928b25143c54d6187420d626afc80f01d61e5a63ac02b18e9222e44580869abb1ef4486878695c30e941d08ae09ab700ac01485b08cdf19bc1c94a0b8b4a282a3e6c5910f9a111a5edc3a517b532665168d0f193124ae01e892b08a20dcc2254d5988a62f1250dc4e51435355e1a98760934f07544d34d5586a61dba6a9c0cf01b201ea6a8c6270c56151c2b0824b0fc9353e40b87d119d6158430b8626983b0d3c60e4c018c2e30026a6c0cb005d352e1b984509873185c61c4d4988821ae26a3c9fb06a129ee26e861708ba18ac3b8873505b61dac349870f082e0b64442829f07d20fc42b585f307a608cc1188099020629ea66cc62119b135163f483cf19b1172624f8d3913ea17242ce802f1a87127c06c80d51a861142591ca2d1a1e2c8a6a1c327096535061438d3f9476002269eca19190934ee31786290c2e32e269cc49f0c9534de02c800887630ec45454d35808a06d2441c4dd110606d42774d3182fa2ca2531c61d14c6295e30e8a569a5f0d540044d1b801234660498709115e344e13f8cfb84fa00ba67bc13110210f0623483c109a133be09887fe94f71a64103ca7b040e19ea5e3cbc7011a33b60e6823e99b307fc3554cd582ee08f215acbf104fa0ad24eac7ef0c321fc2488c1ff022e214c48887208c3318644ea4ccf83fe1f3a65dc7e908fa1fb2420cbf117d11bfe16c84dd0e6622ac44282db0336098408b86990d3a1bfc53d83490e42080c34182e9058506fe16c84dd0902120c20b8b3108ba0a7c0df856b0ee21cd43878840837f184426e819b04c21a64352858b10a61cf43be8b3b037e18e2429c2d90e66225c42044c387e20fa40258852868318442408483028e130c34c83410c71094e2b5825313cd327e1a8802f0b263352647c95d0f9d32363e888b30fc132163e488b30fb12eee13b8bbb005d274e1aa835109fa079a383c08d08a112fe38384be8e13024c13b88af048a12840c1802e84bb2c344e9834f17e1038e3088771013e09cc12e401d803a1a6c38480e29683162417884fa81c7209c1db80e295cf046c2b58ae6897f209c1db80e5097d2cc62b482db15cf20945a0425b8236209412d493b86aa24ea46ac8d514be18ea261c14714bd096e2b5825b13cd04be097858b1675116e234838284c30984598425d84ba2b9a16dc2db0ad213ba074c45b01d2130a641c0cb1903029407e4c3d8786009261dc3b30fe90c9e204832708092bae371877f046218e40b58aea987309440ff823097cf18442af4b9384c6068c11e4afb93d626d2570c2cb0011286622e87ec93eb128c5e04863848a075c43149e586aa0b2c2a683a518c5256e586818502220d4c2a781d30b6924ee17c82ca905b112c223808d069a009213bc09310b61ae413b823e8b9f1ae42e7476d905a00222f3c26313ba349a2e7c2d7047d170663689e48b2311a465d44238846303227ecc6d07bd12ce59a840887bf164c5bd435186a616442a643418b161a92196c351005d0cae01185e6852706ac136411988a2024c0bc817700120c0c0f3409582320df41a0809483cf00bc0488450812b079c1498095155a2df204ac32b02320df417285cf05c600141968c8504d2079c22982cd0a2a2df4228846b012a00ac0658c6309b2324432986751a322c8a195c11906fa0b9429b85cf05c6321413483df03ce114c14982cd0a2a2df4228846b174a0244012828f199611bc1d4802f02ee0cac237898b18621d9c61a8ccf0eda208c259873d09fa04ac0eb81d90b811d3e4e087c48bd319543e244c7903a2a743f1443f89ba1aba0f3c11906fa079c1a0c52b05c9079e08c837d0b9e0d0414981e7155a0b9429b84731852007c05880b71275079e08c837d0b9e0d041498c4105ca0b8c29b80070ca6))) (q (q (ReplayFast.packedGroup 6 0x2e6a0a3c7d90f160124548406b8816114c03587bd18fa08bc3e587d70f8e051c23e89e3111508be63e81ff045e278c26e8913049b341c3b886ad079e2d843ed422f997631f41268ba904e208ba035cc7d08a601ac0078cbf05e61f2c3e7843119f9222e51c8788890f31ac0058487044a312a243c2950c1e2d8c0fa80e300d7102c229848707e61094214888b0fae01ac3e7488b881607fc128888b11f61ea43c984dd0681222e0ff800f13ee195c3d8821f0f35121e205832b08a616e419387cb0fae1f3c47a879f08fa244c32b814709ba146c57380bd014210c459886190e96121c3c487d30af2162c4878c19112e025c393801c864f1ef400781ff0816195c55087b11226094426e85f50a361b741938431198114f663e87d1103220343f089670f2a323456b853c91131f1463e89131382269468482510ee21dac36b86ad11261a4c1ea897704f218e411882331112162c0628a89111533361478ccc99fb1e2423e8a38999b2e1c414c7c518fa1ee43da80a1105132ee55087f51226327626e82d907cd2ea6126822f0a32092c53d4b8798fa1f4440c8c4917361f825b8c7c50f6e2ea43dc4b63954a2d8c2394aa587022a925b1c0b701620ae2552c3790bbd24fe128893e93ef27dc3eb806b8cae23bc03549f7801e195c12887b1154a1fd244fc9a513ee315c47a889f0f1127de007891b8cae1f12071c0e30fa124164f080729133241440b486d8fb61e941da87fc8dcf197468b468b8b7219743fa87e710261e6c16c83b3009203ac3454387999e1ea43fc8387101d0f9e23183e880d71374007879f0f9223d43e7878905b201ac2f98992864f1fd43d88aa113ed0bce65f800f0f961f245d487ce846b1fd458e8812825f203467586611761002e00587be8107087c3c3400b80160bcc097886d0a6e0c9c2128403064a194c335866d0f66020c2b08b1b0ee21cd411a412f801604bc3d989a50f86158426e85371632185c3dc83cf0d561cc411ac9470f3904be58c82f30016145411a812f0ac20f9c3e587c905b222645b186e687cf24641f38579123504be3ff8b71025e2d8e2bc8b62846b2c64179800b0a2a19b4325857916e2158411a87cb170e1f2211ac51500160bcc336864b0af22dc42b0864f05062c644d28617046a245c1d0844708a632643f48251124324844b94c998c2e13741e789918d5a264211ac66d0c9615e45b884dd020a08d43fc86610dfd08d61e786ad0e421dc439e8c990cc208d2127c56109ba185c49385fb079e327433187a103fe093a64ec6170ac2137458d877103fe1ab2621c7c9171717ec5c34b7189ba1f543ff8c590fe6185c2fd843f03fe2a9a493c1ff16e1020e61487d50f5e34343f2811d0436020a1f3c56109ba2c6c30b87710ed61cd44b98d44825f1f5430b812e85e7002c28a8b8b0a6e31ac3018589124e244c3a2825103fe0bcc3ff881f0fe618cc1f34b8585b21fca493c28f1316249c4118cef02621fcc6218b849913137409887f514ca204a630c0490ee21c3c1f84c5183fe137409885610f622a84127c24f128d30be48982f389ba04c42b087f515420b641794bc38896111c59a8ca09717002c596c7c30bd317a468a49058ffe24143f949cf9316273a429c8530e892bae1c0857695ab31ac61a87c5026233f253cc1f9056d285e411857b103921b62c486090c9e27e43258d4316ee21b24e7cca7188204c45c5493785b21fd2493c7f505b2327248cc7b70ac225cc16c868d0dce1dcc3ed86631659245e337802e90a71f0c2d7c56102621fd42d787e690930d3c2348446908f198c3da474598c21f5a39cccdd0f891bfe3ff87f90fd21bf62b0829e8b5f32244b9412f98521fcc686881105b2354446689ba820b19b4327864b05060a1442440e39032203432b800e80171efc08288db0f8a04bc071800a85d32f0c3ed40e38a6235a4071425b89ba18cc2d740e38a621edc31987b8801714c4082812f1ad2236c48985f70a66145426e800b05d21f2c3cf8c570f921f1c47a82ed081e0b6412d821b04b2264c447836708ca038a174c4dd0bee14cc29882e90f461f646a286d30ec90ba629985f704a2137433888db0a2a0b6437e83cf081e269417486ad181e10bc3b883ab15aa342237ec7a50fb6086c0ff893e87cf103c1e782ed05b213742fb81ff14ae1bb417986ad0e7a155c21f863515d5002e2988d690bee14ec29980170a2a10d41f387cb0f3e315c3e482ed081e223c37f86f70e2e002c1fd878900a629e407d842f00f50f9e26e85311ad217dc29985150dfa1e8c6a287310ed61b4c0ff8251023a257410a83e709e51bf64d285c90f720ba626e85f70a66145420782d9079e0ba4355870b1169172633885310a66005c11380fb085e01ec26c8b1301b234022d7c7a50f1e07fc1288341843e24fa174c78503fe047435587311109094e0858008825f14cc29884dd025e195c3d487ed0f9e18cc3fc8589199e10a4128893f043e1e4a126c7d9143232ec5cd422f8fb611745d4412f8a6209340a3810511b6244c09741478f961f243e78cb9175104be29887b70a6229a43de822f0b5e14cc3de853114d21454097871705d104be29984dd0f7a051c129853114d214543998341122e04bc175422f89ba1ef42988a690a2a1cf43a187410e6622ac3968781122e343c11745af8ee21c642d787b885d3) (ReplayFast.packedGroup 6 0x1b0e36187be9053092c0ff80868dfb31640988aa08d871ee426e86c30df91ce633587388d87086458c84dd018a00f41e7861704a2269435686ab0dc61dc43698829186a1b0a414c617155a09bc119821100fe0124225878b0f32114c56146fd963200f421580c50016183c32986c3879e185c4d286ad0ee22c6c2c4c5610f85041617383ab0665031601e800b0ce2041410c80c5172208941138d69134a0da42c487cb18ae1e7c3c487c918aa0bca1b4c7fb18aa0da22c4c4dd0b121fa449f87a48b13185c58c8c550b110da63fd87ab0f2a0da43f740c5820a00f4338800b018a10842028d69078a1af621684d909a202c406680fc818b1ecc3df803d020a1bf43dc84dd0c2e2c64338800b079e1af44d287210e7a10b43db840f018910b633883c5085a13440388b8e8d7b185c58c82190ce2002c41485b718aa1af22dbc671078a136426880b10b2203f401580290d86177c2ee856f0b6d20a63388aad10d616741458251134a033c26a84530e261e1a37ecb19007a002c3dc8671081610ac30b86bc820b04143d94369879e0bce10f8368820b041430b82f28db70d043d246cb809209440ff8617079e1aac385876b0da622d458d84ed0429133e0fa816702d2042c5f28127057206b426742f38f7e002c01e86710c1e10ac21082f3051e102c3dc86bd934a162626e83cf0e421cf406287b685e719c455689f51345041601e800b0ce2183c2108b19020a1efc338860f084210ac17987c50cb20ba2179c4dd0c2e19c4307842f084210ac2058aad11b621ac2bc859d05e60a2c4d2825101aa16242258453064e18b410e87131691162626e878d0f1e0f3c243caa70189041601e800b0ce2183c2108b190f7e1374338860f085e269408282510f8a1e1c3da89c1010d041630b86710c1e108455688db10d615e42ce82f3051635644ae403d890e1b2c01e87d50cc21f3a01ec487007a162430b82510d7a1dac3de845d020a262c31646cb807a162433689a502de192c24386cb0a8e1f3c0828a59145a27e44b687ca8d9700f42c4848704a21af43b58ce71a76158468646bd8c2e19b4327826f0c961a4c62f807f08a20e844d345ed833e1f0a2e6c6db0f110f8e4d284dd04a2185c4ae87c30ee2158428b86ad157a0f8c5924589890e00f42e688330b1210a42f687d1101a1f8429e87948bdb173401e8487106616242148c290f7a11742f6877119ca1bf464245ed88ba1cd4387814715d21e644b9878c8b9b00f40b787bd090e30a400585cd0fa2205c3f08d4f0ff6185c3b881ff0db604bc36b87950fde029465a45cd890e30a400585cd0bda185c3ea854719721f1c28b8b4f053e1b6c3b887c90f121a5c052879e8b9b13742438c290016117468387710e1e1cd42e685f303fe1f543e5840d033e08341f545cd9852117468387710d5a315c1e789270dfe029412644b3884a00bc06a80d909661142274ca2d1646199422e832685e7269414582f301aa0cfc2284487807a21ac2ce857911b61d9c516866913ea193c0b7802f01aa036414284510896269419f845306e63584164889105e62c8c193866504b2245440743278f8e1f8c128891485e71dc43b986ad0e920f3c43887fc837f203467b8812807b00f43df40a994ca17bc4c140a58862004404dcb7d17020cf201ec7390f7e1ef4635803d015211741794087843a0124035c09b013d00f63de87bf18d6244c19380a918fa01ac005845d1a0e1dc439a870f037e183c202840308962df4223858913c200f41ad80d305920e740048021012e02941ac8c9f010e155c2e687c7128e0cf4574879f00221e220dfc45d084a10a40df432781520a3c1938ceb170d0fce52b877c864f02a42dc8828840f31f410340a980d602a410c8225044e31ac07187bd134a0c9c1f984050a7e112a1f9c40b084a11744fb432788ba227a054c0a90f7903161e784dd0d461a3416c8519087e303c2778579177102a603580c5051e002c339860f081602a43e8881919d6038c3fd8c4903fe244c1e7865703ea13a459f877d0af21d2a062c00b0ce6183c2128bc281530a3c005806b08961174339860f018a273448980a90fae2004550879b03fe1374231890e8153244c03f86730b72195c19387cb08fa028431d86190c6e09bc3e98579056e02a40f98c18864f244c339832703fe09444ae81f50ed60adc349826f046503162188b7080d731ac3df87bd00d619cc3298453090e17fc30085890806101441082f917b20dcc1ac8473012e02d405887b3010f003c0ff8a03010e0fcc3f340879226270426e81ff0a7610d46838cad0ee21dac0b586ad11261a4c1ea82791386236404385790b161af42a786cb0aae03140ff8d0704a2252c3b887350dae13d41f182148d8f1b1c1fa482990521eca243c5b900d619cc32984870f961f5c23e80a1122628fa29ec1ff0db5121e2298ccc80d731ac03543f38db61e6a035c48708a6002c035860f04320fcc07182290a790fce005860f08a61ef4179c21918fa10d417987c71226341c12c87710e1e1b5c57487890452269447a820e85e7086426e888880d731f4229806b0fa2206440687e112ce2e1c5228b6e80d7102c63e845300d60fcc2128429037e23ec647879305b231820dfcc7d037e1f1c3c489131a0e08be4668ae8837f31f40ff89131a0e1dc438781470db61e3428c879b037e)) (q (ReplayFast.packedGroup 6 0x13a60f584e8840f081c32dc4dd0f7d0e1e339822503ea282425680dd13d909362ee89b70bad081e3df800b08ea081c59f8387051e09343e588010ff21ffc30e857f0cb618dc3be88ab19e909363d98387051e2cfc23a86c908ea3104007885914d20932364c28f079e31045a08811167a204a1c3cb190cda12942518b3f08ea0e1c3e587d50f9e00bc20682830c9a07242d38a5b044e0adc07087d30f9e28b465c86610ab61b243134a5b8cda0a0c32685a70f121f4c3e78a2d197219842ad890f07bb23343134387967e128c252866d08ea296c1138387005e0a0c32681c90b4e0adc15880e1048e1ff431087ff0ff233c4330855b0c5a1b1c08a877107ba1cd44c24387879e07fc3368b67102200bc30b82830e42193438b85a7063e1fb44f1838696cf0f3c0ff866d04a2185c22e86ab0ed618b4017898b16c30a0c5b94a5b894a128c23a8c2703fe19b45b087f919e21ffc017878f04a21984141804912ba0454326877101c2072436b8a5b056d2d863de8b4183fe0f3c30b86ab0e161174363890f0cc21e6259fc67316820a3c4fa8b3e96832d043d9424d879e07fc30b824d127a0bb43fa86570fd92d26113843115812d065a08b4896a3243c3cd4b498f721ef41e7891b0d8d2d062518b3f894a00bc14188d6840f2c6410348d78cd2167432648598862004429b8a3d095a036c06889da87e70fcc54a45fb843a1e1a103c00b0f66081c3dc8c29079e1b1c3de42078f6611d40ff8617040e31f42fd83cf0d5a1b1c3bf87df09ce204a2fdccf1100221343ed424d8c2e07fc1e786c710b224f2103c2070c2e07fc23a84a3094a19a41268b51079e1aac390870b0da61c5c18f85fb167e2d04298843113c6183c10c8617079e1aac36988d696832f6c3f645fb84a207fc2308c21121d0936334858f0c9a0934137825116820f3c67a87f90fb61dc42fd86d70fd21d944f182ea9683185c0ff86ab0d8e1dac36987df005e308c3b281c70aae1ea4274c5330bad093630b81ff09d20f3c678824d0ff113a6128861703fe1aac36386d31681081e103847509d12cfe3c986650f1513a6334861703fe2cfc5a883cf0d561c843b586d316921c5c274831f0fbe1fb43b289e30f512d463fc86650fb52d2612881ff0ed61b4c2748b418f2611843ef4b3f8cd2185c0ff8b230ee21dac36b86ad079e1ff467887f90fb615741268765053e358c4f187e8855b0ab42ef445f8096117c1f54b3d8afe298a53dc6650d8d08161e882048bf7146453d44b78bf612da598c61718a1021e12c8086864f28b41934ae78cae2b9a312c5190c4912262448126911f17ec44749ef8cc627ba21fc519087d24662dc89189617167c69c8aed118e192c2548b0a965b167c335864b091e126432680dd16172304289802f039a1554636837517a50ec620683b0889b195c2264ad591e632c2050c6570141259632b8b3e8827104c4b244cf8cee133a553c09317752a266188c96942f28b468143fd8bf20ff2244c9df091127e632b8b3c911f0bc444749798bee25e22e4c5c90bd127be30989ee93ef09f45cf484d8cb22e6a2a4c5491099269e3398b9082bf12540af42738bee09ca46cc5f911b1268e2fc8b40929317ec4a4443f8bf610fa4bbc0dd17890bce20d82f28d5f17ec357486f8c2621ba034c41900d120ce24a8832927f1154585492783fe2d4230cc5f70c310c7e207831e9243169c6a0466f893619ba48cc4f9142d199e3338b2a922f0f445ff4911878a2d9a192c48b064923ee3188c7291eb0e8c63c489d8c62244a354c1af0d511b1e0ff845d0c2e22744ae458b84462db225bc0e5096e1b1a23fc47f01ca12f2139c2730b1618fa46cc47d0c3122fe2bf84dd163a158c2b285170bee187431c877f0efa1cd44888884916b33fc3f687d9148a1e32444c80d102e205444487ee913f10145d5840891231f7c3f188890fb1222e1388c5a8d171a2c40f48898ab22c72429c5df140e0f1a414c7bd117e1e1a39cc64b0c9e27d42ce84b28a7b1f9c3eb88130a7a1e6a36ecb6902cd1af62188bb48a8f10bc2a345b789ae320422445478452183a152c2711051081e4d28c7d12260a943b8876b1126081c550881d09ca1ab2243cc750ca110b605880de854b343c683424f8ce20f1435e860e818b103c1e785fb09ba121a01ec6710856183c21685b6801700f400580c5049e108419282a50cea183c1128b2c854b00f412780c5174a108420282a50a8d0c962108405064a2e922a3c7d10e8a0c963358324854b093c01e82a51ad10f8e16c8cde854b1efc01e80c50e72093c01e8421080a0314005860f092a086461a8c6b15aa278c29f844b08a60f8a127c03d049e19d4062800b054a1f442a387450f96192c429857918850a9615287be8bd319d421782270c1d0a9601e824f0cea03140058b190bd228ac36e860f134a1f0c6178aad0c960a0c152839b122d1b7658c86170cea12c43e181310ac21f14556864b0506245c1d0844708a6269464c8251124223ea2f4cb1909ba185c01e824f0cea0314005842b0c1e086411289a510a61bf42fa85e90dba1da43d748538cea10ac3078aad0cde0a0c15286c3877600ba127c7b30f7e093c062803d0d86194c33588528d87093c0628b190f8604c428b87c50c9615e448c424f8f7e00f406287390d8600f421580c50016183c114824f0f85) (ReplayFast.packedGroup 6 0x34d44c24001894630a43da800119e21fec3fc87ff0dfe26d42b085170ee21c3c34b8ae90f4a1e3c29b80a4800305bc000839f101900061e7838508ba10344da87710eea1c3c38c81e30e5a2d5c5748aa908fe0b4c16c80010d0a1bd4358839f05ea01541fd419b859e00d41c885eb0f7a184c0cd84e7097e0fcc25b87fc897f12dc3f143f38336117412c84bf07e61dc2273c4b7102912fe561881b096f09cc01743f3881a117439a870f08be2aa43e185610a2e220a1c8c2cf18520e4467887fb0ff21f6c3ff86ff136a13742b085170ee21dcc59286970e6a1c3c4b482cd0f4a067c574853702261e3c2188011045205a42e3833c872305bc1678c29079e0fcc40687e119d6205c2068259136a2ec42b0875b0ee21dd402280490e1e1c640f1872d16ae11fc16980010d0a1bd4358805507f60e4417a43f3879e05bc1678c29073e1f7c56d87e5081a080c2b0851718461dc439a870f08be220a1cfc7bd09ba0f3c22e840d136a1dc439a870f0d5a24bc10685ec873320ec505835186562baa139c2870b4e2dea0cdc4a506d9031e206845d0c2209cc05088c914a2031c0cd8728869327f435c8b79007d09ce1e78611081a09cc44780a111921d2c0e0827a862f18ec31b826f0af228ea139c47d081a11741e78611136a1dc43b587750e1e1c640f188930e5a2aa413984bb096e12f2167c7b9059e0fcc1a48399074612fc1cf8475070a31f414785b9006a0c5c6a38351011a155c2278a11047e09bc232c6110d7e308a18bcc310ece31f41478465101a1f846758815079e0c5a232c46504b2139c40784f30c31139e22e8a9d0eb21dac273889304e513ce46e8724897f11d463e88191002204c550845d09ba1d6465e87f5086214c442c83330f620b3408e851b1a210c5e5d1840d04b22a742ae85870ee21dd44b689f90eb61cd40f1872d040608342788af5062e12fa232c4650fbd133e1a987071a8d0fce1a4802d00560b3c2dc80350522173c0468d47099e1f121a4c2cf006a0fcc256892513fa035c06d80dd1422091435c844f04da0084059803f0691139e1e7845d081a11f444784e70402080c25f846588ca1f8a25fc47d081a11741e78a9d0ee21dd4387872d14922d5c34084be89cf1aac50a876b098d0fce01a836d059e16e41f9802f086a133e3dc8c7d0f7e1ef43e084658142236221ac4fd0ade27ec05f8a11178d0fce16787c487cb0f9414f40af820202bc5e343e58aae13f21b6c0290122112c228837314220cac2398243016a2a9c1a4c34906b2001c0c4434986aa061400442cf806a0b0e4d9866913ea31a433489b318ce193a13ac62507c509860b48165038a050212dc45d16e1081e33087c283371c6435a40358cb600d208dc0fb044e046a0a2c2250a6e183a08dc42f162500d60058207091e0a3c246849108ea00d43fd87d110320f3c52b877d02361fec1e7828f0fa2206430e81ff0de61a3c0a282ad018a1e543f782d9029105163e88251103218740ff86ab0ed6295c3be88171a422c6c5318d0b04c2051431d836d0b02297a08dc7e10cb2139a01ac00b040e123c147848d092211d401a87cb18ae1f5c017819b0f96227408d87c905da103c4d286ec8237227462b80c50faa195408d419b8fae10d43e381b3113a19640cd87c905da103c18f86ed111e1c5c38c82010406225c3bf82d50c76186413a8689104e1c0c33f8349059e0b0a0cdc7c70cb222740cd87d5023715fc31b811b0efd066e3e3889d11c6155c434877102372694356410388561b0201ac00b006a081a062c2ad0a620fca01ac491091a123c23a810303fe0a3c21a8617018a066c26783cf0de61c7418f803508ca1fca01ac61703fe133c1e786a30e8217d437286ab0da61cc4379871d04a210ac12d85150a6e2cc440f87af1346047408d82db09e608540b6869914be0f9435b80350465096e33a85e904b6183a267c8010caa1ffa232c6550fe9096e11287c30caa11920cdc103051e0ab40cd85330a62185c12881ff099e200412d87e8899f0f3c31286ab0f1a1e8c36980188337185c0ff828f07e61ee41e78c55127a0bb43db40c5892212342478475051e03140cd4465954222c4660419b8c2e07fc37e86ab0e421dac3be895d04c22c6c0cd84650ac2235440f40c582060a3c15680c487e710ac1e28aef07c3004c58842ad8bd203ec113842f16920f82062c25103fe03142998531055a1e3c3d283410fd10ab630b81ff079e315449e86cb05da1e32062c25103fe0314017878f055a1fa400a83d30db50ab621588e315de2b042ab875d0f49031630b867503fe0f3c06286ab0e421dac3be895d04c22c6c0cd845308ca155c15688d50fe90ab633a842b078a2c041568ac087c314cc00b8b1287a708942678aee820707fc14783f310021f6c30e884d04e2092432c846508ce139c3bf877d0dae1ab445586e107aa0f4c1f089950462085434e81030d050fce14783f3186a1b242178653079e07fc12886170c4a00bc35586d3136e19643ec853111c6278c30785570f421d7610c875c936f1f9c3fa876513c61ec2364cc350ca60f3c0ff82510c2e189435586d30d9219643ec878b085601241088219157d1b263f384610f350fce1e781ff051e185c37986ab0e421c743b5877d063e2c6c01785570d92238c1f987c491c719c429883c511c51b263ec84e70fe9))))) (q (q (q (ReplayFast.packedGroup 6 0x4006837708ca31f463583cb08ea127425080af058e1ef2057c4250452004401781eb015e14d44ed807d0396016460f804e87971094261882108061014114836d05f20164017800903d604cc29a42c788ba0f2c3f082c70fc51196000800d06ee109463e8c6b067210d623a849d094200bc1ef84fd04de119219cc43510420ce22e2c00900be27421e5c45d07950dde1bb87c48b631dac449845e8b5f343c315457f994211421bbcc6b001a31f41bb87bf053f1ef43db8a35053d0f965f084c686ef00041bb8475093a12841f287e119d615fa1f2c3e50f7911962ab846487cb11742bf87d907ca00ba2bfc611153a1dac449863b005e09bc1ef4377886a0dda2a4c45d0f6a0f2e3c3822f845e2a721bbc4cf06730db401742498226058a103c403080a056417e85488183105c20c878c80d3100c2028b350181017619d833906ee0f2a006c00d00ba31ac373400d98d6017400584750cba00040068425134a15fc3e187c50b621dfc35986d70e7e0924103872f05ce101c029806884931f3c3ef8793049211822bfc67913c5003602e865d0b5e1974000805d001611d400681bf18d62f9c3be88ab1a7a197420b87c30afe081a006c679028631ac32e8065085208a430781bf0a2a00342d7c7d7103216bc40f45b194421eca2c3c8b50f91130626087e2840f081c3f0457f8afe1f1c3ec89c1117d15fe3d988b504e222fa2b2c8110fda242c407400d801a1f1c3f087e50fb2270420b88be801b1efc3e1857f0f6e137400643b58f9e2b64406420792ce1e5452287d080bb000402e8207084a2c7a103c05d0cba081c1da45498a7e13c62288b550895081e32e805d09e206fc33c800113c6130c23a87c51316081a261c405104224ac26144f18ece2a244e78823111113064078d5f14da13021dac4f110321f9c40f87b1103a24641da44f19046139e3e087b50f860ed43ce44b791221f92034c7b50f7a01a43c3445f8f7e18643e043918f821ed43e183910f390c764a187b682b3100c20282c9018314fc228405d818206fc32e800100ba109418e815900121f1422f8475093a1284103802f0aae139a22fc31d080a2084261805b005e11341a884470a92112a226c95b0b82096e0d5812880bb03040df865d000212dc02e8009089a1274250802f04b6139a226c00101d2256c094832b178503a61a8844b088e02441a98549005d017600084b7037e117432e8093115e0c3463587c500ba11d40748be704b2113202ec001012622bc5e1805d08bd0e7e0d6812886f7100c59a844682b306fc32e839f0aae0d4459587c508ea081a060c6790002030421289e313ae12dc18e8009030a130c24e84a1005e04cc674811109ce15dc1bd837f02b1139e6368d3289871014410836d00bd0c763848093115e0c7404988af10b60db422fca1106a2170401740e998d618444a98be6818306fc22e865d0002030400a84b708be03a420586070c06130c2ab8351178611d4103868a89870614001895b161a153c12983530b6a12fe0e4816681d3000c00080e906a2289c5e1445f8012117c303860304c2277c5f28b28896f0d541cf83511656113c377808d030615540ea8463847a06be0d7826c88bf00243848093115e0c34201831d894200bc0c18c6d1652031e0d783f2818306fc32e8001085208a406380c101d2096e2ab8351178611d41038819053e1fd2103cc6b17ba1dac4498be681d30614586854f06a62cd42da81d51a66100a063c355073e0d44595844f0d0e1bbc4f080af00ee10043b1837f05c9003616c841707662c742b1856501d21cd438786f9110a0c7408b800d0d2a130a060c00900b2024c20388af0619000600087b88037006c31540a188c62432000c0c1006a0b0c3df80a1000203043de87c508ba0f3c12d8b4917f2031a050c7bd006a000406087bf0f8a117420683cf0ce616e4308847d0cae096c5a48531018e15e44b281f3183200841328be904de028446440c78e96077c3bf40c1800200d406384b70cda0a04327864d094616c40d981cf0f7a262c58c866d0502193c23a82950f7e08f4123820708ba10341e7862f0ee21dd438787190e5a117c4878a8b07ea12f405d82f1018112de0638767051e262c25b81bf188230c44b684e708ba189c3b8876b0e6a224c25f881f041a145c27840c7806a031c279c9810f89139e206845d125e1c2c38788930ee2189c64984bf88fa34b225bcc411862203440b8819102a33ac2d6855b11bd120e63e86110c6d12061e788bc87e715dc5758864873f0d544aa89e512be330c5be4399839605821c8c1e10ef10bd64fa802e859f1ae40c44297982601e20efc70f1ab9076e046824481d31ca43a885c503b60a5c2418481104e03a40ef42978efe1d4439484c10c7e0a5c2e240c7818e21840cd802f01db03b40498aca833700a4252809104ee3474004812f86aa079a076c5a7030624841aa8554818f128c56e83530b4a20e4228832b15d608ec2a840559a3a0022000c2cf006a08b4000828f037e19e402a845d0c2230a406387fb18921f8440b8a39153a158409787950ee21fbc4f188a0818f04c40638cee80ab06fc6148819154230fc3f3881f08ba09642b085170c5e1dc439a870f01da34d40cf4001859e30a40cd83990ece262c00085eb0f7a184c22e881b102a1f8c3fe83f9081a1dc439a870f033e) (q (ReplayFast.packedGroup 6 0x1ed21e9c4910071076e0ed829286d31d9c3db836906be1cc444386af0f710f2e2c28368876b1724248811a84eb19c429983d30a8e00520afc15f103220043fa82751039057e62787b705b21ee422f8cdf02be1dfa1ccc7b90f7e28d45c543778c2218ec46e89e6861b1edc22f82fd0efd0c0e48a84c685fb1cd41af42e9954e00220dfc1bf085e134216bc26504b20a7e3f087db17161f62132c25d0cb20ba43f0425d8c222d0a0fbc1f7033a069c11e41d78f7231540eb4253835a049a11cc591105908d60d78cd4840f00a401681cf16d2091411e8163011a0a4a0ebc7b90f6a1efc3db809f05da0b6428c8b88838f071c2ee41bf89ae320c225419b90b605fc0bb882d0011057e38c8815063e1fc209eccef0ff504ce3ca81310f3104be2c880be80ab336c3f04039801a024413b8054801b00a4015812e80030004006849f0016271c01c80bd0cd21ce4664864e81c70a043274039893e057c07185ff1a72193c143887f007212ca071c02b10ba0a240cd8d5a817b00ac1b64039874215fa006c001001a00e405e842509e62bbc62640bd800200e400584a1093a003414a813318d604f44de80e311de038c65f800f12260ed465c87c9017a1e7a09ec673044a2bbc0fa85330852093400a86dc826700e40058475037e04cc20b89130fde32243f94133837e3104489845d0266353c4ae8744826731ac3b5877511261cb42af84bb1876207a095c049042903a6010801f0aed02be0e98554807300340008133007202bc21280e908ea1274250812b0ce62d242988013027a1714017817f04fa07b411e8bf104c608d43a9413d894212740028093005e170c29a84010be904ae3de8c3118d631044c5845d0f8a348c5a940e9800202bc2128039186204cc635800d040e100c2028b4900b60b9c17e82f9125600bc62087671316002413e817f047a091c131812918ee04ac3e2862910461dc439a873f0a02205c3d5838b102902be01c8133001a000400b80af08ea127425080e90ce61ef414f813d04ba0014377827d03da094c0eb824d0c0618144fb82b717e2099411c80ff069a013c03c844f0802306a129cc6b0af2073c11e82471236094a12ec30d04ba002214fc7bd01d231ac017827d03da05fc11e824704c604a4519824d0a2a246c3b38c31190e16bc3b8876b0e6a224c61682d913a909763398093005e14d413e81ed04ca09140e7824d0c06181420382b700b203fa129cc31190e05662f6863681d330c46358c41194e311469640af826600340008bc3065604a4057800301d209fc13e813f022208ec228889f166a017c214840281d302bc003803902660034074867300022f0c2e7808d194211cc18683a5072e0e042ea85150f7a1f1432b829f102a1fbc5f0882506bd02be0008bc3065600e400680af04fe09f4017818902b2002419683030afd056604982d7165102be01c81330f7a0034074867300022f0c195845304ee0f942e78009011a328423982e706060e041bc802f03da2a942ed85150c0a15e44fb824702b21d9c6188c6b09f60a7c057873c82b3206440a87ef0cae0f8a074cb1f0073003400080e9084a094c5a4825d080a20840ac853f0072173c001827f00bd094e00080e9026600341bb849d0942094c017827d03062dec4208b6900460d3c094855318ee0dfc49d800886ef1094201840505fa0be401c8185182e00bc13e844d16f62e4c11ac129146500e600480390e1209f455340e98266003400080e9046a097624e84a1005e09f41ef42538942127467d8708846b00045e1832b1a3208d40038185099e04a41868111194204fc16b8534846b094c2b689d3001103a60068001046a03a2129c00106ee2f0a099c001001a089412e849d0942094c21a84250a6e2b04237802f04fa07a41e5839902fe04cc43143998b8a024c35c8245024e0e621e5c0110b16059c4ef810b079510d61128b1f15de07d42998429002a059c0b488c1005e072c09983cb97ca08f2129c00104ba128424e800d044a094c212853713ae2b0432981bf005e09f40f4818316f608f44208b69048e0d3c0b08c630226155c22e862f0ee21cd43df8cdd033e207a129c00104ba128424e800d044a08d457781f50a66130c214801502ce05a4460870904a508d6250849d005e171c13e8b7b046a34ca12ec001001a08941e58bc304ba11921e5c001001a0894212853710422b0420280a50a7e344c2e7425d800200341128bc3086a03a600683cb01d20614586825d0a9e0d4c13e85b48beb00fc13280508b8f00bc13e81830e1200241aa88450aaa08d62ab85790f7e310466e881f09ba08d2232cb1f086b19cc0fa853316c50f9601580290122079c0c48373106d0f2e0008b7d001a2f0c1a889e51a350dde2398339811a34bc22840af8e6622ac3168a1f0cae1192006c001015e002c23a8c7d0942003419c8b23192231ac63e876b11260dda19ccc6b18fa244c19c877d06ef28fc3e24339922631f445586e1184634242ab8cb90e9e30e40b58beb0a9d02be006800118fa31ac05784750f8a10d42e387bc815f31f40008377084a02bc00683390f7a0f943b887350f7e1e741e587c08bdb23742d745c788be1df445583e588ba0f9229acced0485130e1aa86ef0b262b3a232c7a9101e0f2e2ae8946858f177c2ea81c903ed08be22e822e817b047405e40af8f8a) (ReplayFast.packedGroup 6 0x91c2d783698ed62b5444982d906bf1fa43f687f30b5a1fc2156c02d074200d41a5839d0a5a2fc458a85128337309c19289f10ee21c3c05fcd0f1ab902960bc8c4110b60004223844b067e024405f8c31005e066c156800906b208f40de8023048e04a4244852d00d221dc2bc80a505ce309c3e1832d06be292c40e435f9316292c192432d8e9231fa192c80f13f21ff2156c19b105a098c11e40bf82f2216c5958a7f017d05e6000817904ee0ab4186c02b0612100c204842900bd0ab6000817904ee2df4156835105320c341b68a1117050c36195800917fa0b2c1b9847315fe0b7c0c442ad88960ab416bc30919410ab642d844b011a0244156802f033608f414981bd05872ff4201860304c90ab6225808d0122111c42d8b2b069e00245f48237852606f20bcc237005a00ac00081790a560bfc473839b055a09dc161800710ee23e45ef42c396fa1db2156c237000200b401581790a56239c2d0857905fe216c16b800910ee19742734179846e00b4015865d0002173c04689e1020205e4229829d065628444c58a89047a26240c4810f0ee2002c39a852d0c06181400b807d05590a761a8875482f3000411b829d151219742b882d705c2216c00482c310960e741c18449011a00940bc823d0526349c09a82f7937e0bda161ca890cba262c000887711e626fc16142fd952e1fc217bc98b11e60b0a16bc02d00560cb422342c38f721ef423e8390853b216c2d08b2b1a7d08de000827706da0a74295823706a2284414c823d005e09940bf83d8846f000414e852b0b9e02341b68277046e00bc132819b05f6002411e829317310a761b685cf011a040432e800105ae114c1a88a11053a08f44c58a89005e072c0e78989179e14343b880170c06181439a82c285af0db42e7808d020209dc32e8001046e111c618898b005e066c611823d0ee20a4c39a81bd00120b24132824f0c06181400b82c396260ab669281d6853b000414cc039155600ba132c50f0a16074c2d9424f8a5a04dc287423784ee000401c8b2b001208d651d85a3005d057e0af87c28443143409c810f1a5600ba0fec5131462043c69541d78fc608843bd41a38fc6137c25b415f8f7a1edc3e084df1639046644d87f0818b143c5b4850a80d30c2c43b8008807b0b24004403587420e74285400b8a1a0e942874001800200d4247800b058600d4000848f00162ab4144866b0c9621fc14389c7064a00f421583c110c20eec2d283a109a213642b8845108a61644049823b182608dc64184b303fa06c40898125000e0b8c19985150f6a096403486630f8500f601a8001091e19ac325857900162ab413789c7064a218401e85a507420e6c217898b0ae2111c22884d9053e114c2348591012608ec11b80e104b222641728ae10cc60fe43bb869105360a7443d81d918f501a64c5876712f618ba01ec48f0c9615e414488610b4a0e841cd898b0ae216dc14f84530b22226412c866307f21dc43bb86d70d2217ec228826f047608dc14c81d90362044c4cf8216806b000401e80350916002a01ec001007a122c2108ba5080a068c062867500d220844d383c1005e09f40af4069891610140d1837b166a11a42c88bf1023208f413e8069005e03ec1cb84d8818b000401e848b0842101406284f30a62093a0dfc53704522daa0d1c09101b2173a062c03d0002122c5d282e708420dec59a845308d616442288119012201a427984d708ca30c4062815d84b21ed2062c7c511e21d9c18187710e6a1cfc1af87ef05ae17dc27d403d800200f40ae848d0922068c06284f2834733ec2798275055a00bc1ef81a282bb00f4000815d134e13ca0afcbf10b9e09dc0af823d01220234237857105ed057601e800102ba005c27983b50346133c097856f02be13f413f802e834723c43e2836907961eb4041877a82bf130c420415d807a000413a84f2807b00042798671007a1234248815f085614c41e2860f1622071c0ae822b00e2040c6a4859082bb14c40e3844d02b9057e000803d08ea13cc147815f173a23c43e28c4f061a0f7c27e826f0aae27ec1bb8247178d057e000803d0922123427986710a66135c00a802f03d6057c0d181c7182a2b341e1816309d206b42ba41a383d614cc10382350da213a20afc1eb002a0a3c1ef826f038e30543e283ab02ce08640eb403d89e60a3c00084c7007a068c47887c50f6e1ed417e839904b221ec0af8635013d068e00084f3007a131c338828f0a66135c00a81bf04de1f14272845308d616440f882650af2175c0d681af0346058c12180911829139626b85330ce2112c0488c830522305426a81eb175906fe26b85330ce2173c048808d190608d401783bf037e13642c8860703e205a40d68a06846b07ac10385d70ea608d42ba42d79aca1fba132c2d704ca157412c87e2807b14c401e44c789e60004267812f02fa15bc665884509fa09a41878911098d135e33885330a8d131e267802f051e024401c87cd089609bc0be856f08a6090c2a787c5048e15e413244c3804611a405f44b3802208a462e446597d627ec2a843e18cea10ac0a285e907c10bde4ef80250bce0dc400482f7005d0576298815d005e17742ef81cf08c71b4423141c7959a071c148444d8a62057401785930bb910d6272854282931ff40a4879685ef0eec17b832d19a10f8e3be88ab10d2))) (q (q (ReplayFast.packedGroup 6 0xa40bb829d0479051e11a8001001a149c052812f017a00f422982070a16031428785790b320244618823f04de04ec4df84d70f8a2fbc12e863904b2051c3bf42358002003429380a5025e02f401e8453001208e41038c310ce2091c0d386a90bae177c2bc8599078a00bc0f380910592173c287826f027626fc26b87c5060609743b88659028f1c3c0a3412f8b1a04bc0bec17d0ade153a0fec007000600a413f85b303f900e6085810d0072144a0d5c179126e30ca0b0c10b021a143401cc1f70479003601c8007014a00346188001131613c4048802f037a044c0b085150a5a14ac2fe86050252008c0d583c913ee2ebc61a84530c4e1dc439a8199964e0bf20b0c00709e20244017813902fe06f4132829d0442072411e8161035619d42f48129044a059c307832900290586003836d06b2111c228846b012208da01cc0a5001a000401c85710a5a02f40928009040e058411c837104c600bc0488198840f2ff45d2416182c200e20ccc0bd001214b4092857108a2112c1648591057a05dc5f6824082c30584000852b0a5a005c05285fd0c0618145f1819913c20a5c64141998b9e14d4067802e82c3000429580a506da0f241238c35001a262c296851518622ebc22981ac80730034052800104ca02f4004803d05920bec22984690b22079c014829d046a15c401c867506e22fc40cc8124807302942c8817708d608f4000850d0af20a4c01c81c9040e05841148014846b05dc61881c5026e262c2b8812511e606c41b88247186a06b601c862b0ee21cd461982d90fea1fcc2be87f0807330d4273400d814a000400682770a5600e409785fd0c062f8c067802f037a06b45554039807208d213bc00d030a0294000812f003e09dc137829d04fe024461a844b0486114c123884f035615e408881350a122e944df82a284ef00e414c81ad0379003600082770a560294261812f07920034154885b1a6200bc3548aaa801b04bc00f8029001a0f4c0048aa7019e01442fe842f09b109de0528001098604bc00f8277005200341e98009154e036413f8051054210a445d4277853a09dc154c00906aa00bc2d1876e85430294097801f02fa00341e9800912ee09bc6988453048e213c2bc82a08547097440f87e70f62158454342a1937e30d412e87c4817b024c186885a814b000405e8527014a0bdc001800712060b5c015859711c2002c473850b026a043c42580170522018c33985dd05520a8c150860f04862414219436d8042283a19cc7bd08fa1ee217bc001017a149c16b8597006a142c228830519510b5e05e80a50002149c17b423b865611cc0c480b7165106fe1a9836c817b02940df80bd00022e0419c82d70a5a14ac301823b073a100c1b4cd0f06d108ee000852d0476141c28283a885af2df45c08001001600d409a844708a2114c19282d706d3262c6188c4115120da4313436d8b4221e211dc44708a20cac11d8b38837f02f40168001037e0e8401a835f873a2ae20dfc0bd08a2024c0df433980021d541a98351088d0c366a58960817b02946898001061a14b405e8339000e00041b681bd0252008c195892c86730004186852d017a00041b6802f037a0e7c555430d814a000417bc29d04fe0db2174c77d058722ac3da87bd1a1e26d205ec0a51a26000405e852b05862a2405281f70a5a31041748091012623042898bfd05ed0ba600080a5017a0b0c0fb845108960dcc1ac82c902b60af2161c0a50586024c11d800916560d4442242c3814a1144225837306aa0d442398c6d016a0ba205ec0a5000202f414ec0c5118221fc28641f783aa16ca0bcc7c11946139a0adc1d10a25029600080a50a4e056c470817882b7029413b80010a4e0a74015802d0b2e002c01a88e70a160c141cb8009026a043c4ee8245011a056c3398bf10baa0e04223415b8a4e07dc0d7815a853b0004293817982f20b0c33982770002149c14e8009007a0cac1f280c5005e0bec0f68599049905e6000852702f20b0e481802f055b02442e7417984ee0004293829d001200f40bc82c903ce11442cc808d0a1a11cc0e2838106f2176201ec4470896024401e80c4853b09dc14c833913f505e619580010a4e143c285859916d20624048812b94220902052c00104ee0294186800102f20294620812b1862262c14e85cf012200bc0de817f0272044c11e824704c604a4446887705ce16bc3b887350df2046426f89b109e90466407811910350a7600080a504ee0b0c095c27700020a641a884471656151469f40a5800205e413b80a5065604ac015802d053a06fc1af800b0a5a14ac0fc82ad0c162be411385fd05610d7e00388f913ba04d45f88379055a0c9617f8bde855b30c46208377151106fe000800916fa066e182882a82570294000827718820ab46188325000e04ac296852b15120c2c1bb81fd047a073c2d9412b800e0004195898b1862114c620826504420b9c18585090b66072451981cf022608f41238129037e309c3e186270ee21c3c36b812b07d6066c024879a825717cc1e7812b0f1d0c96156800102f209dc052832b1316114c620800907ca00bc192852d0a562a241b48988864b262c620826505ce0bec5348a89064a26343b5839111260d7a1c8c12706f60b6456a437b844a04dc0f48160855b02940008351053102960bc8001014a0ab422343779316) (ReplayFast.packedGroup 6 0x494004803f13fa210435c80410166091c1a783f300a21a1c2a6885908a623e41bc857917be0b9c0978801187e1202097c61112a618da052ca69188226fc09786110c6e1dfc3be871911560464052412f9002204c40f87f50ac2104a092c0c706aa003404a80010072037434382fb05960df442041198ac22622063c00d012a037404884a1005200e400081bb005200ac2d9800703fa27cc1104095812a003400080c7023206fc01741198002003404a8119018e00bc063852d02f1046605e80c7005d0256000812f0a5614b401c800d012a17f43028119091a12741b44119805e06f412d89f6812b00040978571012a262c295852d186200e40068475024a310454481390012024c0c7849d005e056c13e853505ce234c123816b0b5e1dc43b9876b15aa1be43a48893023205f42f18ca30a8505f64988b8482b7056c0be418f895a24940bcc13b1a5104e6002819b005e04e45fe84ac824b0004097852d024a15c42958039001a122c246802f04fa0dc40bc8009061605f616f88d282f3164401c8001001a1234017812f0ae2025409c82c9089e02340128383099600e4000800d091a00bc13e8675091604bc4c5852b0a5a005c28a84750c0a046c4df81ad056e07643e286550ef21f0209cc27d05be0b2c222834d106d04be000800d017a0a7401780c911a606640628039025e001c0de8139048a08f4220844517e215c412d822502ce0c8403482e109160f341c1412f8002003405e829d005e032446980c50012079c5fe82c505f60b2411e8001001a00e42f48675186211d41238bf104c6049c2b889bf0f8a1f0c1bd845b099219543078c8b04321dac500877a8073003400080390a4e02f40978007120600bc248809101ba27f468e8a1106da24a2097c001001a00e429380bd08ea04bc2c68a7d02fa0b9c60c808d02f21244250823500120d5417d86870a9a29a42298557137e063c4008aa110261f9c1fa89eb169d063e4df86110586062638b817f8f7230ac1fa4179853a06ac017412f800200e4006812f005212440488235001205e41648687065628440c48a8e82f300040068039025e12844df8527092230c423a850b0af21f141748482825f149c05e829d025e002401781618192234a097c527017a0a74002802f03ce166406481990ce2118c2eb40bd87460e9c28540a58ffe31641fa4039814a003423a8001017a058428a852d0a5600e4250809101ba347409740398002003405280bd02c214ac2968007186a00bc0de80c704b600e4185848b02f22a220b0c1610052024406e8d1d0b6608820b0c29d005e06f40bf80c703b6058205ec001014a003405e818f046e031c0178091046a00241aa868706a2153404a85030ec508de0c78001017a14ac61a8a89000214b40bc418f80020294006818f05ba031e55585a30306155422280c70a69063e006848b000202f4295852d0a2a11d4097c9bf186230d40c7898b106a1f9c0978a1c82b707dc0ad41e7895a2ff406240bd817a0294006800103ce08dc25680c5053a1c245fe423783ce02f4006809101ba08d400483550d0e284411f423581b603741a441f3895a291c06241e7817a0294006800104ca079c014892501920a744698bfc83cf0294006802f012203740ddc2cf048902f600080a5001a124414e82dd017a06ae2d181830aaa234c697419983920714286418f8ee21dac39a8893143a207c40e890b0fe903260e581cf0a1902f6006848b137e262c61a84750f8a0f8c50e40a5800200341d383a30a1614ac2968d29005a00ac05281bf05220322052c001001a0e8c1d3850b005a2ae2006c0a50002003405e85270ce2165c1df80350bba17540d4803c825f262c3be8c9b11560b6443487d8819327741238c35131630c431487710e6a23cc0d540bd801a0294064818f00020324296852b002e145409780a5001a05dc05e898b186200ac229811b033106b662c81498f321ebc17987f2819302940978001001a05dc05e80c91316001c618800b006a17a409a844708a623e40a488f303331f140b98771014e189a0b9c7350e1e30cc16c87e9121e1e32097c00d014a05cc097818f888e0e545d7412f801a00040b9852d0a56145405280bd025d05ce00080a5001a032400380bd005a00ac0058035026a111c148845311f227740a4824702e505de1848ba482e723cc61a898b186206b20a4c3bb0649032600080a5001a02f401680c9029215c404a819b0012024c22883a106bd05260008035088e1144234809300120c14165850b07360b940a3c5e90cea10ac19d814500250326000800d014a02f40648571012a066c00480010a5614b428a885b025f114c4c58c351862189c3b887351866066416c811d0f4503260528001001a02f41c2802d045a002c01a844708a211a42c880930012081c18282cb0a160e6c09d850b0af2063c22982cd05ca10ac19d815d0191045e39a84f5041a1ab2064c98b186a30c400889bf0c561dc43b587350e1e224c0a484df10de13d408b812f04ba28740dd80c9150a05ca097cb51100102f61a985a11aae00f62c88446801b0294000800d0a4e04bc01e8007120600bc04884f0807b0004052800d025e19c429380bd001200f411c8469028e2fc40f98177005e09fc4768956828f0294000800d025e02f40048239046a05dc0f38999059224440a341778a4e)) (q (ReplayFast.packedGroup 6 0x2af2181c6b916f208fa17ec7c10f861ed43d9857d0c790bde4e187b285eb1ef4178c7870f6a284c3d942e98ac62cda172c04908360fb2170c11d0a4215841c442d781821fb420d879280d7096403542cf806a0d62057caa3015d0b2e06d82b48587059c0b281ef024d0ad6255803109590aa61e883cf0fed0a4e5c68ce6827b04f440041fd87360e9c26c41e780b22ff428941db947e23746844139843a096422c8712825700c424e83ff04c90496018849d06020992018c031091e00040eb87c3024a211c0ed81258062123c33580010272049409541db806200fc2478001165a2ab43358125107a076c325857903ae1144225833f08a60ad20edc03f0062123c335864b14b200040eb8579165a1f4c3ea855b0f8e114419f8259052506e62b788510bad04962d5864a806300c43298001027206cc01784a5024a075c61441b38ca606e45f985ab18520aa4435415f8b9a1f3a05fcb1b0f6500c60188001017e167c325866d1812075c01f81b3107a13fc0af844b080a076c304850c82bf00fc0d98031000202fc604859f0c9619b40eb883d02be14ac286844b03b70cac1a88aa30a9d057e0188001017e167c325803f1812199c0af830b0bfa142a0afc03f000204e433681da817f000401882c3017e079c2ca898b14ce0b3a05fc00102be14ac01f82c3024a00c405f864f0c96165406a864717020a6419b8bdf00221ef44d28b6482bf000401880bf0c9616540af40bf9a1e02fa0bcc9e100ed02fe334803116fa07f416b898b05860494015803f00020b2c11a84f1019618042ff89e100ee28b40bc870f185602fa165c5790cd20bec165833f0f660ad650b87730e920ad20afc5791316057a16ec2c906150b5e334898b03fa0b3e2bc815e83fb0b0c01881e7805600040f381fc85870b0c00081b30062231401742c3858600fc0d98cae858700040d9803111ca194215ec8ab164503b63ef80ed0fc90ad63e0862114961f0a156c10f027509de178847b14e108de09a800a83670004018803f005216ac5e6864b050617f413b40ed91361f62049cb7f180d00c642b849f149e127c3dc8475046e03b400082ad11ae2bb433687b30f6a1f0c1e78001018e06cc3de845d11661dc43ba870f0e321cb45ab847f0ebe12ec25e82cd0f6e0eac1d68bdf01d614ac173809307ee00c44cb40c78a5a031a156c0010b4e1294251849f03a2073414e8b5f0aaa14ac5ca4237846e000433681b8812716ac4808092846f08dc2ce800111ae0aa62938ab0854733643e342378f861f0401f8237000109761d7891c846f1ecc12e87b5046e1e72150c137179d0976296825c844314bc110429988a20e7416484f0852f088c50642938c260cb42a0417b86d60d9425d408b9656111c225834f011627ec0bd427d811e13c213bc65103b60a72131ca2d11561d1c6458871137109762d58b06847722ac41a8c010f8d066e0cd802e847303c44b842378eca22541c5423597b20d64278802106b5088609b851083fb194406a84f108a207ce164850a83cf00a432880d509e2114400382c91571076e2d4848683af165443541bf8e6a067a0d6c521164906ae0178b69097d063e3b987b712d20ecc4c3879c82b326943b886d702b105f649387b282f31dc419382590c5905ce65a87d082c31f0c3e0815b8af61efa0acc259041d04e625188c4825700bc092c66d094a0e4a080c0bd006a1142063c5a3160d024618580c4811b00d416480c4807f003401f84a505120ab201fc00d007e19a44d982f4807f00fc00680010cda0a044e38bf310a900fe00680010122128c01f802f050e309201fc00d0122128c000808d007e00bc1438160811b00bc43085ab044101ce1438bf2807f00fc0068091093e040403184a3000200bc2d5828701da0024285864d059214340648137002e02340398124811b04ac2274073811a2784063882f00e50496479898b18521f0c0eb861318461dc439a817312162862080c00d0122128c000802f012716ac00482fb0a15024601f800d000204040498091005e17f446240938002003408080030126216c017845106a60d2c11d4101850e2f3204ac9c9130d0246048802f000200342d4850b0612018c005813511ce06fc01a8095118901ce3068072818f02344f0810100e90256479898b002e194c2ff8601088e317422981d70c26189c0b9877081230034000800901220a745e6802e812316a4182850a807f00345568001091e19ac01cc8c510c1003600680950922000401f8527007212841c380dd012200a4063858d1a3a2aea063c001007e025400684910942024406e8527137e02f423a8c31018e08844fe8579048e1f1461b8158818f00a40dd40958002003401f8527017a0254052c903005d025601c8001007e149c339800d017a031404a84ad060e0a740f981610011025605e82dd0b3207b447b875309960ad201fc00d012a0374048800100720344014803f0a5a1ae42fe860514f100fe00680950942031c248802b08ea049401f82e706160b24343845306562bac2a68579014900fe0068095092212840928a69137e037404880c71a3a000462080db08ea142c2bc81390012234c01f89fd0a960104123868708a604bc4008813103e1fd4497870d128104e61aa82cb19661a1a092c00d012a128401c89bf01ba02440638d1d0002124462080db08ea) (ReplayFast.packedGroup 6 0xac13e4091817a12b406e80d1056500f6112852d0c1e00140188371084200f2047c05f000a000c000852d006200343298c41186a08941b8860f002a10840468169007b00f405e88f504c900f60f7859106e20014296803d089600d40478090811b2f94158405f800214b4018805f011a0564092815f0a162f3c162813703362e740a88653186a08940d841518062003402f80070002057c5e78137031a05640928b9d146e14b428587c5058a066c0468571131605440b182fd0cea06c607a803d12120ada0b1c98b0ae20004296805f011a00c40ac8125000e057c5e78a37001a142c17d87c5026e2e740c68151002a058c0b481d9007a0cb454988350bf62b5c563403d83de00f20b1c9a50a5a28dc0898be502c62a4c33a82b082c720d412c85fb12b10546018800d044a05440a98267065a06c42c8844900fe30043d9415f8062000402f8159024a26fc00689a5131614b451b857902be093c09b819905f600543e2816702c608641128113186a0bdc3bf877d0dae22ac41a894482bf0004296808d006200345ce85b3005611b20acc0070a5a2ff41d0824f09850496018800d146e3104034c9a5137e0ce43e084df04a21e243e78cb918ae028202fc001131614b4018800d146e002411b813510ee14342d981c903ee00a4092805f188201a41808339048e056411282af139a13c20acc9a50f6a09440af406980623104000852d046e04d428685b3039215e4006801502ce058c10c82250226343c0ac405f80d2108402f88ba80d300042968009026a14342bc8237006200340348371186a1f1417ec32d137e18e43be88ab017d0496000852d001208dc01881350a1a15e44c5800d146e11d4092848b00d20dc461a832d137e121c05f412588ea00042968237006204d428685b3005207240068c41095a0494544801502ce089417e408d80620d3404643398f8a26fc19c8b21143913fe32e87e5103e222c3ea44fd806213ee3e284f58f821f0c3de8adf0f6d130639a8379875a1eda167c81d059e207a17ec32d18b60bf43bf87810f061cd44b4872d0aca03041c184c10a3e29ca167c8130f361fd41bc87b083e71794179408d811a07cc16743a1860e142a046c3a10b663584014808c871700c43e240398072193a12ec52503c2156412e838a827f074409f44e98bc61edc53287c286cb149416c836485c3086c3ab825905c21dc21b2c56106c911165c6844512d5020e041879c89cf030448683c107d1139601580f5092e2f8a267c0cf17c513262fd87b4894f129c5e044c7929a2b4a0d1c7df121a1e2a0acc1a302b2285a0efc1df0ee1130e26185b3005625d2261c9ad0a7112fe0ff86f285cb1e1416c82e4896f0b641e089170fd512ce1e8880489630f443d344a98ece12a439043a58fae1f9c3d8881914a60e92179c79d0f0e0bcc3db43cd879a1e1a255c9a50f6a1ef43d9865f10510bd617a87c48953187c3e98623100d0f263fd8485100905ce4d286d7079205ca0e9c1d3038a175a252c4250a560e9e1808a67074e1022251c66d1699126e07d86770571090630a88ab0e3e18ac21e824700fe09021bbc3770a15126624c849a893f0e9c15a449b893600ba247c00714c1122625c8626890f1dac44986410f89120e401865710150d5e2a7855506ea0d5a23fc259165d11ee2f585ef07a2200c4048a650fd511de3f981310fdd083639a870f0d5a221410683ee88df26ac3f9446b848608f406a829088d3231c4308465918e193c5f989a888c71cac25d445b90620fa2181c9e1060511365e48445919a2b4221cc457097227621d4c55b143610e431641ab834a00a40d5412182420ea46744441860e104e20184930813101c1c8840287ff1e6c2be879687f302f4062436386ea2f4c1b143f784fe08f21f9c0c7005d0ac61f983f7056207a40a7850d001616ca1fbc0cf18ca0a721f9c2b90566053c584850c86df03744ce43638a8a142a1a9c58d004215b42ec836f145d0b0622c8c0a846715b41e185d48463089c214860e832b22bc1a9849d088e02ac2d087550ec2351c57541098c2a1b8c3918771046608c421d862d02120b041b1819501010f9626f84dd0f2e2cb43ca43e38f1e1e9417987e884430f144d741f9894e12a41808221005d06760ce81f8838318dc0e0863a8447088c45b43df805e12645ba43d98ee22b4a1e9c7c30a2e1efa1e6c4610f690f2e3ee87650f4d0f2626e86ac87830b643c643b58e32347a1d7c01116950eb648587c0836f19842b089d8835306a40fd40e78d9e039c0db43a9833a058a1d2c1ff17e90e7e22c83e6873b14cc4514399885614c43624395816e11c202cc05b00b22ef21c9c7d90ca612c43c6838300621fac50c89170c2a23344da43918802036c0624389884a0e16180852b080602f406280db080d0e0e3fa87d909621e342c3800d0fd60f4422a84791409081630d82050c6d0de616c852308320ecc45c890a86ef2f5c28743738efe190207ec4d109b202c407e43718cea10ac0a2436b88fa11dc3e280310f750da63368b6116ee2c0a1b2c989104a2a021afc247025d0d6e11986a704610d6601f87ba86ab0b1447e435190620b5c1f4434b890a29c21a4caa100620aa2193c30b109600b4193432d8e9e1eca195c2d90cf90c9e2cb8bd0864b19643ed4321833223da186c49708421012182c92713fe)))) (q (q (ReplayFast.packedGroup 6 0x98c3e0873b0f7d045e51b840b053225bc08b87f10fd21fcc3f5855b19e6198c22c8b32822f102c14c896f04b2045a14cc73d0e8622ac38e8cf30f6a1fdc3fe87ff04fb116411bc66312c5045e51b81170e7a1d0c455871f0e8e1c7467987bf0fee1ff43ff83a908b210f208bc96f0f86045c60884590a3a1fdc4a48806822f28dc331862b076a1dc2039c421085610bc205866b00e6045c01c864f08ea18c41a48cf30e2e225c018878704ca243a08bc073022e1084215840b0cd608d44d28b190c620d2401884a90e2e08da13bc7a70b7a1e12133c8070f2e1eb410f85bc84cb11643dd424f88b2093a131c42b0f6d08d63358234849f0b642ae8c0b0e6e266a09cc1390f2908ee0248790846f33cc23a864e846b2fcc24c864e80e710843dc40398cd600e40398498838b07144ae422f8f4606043ec42238cd226cc25389a0843b00841e1837d0625084e22c8480841f0f5c22b8afb07e9081e203840300b60fe202cc3070612016208fc69905d2047c27b41f78b1a05340dc8aa283e3096456941eb874e230a0f4c3c50cee0c8443a88e68153105c05441db8602122c2014181830220d20e4c203008a084a0e2c4b5187106c63f78a65101906a648981da8337288c2af4195800e0d520c7c21d08fd06362fc834a8317103413b417989221f32044c40d13f1018e2fc8afc809f167c2a6400981120022026c04d00110016002804e8007000c031417195a61e420b1c4590fb9057e3fb88010f1e0124226415988ae2aca0abc6150f7503763c6879301ba29da0a9c0c3104d05461e887dc829f063c4ec412b9392248a093c91f12721f62092c66b022e0a2414383de822f19ac327864d0b4e126207fc4850f7103763c984790f21035646f8636814b00bc2d088e6813f241c10b409b886214ac307409391a2083a047c0dd053901ae22a82d90a4605c2034c0010122002c0ca83f280a705a40b286e9038a07ec0d480230aa62f4c049403d891e0b0a01dc253024e008c429400d8f7a0dac3dc400b8002002c01d800d0af20a84029400d800214b4005803b00be00c421887c513c600f4006808f09ae01a2029c52d00be00c4473850d0a1604d417d8009024a124442c403b800201ac1508031001a0004296800b007a027c017803b00a628dc01888e1013500ee2968229085e151c24680350202111c5ec803b099a01da04fc00b0452000429680310056027c21784d701e61244132829901a605e204fc0310016024401e800d146e00c404dcc7d0f8a0cb43de82bd0efa23243dc406b807a002c0008031001a15e403584d710ea023c048c42900b617c2047cc7d137e1f1417b82bd0ef901ae01e800b000214b4018800d00a610bc2a387c500d300c41968c35131628dc03489bf05ee1df4131823b067e01fc22884c5089d01a62458441117605dc11a403d8016000429680310bd200f421482310f8a2bbc32984f500bf1294461403d800214b400585e9006200f402f80110862216404d405f801600f4000852d0bd2014e0188c4109f500f6000852d0bd208a4018867303ea2d8c1c38447089614a44758d4d005e0354111400b800214b4018800b007a089433981f50a52014c02f8371070e2d8c2258447139a23ac5d082b680bf2bbc13a843280a7000429481f50ce60894577852d084210944708b63002a00bc126839d09421424650844a807b002c000805f00d200f453389e9094221d201ec00100be002c296806b03d600f4035801500a6055c00581eb006200340f8818b00d20442035c01500d2000402f800b0a5a059c0358007046e0294250808d806200343038235080901ae000806b0842122c45d808d040d01ae10c8031001a0cb4255853c80d3000402f800b0a5a04d409b803c80a7000402f800b0a5a07ac0348165026a00f60008031001a00f44708bfd005e229c204850b0dde014c5ec840b084215e419f8c7d16461dc43b986b30e9221c43a64069801600c4006800100be14b40a78bcf0b96183c2108c7d0a7a2c8c3bb87bd0d220bc202fc031001a28dc02f832d137e1f145f789a50f6a17ec0348049146a0c12034c7970f1a1e3c04f806b09be157416c83cf022d017e1c58bef0716002c000852d0062003451b805f085619c41e2860f137e01a42bc887505ee12443be84d11156114c68440698a1a054c2ee405f96461dc43b5889318e2137c2ae805f00d21fe411787da80d31c3c1e785f90d5a0a8c5748cce80bf1e243c9878f03fe17e44b6400b8062003451b808f0016017c3e2898b00d2269417e80491526087418240698f321e6c1ff87890f1e1e2c2fc83b880bf002c047805f000201a4210848b117602360bb892a80d3262c0008031001a13fc29e838916461dc43b9873512d215941c183b30a3e16fc1ff822f1525002e02f8003000214b4018800d044a002c0468069012203fc0b4837b002a00bc2508a6681ff089400180010a5a2f94093801f00a22e9c14e80ff055d0236112852d0cea0dc400a808d02d101a60478031001a28dc0344091811e000424e8a6702ee13f2005c1e9001619d4047805f000214b4018800d146e01a401ec03d005e291c05e8150807b1284092400b83d20894047805f000214b40188a370c1e00f409584330672091c0488b7d1702049401782ff0016055419b412b825604940178a4702a300d42bf4125800a) (q (ReplayFast.packedGroup 6 0x1dd439687bb02b21ef20adc0a30af201ac0b087c5027319b409bc64d1562192a05fc13902c202fc09b82270712089410c87c3014615e41c582d7059e128c3d9827704ce08d434f87928273028c01c4137817e05840358579118604dc33a84210c1d04de0358161017e15e41d080a3151219b4307850b11ea23fa05fc0a30f8a02fc03581b10c1e194c0b085790a160c24535850d146e00c401b81e1135a0e4409b801702b604e403d415b971a262c0ad823683c3142c18484050ca2036414e41b182c215e4535806b0a160e84051842111ea17fc3258a88817f04ac01b8031171a30a405f81610af228dc4c5815b0362078411bc1f90aca11ec27341f998520f720f0c1f914cd06c605f822a82b72e3458b412b81461f12084c049065502fe11480a3146e04242bc816114d608a43e087c3146e00c401b8c29017e1f7c3ec87a10ab6149409540bf806e1ef43e087c30ab600dc61482290af2058453580bf02c2180423440bf8f3a02fc3db81e10ee6149457b414f92d627bc514409588aa11ba035c06b01460e2a035c7c1036214b40ad8a37029e00dc03587af0f4632543d4406b89be056c3db8579012a053c25187b3006e262c0ad8a370f8601ac5c685650d1a2a0a035c06b006e29944014235843e2fda0a7cca30f8902563e181b1012a00dc296814f0afa1f120a7ca3710361eb417087e2812b06c44c5852d02b61454614814f10361fc43d688070fc6203c0db83b30129053e61481b1131614b40ad8515146e1f0c0a787a905c21f7a0a7c12b0f4e053c3d0412b825608d412e822e846b115c3ee412b82561f6426f897c82570784117812b12c506c60ad87c3046a208c51b87670362246401b8a6510cd06c63b38a37103200dc0d842358fde15ec3f8415b8f861f04295815a844320944c442098ee21c3c23d83ea83bb1084687408b8a5a031c2c688e10dde022c01741d58b1a153a0c9cc35006e30a209cc079015a20ba092c64b0c9a0a1c4d64117807e1eca084c7e7103e0b843d840a38f8615f43e04067806e13ca01cc7c5006f028c01c80370cd6019c2ca85ab0b5208d424c8109005d019e01c803100ce126432485a70b3a073c51b8a35020e045c051873506f21f0a033c631092a0d240b780a3007215e401b866b0c9e07540338109005e16940fe839b146e1d9c51a80e109a2114c44c8125053e038c3d989a51321049613787570cc61dc43bb894b0e6a1a4414d8209033e1efa084c02b099d019e01c81d5006e19ac2cd88db00ce00bc51b8767146a033c14484d5134a34142298ab48147042401c80a30932169c2d58767146e073c2ce864908ea1254018863102de0d244c58107024a1dc43b586ad0de207fc3d982450f7601fc22c814a824b18b40b184590eae2022084c039014612642d38a37039e167432480370cd600c40a2898b020e042408bc77104ca18b2084c7351a4a1f02083c24704a208f43d940a38072028c3358037028a00c4327866f11fe075401783bb03fa134419780f9002611c41be8334814700e42bc80370cd600c405181d5020e04941448a3710fe00bc1dd859b03fa134407e80b113c61f0c238837d066614543da8a3513961e72083c0390146075424a80370cd6041c08b85950b5214ac017860f019e086426a84530c86262c3d98d05146e07fc3188495069219ac31687710dae1ab4084876909be278c3d64117820e28dc3d981ff0c6212541a480390146075401b866b02de1d9c51a8d050d561dac316845309aa134406786c2820f1ecc3188495069200e405181d5006e19ac0188b2d0b1e0a2c58c80cf1196341426a8453020e278c26481090ee21624316410983fe18c424a83490dae1ab4108804907c9041e68287c302e615844c740a38cd6193a039c1d5198900e633580730f6600c43188039014612540b7864d0c960d2412888cb04de11d424c8283020e045c26e880518221fec3f081090272278c0b94117850600c446587b304a218c41a486ad0d561c8c3b886d3022e0f2c22c843b0c5a0cfc2ab8cab1469045e33585370f6a1d5c11087c2820f00c446587b304a218c41a481070f6e1ee43d988cb09ba12fc38e831e820f20143f78c110ff60b6420783e712661c3c08440a38cd62694039c64d0c960a1c24c403980722694596866b00621254326864b15621454293852b0f721edc3dd87c113162c14440406785060a1401784990cd62f0201bc067165a00dc039842b0842102c4d28a370c620d2401887b90f6e1eec3e08b0505b2137c1cf406788421ee4210842b081600c403387bf0146225c3db87bb05b20b02051c631069200c438b8cf308ea236c3e087b70a32093c3dd40678f7e1084217842b0c620d243e18b19081628ac05184dd0f6e1e1c16c82ed07f6041c37b873d06320c6c21f80670b760caa083c73312e5028e26e842b08161c5c38d87330df61d043db82d905da10fc18c85bb09dd00de0398289050e00bc33584990c96166c2bc8125146e0a0401c863108420d24215840b0062045c131873d0e8622ac38e87c3006e1fdc3fe827d0fb500de45587c3046e1d1c44b8b190f82156c0ee8a1b086a00dc3f5827d0fb100de08387c30ab62c6417683fb006e1eec21b8345068618b434180a303261a7211bc815182208dc3f0426380e60a24143802f0cd61264325859b0f8610843dc8039024a) (ReplayFast.packedGroup 6 0x26946828cb71a1e010400d4009818e00bc027852d0b1a053409a8bbf061a002401f84a10116338c1468c1d085a11ca004cbbf061a31f42c6805f099204a43e28b8d012210142ff80ad001228bc4fd8bb2815b09340ec8cb700a2008405683c701be1754137855718461dc43bb870f0d222b1c0a881a281232ac406b8cb700820c0c4d280b680a70b9c02780c70a5a08a402981630a1a04d407584d7023e0e8452384290122016c20280d701a232dc03d804d02aa28bc1a98bd2823f1f144df8a69023e1f6c3ec87df05b211f422e815a823f047c38b800d02fd047e4558019153a1ecc01f8b8c81d70b9c09487c5186a1f0c07589bf030e1dc43b587350e1e1c6444980ed0b0616043dc8c2b0f6e103c1fe82d505b2147c5d886a508ce047a0c3c12901e600fc0ba87b281d703ac523416382521f142bc858d0b4230d43e1802f01d6055e4df80ed0efa22ac079803f022f00643d940f382321d5c0b140ed822e00fc17b40eb8852016c307830d0cf1014e114852d00220bec17f80530b1a14240d54053802208a4218852d018e02946a989e3009e143409a805713b601e407780f3060619e451789fb04d2153c1d781870ba5013e063852d006200dc2cf81390a1614341738135032e03ac027822902ae1f0c0cc80ed00a6076e4ef82530a9d03b63188349006200dc5c68a69119603b40ac41bf87ea056c38b8719106222ac3948941036e1faa0ccc0eb009e14b42cf822902ae1f0c0638139032e00dc01881370bfe06645348631069200c45c681bf0fee18540ac41bf8c620d240188b8d0b3e142c17380ed837e003407683f4837f17845ae40ed8e2e1c6c45586fb01da09645614199802202940298d5313be15ca0abc669026d03ae296859f0ca604da027c0310f761e1c01b852d0b3e04e406381970062055c154800d0f6a1ef43dc845701d6105425e872711561c7c21d833f13b2155c02741978b3e26b458585ff03c1042e4d68a5c80a70044029403b844a19cc0fa8533073a05a4085803a82e3107c0ed416d8baa175c286850b077e0f140cc8b450275006600c87c502da1b84455861704a200dc5c6862d12ba155c51a86530b12163c326826f187205ac2a7416d80320e2a05ec0bd011d006645580190f7a020622e865712b900660b686750102000436a88ab112e1ccc30b81ff02e205d40cb85e90c1e102c215842100320f043cc878d0f1e09d41e785f912661e1416a83ed0e42119c2918a81008a20fa00cc6d502e219d40ff8251032e183c210842b0816225c0248019037e071e13a87c2837f0bac54f87a2832f149c3e141718432089411381b0810302040b6c1710f6902064558081171a30dc4ae408181021b5445587bb02da065c10c8225036309440ff82110ed229d20cbc8ab01021eec0b686750c2e07fc116817507a21f0c578852704ea183c205842107c617e439084df04ce163453e81f70aaa08cc5e941758caa33820b6c2510bd2149c3e1865515a5020631888ab0c2e09440d88805182212cc3168c6b0aba15a42b586e10daa185c12881ff14ae065c27084eb010205d40b686a0836305c431888ab0c2e09440ff81310bee137439082a902a20f4440481b109622bbc0ee8421090625720d8c6d50e66047428d88a9042905c637088ab0cb221a41388557187205ac0d88a35052a1b54455825103fe2abc2308ad302e2075400041718daa22ac12883cb1006135c0b841b19156185c3ab87c2835b26fc01340238046007c23841a79a6e22ea0cac4310209028e0518ba30f8106066a888dd147d045e08b863682e715a411082da82c304c41e4414f8ac226243b588930ee21c3c31b863b0382160406188270e02053c1b082d3068d053e0d683ef00661b62095cb8d05521dfc38783ea82532f5401f8912822f03fc3dd41059376103416684bb020a29c2084c251022d02fe05f81b6813f047410d825912d6060404987710ad6080c10086d7013e0d9a05fc1bf0ee102de3d9891304a2006a057c05b061902ae295842b00da0f145a48147002607a417d833d11f2335a038c5e9044e03ec15b82b304d6069c01280b70166136c0c88331002d01be215833d01560cea036c5310ce20f14037806d00460dfc163406d80de02fc21585310ce2183c036810300e20e64055c2c505c501b6037842b0a6219c430780bf078a00dc47c8195058a00041cc8bd5072a01b4038840709b2042401681fd17a101be05f842b0a6219c430783c512221b3403884db09b20e8c095806f06422f44017858d092211c400f86d1058d01be2988671078a10ac30780bf0d9a01c426d812b122213641d1806d00de00dc0008bd517a60e54238801f01560b1c09486d102120be424b8cb7005e071c68e80af19f104266358475055212bc01489fd17a20e942bc81088257008c1c082c682130cb40b98372817f0f1433885310856004c1cc833d058a0874171406b8836042201cc0a3007201ac05f87b880d7028c3e2806b025606c43de80bf0f86028c0a7806b02c215e411a414f80622e341a48661146e053c3b887750e1e1cb43dd8d5d081a24cc49f843100220b341d5833c836306c40b080a300d615e43e2823582721ed20d8c79d0f8628dc170415b94e21c5c44b893282b3260c3f4412b817e1ee409580310f761f0c0ad812b18521edc0ac87bd08ae258c3e041598062))) (q (q (ReplayFast.packedGroup 6 0x16e02a87bd0f8a00f401f87bb08f214dc32b812908ba03bc21882290022016c2d8806480b726fc1e8805b000e0c5c0c285c30efa0c3c629824080b709845f2825313be016a02ac7bd0f8a00f401f87bb08f20f4432b812908ba1094040810d0efe1df438788ab0e3e245c4da8b5300ca2b4c21d8557048e0cfc586805515de1ed202ac537026601541148011058617040a0410d810231ac3de87c5007a00fc3dd84790cae04a422f831717ce1f14094865708f21094635845f0c6e15e429b8aef0a9208a400881db04c10206212853703d500f63de87c50cae04a43d980190dd61df4040803d08f21eec1c48000807b10943e2803d15de289400f82f4807b1ecc3e28389007902063de87c501021dc438780190e4e1c5c29b865708ba00344df8c2b1aba06543dc41018efa22ac078c1b70f8503be3e285490f7903ae26e85610e161c4438786ab0d1a1dc40cf820b0c59034e02780d281cf19ec07340c78cd2031a06fc4450f75037617287a280d71eec3e187c10f0e1edc28f84df07a201aa055c3710155035e2498820809b17e438b8719112e1dfc499804d07d503560b8800081a700c42cf850d0a160bfc17d8357019b072c15640cb8cd2149c063c595026d02de3d98631137e003a056c64f16b6192a052c127123e1e8a001c011140601e4077800281270bfc1de833a8123032c069807a811f28f416582b501a201ea045c3b308c6247a043c2b5005e0a9c327406988060c245f14065946a189a030c4dd0ff500ee15b803b0489016e2e0846a80af04c43d54053827a12140b0880880a3135c5a4806c809b0b4c102403d8c3a066a01dc1c30339008622c83d10c22158424486270ed6224c3788931029e10f200fc52f0602109c103401b844e026a00ac64d0c9631b44d64009809e1f14063852d0012006c4df801506e2029401d803d0bfe01342bc850b0a1a0b9c17d813500a6007c0288091007e338c65b806117b2112c1a78472803f002400a852d018e029401e85ff009e006c01d804d0af2142c17d850d026a014c010801f0aee016a029c0f100ae0a5a026c371188226fc09487c5009a0dc462089bf044a04a43e2852d148218dc3bf877d0e1e012c00880f11aa6014c35e89e1047e045a025cb8d0552357201ec009002a0dc4027803b1882006c4df81290f8a14b44f18c27007a142c2bc804b007e29043e186370efa04ac455823b036e217a01ec52d00120894307801513c60dc4027803b1882031c052801b137e04a43e2832900ca15e428482c302ca048408680690aa60cfc0268c27188226fc1548a41171a18dc3be812b0e3e00f2034c5791882155c2a28aeb0d0e29045c680d480cb0054173801b0012013c01d852d018e02944df82250f8a143409a81db02d207bc02d8aeb0aee0dd4343809080b714b428682e70036013c4df87c50a9e024c551403d887608ea01dc01500120894296858d158219cc53e81f50646177200ac0090a5a00542c6867314fa07d413a824d072e177200ac015009e329200ac52d0012089401d86750c1e102c2f48015009e006c09480c700b62e7401e405b85521f0c3dd845916b900f601e81351092016c2d0802f01ea05e40f782b917ca05a202dc50b1aaa0b743b7403b8036002414a804f0f8a14b4620803b0af2142c02d84750c6a29046238561007e1ecc600807f114a0404185405b8a5a013c3e28009052a006c01d85790a160b9c53489bf0312013c62087c50252006c4df852d00120a5401d85790a160b9c08b8a69007e0aa45c687c3037e056201dcc41137e04a401d804d807e012e3d9804b00321df2025c00d0c6d00ee6208a6902520aa45208b8d0c6e1dfc3be87830e1e1c64455872d0116302c1f580650f8620c4025862b04be0ec40ac401b8012089402781290f8a031c296805f003608c42f484290ca619cc3e1820700d20c1c1848b8d005e016c078840500f601dc23a808f008200ec23d804d048e27f412887b2809b021c1f7883109d204ba01dc04101722e3429d85790b061604286813502aa013411c884f048e0684012835d08f618ac3b8876b04121c3c37883ef1062105c3f5843b0d120b4c3818346803714b402f8009009e031c00a801b061200bc01d80ad094202dc3e18c410252343c3de80a90f6d02de07a80b6807709d401d40ad815a03d424b80b7884219d45f140ad825231043e18b8d05ae11ec5ae408b971a11ec273835080a70aac0b38169026a2f9200dc52d00be013c09487c5018e21dc53e850b0b4200bc204836f08161084620801b171a1f0c029847b0116091c04384e708b5022e4fe8ca1047d014e3d9825100a5021e38787710c55014e5c682930eea1cb43c387b70f7a29bc20e401b914e128429f88a5177d002602787c5018e14b40048a7d0a161f0c2d0802f00a6017c20484210852022c00d84a116fa1d8a029c52d0012142c2bc804f14fa1f0c61a812902ae1f12004c04f0f8a0b9c0298009137e021c049c03f01231ee43c387bb009210442428212810f26fc19689a50f6a021c3c3400980a6031c29683070612017c01780150012006c24b8421061a2efc066813517c618040d2401b809e1f0c61a852d00be005426481290f8a031c045803f0036269468281350242343c04981fb0491022e16b8c35171a04643ba82090e5a012406e401b977e1324094803f19c6) (ReplayFast.packedGroup 6 0x1d643df404d8f6e2d243da404b8f721ef4206866500362c64006800300621eec30a83d108ba26d412c80df041e1dc43b58775129e1c3c38c86f10e5a03945ab843b087a24fc18a817b071a01341db8a7b0e0a1adc007402d80361efa014c787184e006c58c800d000600c43dd861507a21ef422e8049122e1c2c38788870e2a1bc43b887bf087a26d43da866d0052020c2de87b30946038c2bc849f01721ee4240818b07b61e74177812d0a362cea014c00300621eec3c387bd122e117430a870f0ee226d43da82250cda0f4400d87bf1632137407580a10f8626940fa80ad09460a044f6849e8037013c00180290036031c3e1401b809e000c0698a35003600c43dd861507a21ef422e802c8053013c014800300621eec3de80c70095013e00d8029184e000c01887bb0c2a0f443de845d0a4e14ac040402d83be24d2014c01b000600c43dd861507a21ef4014852d009e28d41c4802d0272032c02d402d805a006c00180290712013c51a80310f7618541e887bd0b2a21f402d866d050a1192016c00300520e240278a35003600c43dd861507a21ef401685950b5216ac017836f00b619b4232405b818211740fc84b707d100b6014852d0a1500a6001801b0052032c1b48389146a000c018806a8053000c1c480cb00621eec3de802d161600e4014402d8006006c1c480cb032600c43dd861507a21ef422e839301520522014c1930c2a117451a88f300ca07e43b9809512d2029200dc02d0a5610c40f58003005a006c2958431018e00a402d82290022023c3288bcd0b520694284805c803719b400d405b8f7a000c016852b018e1f0c33080d3007200c43dd861508ba28d4032877312d21e744e287b4805b00a400180310f761ef4016805b00971f0c330804a80b719a4456404b8c2a0f4422e8060805b00a400180310f7618543de842908ca159c08580cb0ca619b42fe85ab05422f3406487c311e60e8423a8357020e016c51a822e8053000c01887bb0c2a1ef422e8077009610a4085802d005216ac14181b303a2073414e80cb17f60d5c02f87c2809701dc00180310f7618541e887bd08ba012c329866900c21f0a025c07714d2000c01887bb0c2a0f443de845d009614b405e81d701031f0c3308b5c809701dc534800d000600c43dd86150f7a117400b80810a4e181430187c31aa619840438b130b52038408a894f0f660964251804a810300c43dd8615017a04dc0eb897f0af22d643e188f3146a0a14330808b045d01de00180310f7618543de845d0a5610c41c480d3018e003401c8a350f8624d433087710eea1c3c38c872d00ee026c4f1822710da2c1408240778a5610c41c486450c02142c28682ff1182033c06c80770f72010454c406194d22d7202fc52d007201944e486610a2a28d4052405b88ba19842638942809b01842068a7107b62952025c45d0fca02a43ec404591261bc431d8637038210ec21e80c3071e09ea019c0490f1900762b08c02801f00cc04c80848007000c3de87c50cae04a422e800f0f760f4423c801d18d61edc3df804d082e137458785190e161c3c04e89790ad215ac44986f10d3618ec0e08153087900763de87c5001e1eec00e800302521174022804b0ee20156387804d93561eda025c6730a4e195c5a980650aae00242c6814d0baa074c36f813b021e1542022c0f10f8a11e432b845d0ee21dd4387872d063a025201ec03912a20192007c001003a000c3de87c50cae003c005c0090015003e01f87b3000204a400784e9137e07cc29386730461007600187b70f7a11743e28657000600743dd80450eea1cb43b586930ee21c3c01f832d0f6600f40948417180a0b6454d82f704f20fa41f885f307aa1ed4125835a803b11743db89ab0e1e1dc4094845d003900f63e2865708ba1df44558045007a1eea022c1290c5600fc682403d825211743e286570efa22ac315877f0e1e26ac12c87d8803b26d43da4003807a1efc3de8003007a011426e87bd000600f427985b90f8a00043dd847907a231ac1888657025211743ce8d5d0f0e146c573870b112e1c3c20c817311261c9c04e8a9b03820072022c4f30f8a04a45a487bf0cae11743ce87b50a36027a01ec52b00be00f429580030f7a1f1432b812908ba00344df8045010202dc01f804b05fe0bec0268637062e15e42868357030604ea026c7bd0f8a195c0018045016e00fc08087ba80970ddc285850f021e15e42d08b6906be0fda022c9bf007a14ac00187bd0f8a195c094845d1692003c61387b3007e0aa40228a7d03be0192022c2e705fe0bec0228557146a2aac0a6858d0276043c1ab40458cae02240af403d871214ac27c83110f7a1f1432b812908ba00344df8045030200fc3dc87c30f760aa420681b70ac21dc421c8089007a1132022c9bf09f21f1432b812908ba1ee40d4840d079e00fc3dd804d031a0b9c53e8a3500ca10e42268771007b01140f182be80071ef43e286570252117429b803d007e1eec1e88055137e016c02580ef086208a400889e3001219e4294806501261dac01788930de202446a98ab70d7206ec181800304d9012e02d8055137e1ef43e2803d007e1eec23c804b001202063de865708ba028a02dc05b09e6012e02a89bf0f7a1f1401e803f0f7611e429b86570252117457781f50ce62d2420589650af218dc3bf870f0095)) (q (ReplayFast.packedGroup 6 0x4fc0e68111000a34da014c02100021eec0018015001e002c00b842f006e04a463588e9004f11641e888f10f7e1edc26e82d902ba08341ec402180060054057801f0ce2003c0058017085e149c47088750bd2183c209829d005e143410c80590642074c20284cb0aae01d4020830302f9007e0058003002a10bc007803702521f0c00f8021015e00e40178027044e1814220829d0192041c2b08029005a24040d38356804f000c00a8021015e007c01c802f001e002c00b842f006e009c015803102d6072c0e7803b03ce01e445d83030f761ecc1968459038900ee0018015004202bc00f8039005e00c40e5800b0246003c01381bd19f2341451a802c8073124c0bb40318056041c001800f002a002c00f8021004e1f0c01b8129005200c42ab854f146900c600180370252003c00a800b0f86007c0108027005200ac31487770d2200b45bd87b3065a2932016c003006e04a431487710e6a003c00588f3045e0eb43e1402991e6168c51a8c8b045e00a43b8402b8006003c00a800b003e008401387c3002e10bc01b81290f8a354c6298acd182a0a341488bfb007e0734079835709821dc2014c7350759009e00b842f0cea03ec272819100d201ec4f08493080200bc16f802700e6230428940278cea10bc1228070804300543e1800f0016005c001842f006e0084015811b0cea03ec1138d53012200ea00fc7c30016003c00180370f8a000402b84770f7611641b2400b8006005401b87c509ae1f0c09887bf000600dc3e2800b0f76005426b87c30ac22f243b88735001e00241bc4015802a002c3dd800f000600dc3e2899f003e009c226841b0f6d009e00587bb08b20f4400780030ac2009c3b8870f0dae2a441f787f309da09d40c787d8804f28d4004856100161eec22c83d1001e000c01b81290c5607c401382d90fb209d43f94027806e1f143e182750fb21f8420d85f70a3213744c9820b1939007e4cf801500161eec22c83d1001e000c01b87c507820fbc387877103e22f243c5856104ea1e6200ac00f002a007600987ba80371cd438786d701ba047400d8049043e0fbc57982170392011c12f88ce803704743c683c10a462a041f7888505a215ac2b484e31085005600a801b0ee1005601f87b30002000c01b87c502ea2c6c3e18557146a19c42938014803700fc3d986d7010606c200ac1f703a9004e1e882f2802316340a68a7d03722a8c5cb8872801f000c01b87c5001e1ecc00e8051002601b44e08011137e002c3dd87b515920a943c7400b80160002008c003003a004c06a80110f75004e29883c500a20dc44d3801b0026124c24b80151519007600787b3000600dc3e2802901aa1eec00f83710712029c1288ad3004e1f0c3b880570e6a148400e401f800600a406a87bb006e003c3d987c511f6341456987770d22007c4e08a4c803f003c001802901aa1eec01b8d050f8a23ec56987710dae13cc3d981ff003e0f32014c003006e003c01487c511f61ecc094801900421df40168001051e014c54a4029800600dc00787c506e2029c010c7b3035a1f12007c003006e1f14116803f001e00a40108295014e000c01b89bf0f7604a43e287c301fe11642b089890ed60f440224021800600dc0078029007e1eec22c81290f8a23ec01087c302321dac449802d00a60a3c5f3402d8f8a00244df803901d900ae00180370f8a23ec01f87bb08b20f4409481190ed6224c378802b090a17e45728063007a10ec21e826f0af20cfc03f854d047e03a40d74021800600dc3e2800f005223ec01f87bb00421f0a015c7a505c21f6a010c7b9137e1214010879c805300fc2158051078a19c400d802909a2136407e8023190602c40678ac4805310ac02886710a62183c014803f006e12bc4fe80d106da0e540814029878a00ac07e8a09176e28f200dc531078a02ac4d3814707460f82007c03f0f76000c215800f00a20f14338853101ae00440a289a70026125c366801580de00bc1bf88e28023000c3388389006e31ac21585310c1e086402885b902521f1403681430f6a11641e88659153a09643b887770e1e1b5c348878703c601240c7804307de095c0da82d301cd003e001842b070a003603380038036000c0b7801b0f7e1ef400180310f76006c006800f002a194c336861507a2117426e8029005a14dc212804b04060f4c3e180bf01d62c940898d5d036a08a4008809704c20794521404b800600c43dd861507a21ef422e858912950056007800300621eec3de8015005b117402a877101e10056025802d001a003c00a800300621eec30a83d10f7a11742128145032620cc23a89ad09ba1b1c3d9812504e60a1c0e78065048a1dac03f86f10295012e016800f0053000c01887bb0f7a1f0c66980be802b006c0b78002801f003400d800300621eec1e887bd08ba0054014816f001d00a611189a4802b19a401887bb0c2a1d9c1b488db0b1e11d44d68125002a19340e68d050aae1554316833f0971003e00180310f7618541e887bd08ba1ab43b882230f66094431686690aae28d42c78014801b006c00180310f761ef40068b1900521ee420686610c2a0f4422e81b70ee21dac3ba870f0e321bc439683eb16ae2aa4571843b087a250425e82bb009602ec35686c70d76003a025c40d14e22aa452a40298f72012c01487c3003600343de845d009a) (ReplayFast.packedGroup 5 0x1a000c01b87c50016195400781c70006003c00a8001085e0bcc001842f001e17cc15481090bde0f3c17587e906821e3a000c003006e1f1400586550ca6003c3e180010f76001c0028012800f00043dd8459002a0aa400180370f8a003c00586550f86002451a81290a4e17a41f181f3090a001c39187710efe052c316807f048e094400887b3047e090c13f887f019a1432008c003006e04a43e2850b06ee143c2bc810f0c8209bc08340078552006a000c003006e1f14007800b0caa1f0c00a8009146a194c0948001007e149c3d9860f0bd2006412882190e2e0044285859706ee001c51a80c501ea124427884d50886005a008c1f318de09441738011002e11d40bf4017888e114c663862c802b002400180370f8a002c32a865308420054000848b00721f0c2018527060e023430740158f760f44001800f084200dc3e2800b0caa194c00a80170f86149c2f482f2802f0894296860e802b071c3dd83d10ca61f0c00282f2801b000c005803717de1f12004c009000600dc3e2800b0caa194c00787c3001a00545f78005885e000400b8227032217a407d807b0046036c014800504a9005600180370f8a003c004800b0caa1f0c00680010039003600680090016194c0078003006e1f142c68527029a142c30782e70372102c2178421002221cc551803f0f760aa422c83e30bf21214240815b05b200ca008c03505b9003600180370f8a002c32a87c3002a00240058653001e000c2c68527029a08cc28580cd001a2f4c439400d8b1a149c0a680cd0a9e27ec07c856f007e16440088607001900560048003006e1f140058653001e23ec293858d0a1608cc0a6822b085e06e401280f7019a153c439836305921644193800d89162f2a004c009000600dc3e2800b0cb2003411287b4801b000c01b87c500161964329800f001a09d429987d90fc2183c31984210649002e0078003006e04a400a842f0016005c00f8671004200a401385270c1e0864016816d0a1a142c015855703a2072c1938107059218a42aa87710da21b5c0d7823d168d00b600180370042005400f8027137e003c0058017005204a43e285790b1a03b451a877d115600645e483590f6500ae286850b0276001c19340278006003c00a800b002e007c0108029006e04a4000828f004e1eea011c07d09a6136401180b5187900a6338842f0bd203ec113807b0236354c06d82b70ba23032010c003003e19c4007800b002e005401b8129015e008400087bb005231ac01382270322001401783bf0926108a002c0fb03da126c15b825b0166))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650183 : (runProg 6 (evenMask 217) (s1650183,get4 s1650183 0) p1650183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h27 h60 h91 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4048 u27 27) u90 90) u91 91)
  have u42 := (R (R (R Z4066 u27 27) u91 91) u106 106)
  have u50 := (R (R (R Z4070 u27 27) u91 91) u114 114)
  have u62 := (R (R (R Z4075 u27 27) u91 91) u126 126)
  have good : Claims4 f s1650183 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4131,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 (R u26 Z1225 26) 57),Z2214,(R u124 (R u122 Z3091 122) 124)⟩,⟨Z590,Z1564,Z2390,Z3320⟩,⟨(R Z789 u72 72),Z1780,Z2620,Z3663⟩,⟨Z1043,(R u70 Z1951 70),Z2814,Z3884⟩⟩,⟨⟨(R u70 Z278 70),Z1392,(R u124 Z2255 124),(R u57 Z3123 57)⟩,⟨(R u6 Z650 6),Z1615,Z2421,Z3378⟩,⟨Z872,Z1829,(R u50 Z2660 50),Z3735⟩,⟨(R u70 Z1091 70),(R u71 Z2000 71),Z2844,Z4035⟩⟩,⟨⟨Z421,(R Z1478 u125 125),Z2306,Z3237⟩,⟨(R u7 Z697 7),(R u1 Z1659 1),Z2460,Z3470⟩,⟨(R (R Z950 u67 67) u91 91),Z1858,Z2721,Z3789⟩,⟨(R u7 Z1130 7),Z2048,Z2881,(R (R Z4072 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u62 (R u26 Z1500 26) 62),(R u62 Z2343 62),(R u62 Z3278 62)⟩,⟨Z739,(R (R (R Z1743 u66 66) u106 106) u114 114),(R u57 (R u50 Z2496 50) 57),Z3591⟩,⟨Z999,(R u6 Z1912 6),(R u62 (R u50 Z2764 50) 62),Z3841⟩,⟨Z1181,(R u42 Z2124 42),(R u57 Z2919 57),Z4096⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4136,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u26 Z1271 26),(R (R Z2222 u105 105) u123 123),(R u124 Z3095 124)⟩,⟨Z607,Z1576,Z2401,Z3328⟩,⟨(R u1 Z811 1),Z1789,Z2639,Z3696⟩,⟨(R Z1053 u69 69),(R u7 Z1967 7),Z2823,Z4018⟩⟩,⟨⟨(R u71 Z311 71),(R u124 Z1421 124),(R u124 Z2259 124),(R u62 (R Z3180 u58 58) 62)⟩,⟨(R u70 Z667 70),Z1621,Z2427,Z3385⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1834,Z2680,Z3760⟩,⟨(R u70 Z1099 70),Z2005,Z2849,Z4040⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R u26 Z1482 26),(R Z2324 u105 105),Z3257⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),Z2466,Z3519⟩,⟨Z966,(R Z1876 u5 5),Z2736,Z3806⟩,⟨(R u71 Z1146 71),(R Z2060 u72 72),Z2890,Z4078⟩⟩,⟨⟨Z550,(R (R Z1530 u90 90) u126 126),Z2357,(R u124 Z3295 124)⟩,⟨Z755,Z1749,(R u50 Z2547 50),Z3613⟩,⟨Z1003,(R u6 Z1921 6),(R u62 (R u50 Z2770 50) 62),Z3868⟩,⟨Z1194,(R (R u42 Z2138 42) u58 58),(R u57 Z2923 57),Z4103⟩⟩⟩,⟨⟨⟨⟨Z187,Z4143,Z187,Z187⟩,(R (R u26 Z1292 26) u58 58),(R u42 Z2227 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z622,(R Z1585 u91 91),Z2412,Z3339⟩,⟨(R (R Z840 u89 89) u113 113),Z1799,(R Z2645 u123 123),Z3712⟩,⟨(R u6 Z1063 6),(R u7 Z1976 7),Z2835,Z4023⟩⟩,⟨⟨Z368,Z1450,(R u124 Z2269 124),Z3211⟩,⟨(R u70 Z674 70),Z1635,Z2435,Z3427⟩,⟨(R (R Z924 u3 3) u27 27),Z1844,(R u124 Z2690 124),Z3775⟩,⟨Z1105,Z2025,Z2855,Z4047⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R u62 (R u26 Z1488 26) 62),(R (R Z2328 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z721 71),(R u50 Z1696 50),Z2482,Z3546⟩,⟨Z979,Z1889,(R Z2750 u125 125),Z3828⟩,⟨(R u71 Z1153 71),(R u57 (R u42 Z2070 42) 57),Z2904,Z4084⟩⟩,⟨⟨Z570,Z1538,(R (R Z2380 u106 106) u126 126),(R u124 Z3307 124)⟩,⟨Z771,Z1763,(R (R u50 Z2563 50) u58 58),Z3620⟩,⟨Z1022,(R u70 Z1938 70),(R (R Z2800 u114 114) u126 126),Z3876⟩,⟨Z1202,(R (R u42 Z2143 42) u58 58),(R u57 Z2927 57),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4157,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1375,(R u42 Z2236 42),(R u57 Z3116 57)⟩,⟨(R u6 Z638 6),Z1609,Z2416,Z3372⟩,⟨(R u26 Z856 26),Z1820,(R u50 Z2650 50),Z3719⟩,⟨(R u6 Z1073 6),(R u71 Z1993 71),Z2839,Z4028⟩⟩,⟨⟨(R u65 Z396 65),Z1462,Z2285,Z3233⟩,⟨Z686,Z1639,Z2450,Z3443⟩,⟨Z937,Z1849,(R Z2696 u114 114),Z3782⟩,⟨(R u7 Z1120 7),(R Z2035 u8 8),Z2859,(R (R Z4067 u27 27) u91 91)⟩⟩,⟨⟨Z504,(R u62 (R u26 Z1494 26) 62),(R u62 (R u42 Z2335 42) 62),(R u62 Z3268 62)⟩,⟨(R u71 Z729 71),(R u50 (R u42 Z1707 42) 50),Z2486,Z3568⟩,⟨Z991,(R Z1901 u69 69),(R u50 Z2754 50),Z3835⟩,⟨Z1163,(R u57 Z2078 57),Z2908,Z4090⟩⟩,⟨⟨Z577,Z1550,Z2385,(R Z3314 u126 126)⟩,⟨Z781,Z1774,Z2594,Z3654⟩,⟨Z1035,(R u70 Z1946 70),Z2806,Z3880⟩,⟨(R Z1212 u72 72),Z2193,(R u57 Z3011 57),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 (R u26 Z1226 26) 57),(R (R Z2217 u105 105) u123 123),(R u124 (R u122 Z3092 122) 124)⟩,⟨Z599,Z1569,Z2392,Z3321⟩,⟨(R u1 Z798 1),Z1783,Z2626,Z3670⟩,⟨Z1045,Z1952,Z2815,Z3885⟩⟩,⟨⟨(R u70 Z279 70),Z1418,Z2256,(R u57 Z3124 57)⟩,⟨(R u6 Z653 6),Z1618,Z2422,Z3380⟩,⟨(R (R Z892 u66 66) u90 90),Z1830,(R u50 Z2663 50),Z3737⟩,⟨(R u70 Z1093 70),(R u71 Z2002 71),Z2845,Z4036⟩⟩,⟨⟨(R u26 Z424 26),(R (R Z1479 u89 89) u125 125),Z2311,Z3245⟩,⟨(R u7 Z700 7),Z1661,Z2461,Z3472⟩,⟨Z951,Z1860,Z2722,Z3791⟩,⟨(R u71 Z1139 71),Z2051,Z2883,(R (R Z4073 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1509,(R u62 Z2345 62),(R u62 Z3279 62)⟩,⟨Z746,(R (R (R Z1744 u66 66) u106 106) u114 114),(R u57 (R u50 Z2497 50) 57),Z3593⟩,⟨Z1000,(R u6 Z1915 6),(R u50 Z2765 50),Z3854⟩,⟨(R Z1184 u8 8),(R u42 Z2126 42),(R u57 Z2920 57),Z4097⟩⟩⟩,⟨⟨⟨⟨Z161,Z4139,Z161,Z161⟩,(R u26 Z1274 26),Z2223,(R u124 Z3096 124)⟩,⟨Z610,(R Z1581 u91 91),Z2409,Z3333⟩,⟨(R u65 Z821 65),(R Z1794 u67 67),(R (R Z2641 u113 113) u123 123),Z3707⟩,⟨(R Z1054 u69 69),(R u7 Z1968 7),Z2824,Z4019⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1422 u90 90) u91 91),(R u124 Z2266 124),(R u62 (R Z3181 u58 58) 62)⟩,⟨(R u70 Z668 70),Z1628,Z2430,Z3386⟩,⟨Z898,Z1837,(R u124 Z2681 124),Z3761⟩,⟨(R u70 Z1100 70),Z2011,Z2850,Z4042⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R u62 Z1485 62),(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R (R Z1687 u105 105) u113 113),Z2470,Z3522⟩,⟨Z969,Z1880,Z2742,Z3823⟩,⟨(R u71 Z1148 71),(R Z2061 u72 72),Z2894,Z4080⟩⟩,⟨⟨Z553,(R (R Z1532 u90 90) u126 126),Z2359,(R u124 Z3296 124)⟩,⟨Z758,Z1752,(R u50 Z2548 50),Z3615⟩,⟨Z1004,(R u6 Z1923 6),(R u62 (R u50 Z2771 50) 62),Z3873⟩,⟨Z1196,(R (R u42 Z2140 42) u58 58),(R u57 Z2924 57),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4146,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R u26 Z1293 26) u58 58),Z2228,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z625,(R Z1586 u91 91),Z2413,Z3341⟩,⟨Z845,Z1800,(R (R Z2646 u113 113) u123 123),Z3713⟩,⟨(R u6 Z1065 6),(R u7 Z1978 7),Z2836,Z4024⟩⟩,⟨⟨(R u1 Z373 1),Z1451,(R Z2271 u106 106),Z3219⟩,⟨(R u70 Z676 70),Z1636,Z2437,Z3434⟩,⟨Z925,Z1846,(R u124 Z2691 124),Z3776⟩,⟨Z1110,Z2028,Z2856,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z474,(R u62 Z1490 62),Z2329,Z3264⟩,⟨(R u71 Z723 71),(R u50 (R u42 Z1701 42) 50),Z2483,Z3563⟩,⟨Z982,Z1892,(R (R Z2751 u113 113) u125 125),Z3829⟩,⟨(R u71 Z1155 71),(R u57 (R u42 Z2072 42) 57),Z2905,Z4085⟩⟩,⟨⟨Z574,Z1543,(R (R Z2381 u106 106) u126 126),(R u124 Z3308 124)⟩,⟨Z772,(R Z1768 u3 3),(R (R u50 Z2565 50) u58 58),Z3623⟩,⟨(R Z1025 u5 5),(R u70 Z1940 70),(R (R Z2801 u114 114) u126 126),Z3877⟩,⟨Z1204,Z2170,(R u57 Z2928 57),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4158,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u26 Z1386 26),(R u42 Z2238 42),(R u57 Z3117 57)⟩,⟨(R u6 Z644 6),Z1610,Z2418,Z3373⟩,⟨(R u50 Z858 50),Z1823,(R u50 Z2651 50),Z3721⟩,⟨(R u6 Z1074 6),(R u71 Z1994 71),Z2840,Z4031⟩⟩,⟨⟨(R u65 Z399 65),Z1468,Z2297,Z3234⟩,⟨(R u7 Z691 7),(R u1 Z1644 1),Z2456,Z3445⟩,⟨(R (R Z945 u67 67) u91 91),Z1850,Z2700,Z3784⟩,⟨(R u7 Z1124 7),Z2042,Z2862,(R (R Z4068 u27 27) u91 91)⟩⟩,⟨⟨Z507,(R u62 Z1496 62),(R u42 Z2340 42),Z3272⟩,⟨(R u71 Z730 71),(R u50 (R u42 Z1710 42) 50),Z2487,Z3569⟩,⟨Z992,(R Z1904 u69 69),(R u62 Z2755 62),Z3837⟩,⟨Z1172,(R u57 Z2080 57),Z2909,Z4092⟩⟩,⟨⟨Z578,(R Z1555 u27 27),Z2387,Z3317⟩,⟨Z784,Z1775,Z2615,Z3656⟩,⟨Z1037,(R u70 Z1947 70),Z2807,Z3881⟩,⟨(R Z1213 u72 72),Z2194,(R u57 Z3013 57),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1234 57),(R (R Z2219 u105 105) u123 123),(R u124 (R u122 Z3093 122) 124)⟩,⟨(R Z601 u5 5),Z1570,Z2394,Z3323⟩,⟨(R u1 Z804 1),Z1784,Z2627,Z3689⟩,⟨Z1048,Z1958,Z2817,Z4015⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u124 Z1419 124),(R u124 Z2257 124),(R u62 Z3172 62)⟩,⟨(R u70 Z661 70),Z1619,Z2424,Z3382⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1832,Z2666,Z3756⟩,⟨(R u70 Z1095 70),(R u71 Z2003 71),Z2846,Z4038⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R (R Z1480 u89 89) u125 125),Z2317,Z3246⟩,⟨(R u7 Z701 7),(R u65 Z1670 65),Z2464,Z3501⟩,⟨Z952,Z1869,Z2729,Z3801⟩,⟨(R u71 Z1142 71),Z2054,Z2884,(R (R Z4076 u27 27) u91 91)⟩⟩,⟨⟨Z527,Z1510,(R u62 (R u42 Z2346 42) 62),(R u62 Z3280 62)⟩,⟨Z749,(R (R (R Z1745 u66 66) u106 106) u114 114),(R u57 Z2499 57),Z3596⟩,⟨Z1001,(R u6 Z1918 6),(R u50 Z2766 50),Z3861⟩,⟨(R Z1186 u8 8),(R u42 Z2132 42),(R u57 Z2921 57),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4141,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u26 Z1277 26),(R u42 Z2224 42),(R u124 Z3097 124)⟩,⟨Z616,(R Z1582 u91 91),Z2410,Z3335⟩,⟨(R u65 Z824 65),(R Z1795 u67 67),(R (R Z2642 u113 113) u123 123),Z3708⟩,⟨(R Z1056 u69 69),(R u7 Z1971 7),Z2833,Z4020⟩⟩,⟨⟨(R u71 Z313 71),Z1428,Z2267,(R u62 (R Z3183 u58 58) 62)⟩,⟨(R u70 Z670 70),Z1630,Z2433,Z3388⟩,⟨Z902,Z1839,(R u124 Z2682 124),Z3762⟩,⟨(R u70 Z1102 70),Z2019,Z2853,Z4043⟩⟩,⟨⟨Z448,(R u26 Z1486 26),(R Z2326 u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z717 71),Z1693,Z2477,Z3524⟩,⟨Z974,Z1883,(R (R Z2747 u113 113) u125 125),Z3826⟩,⟨(R u71 Z1150 71),(R Z2062 u72 72),Z2899,Z4081⟩⟩,⟨⟨Z561,(R (R Z1533 u90 90) u126 126),(R (R Z2376 u106 106) u126 126),(R u124 Z3297 124)⟩,⟨(R Z760 u8 8),Z1754,(R u50 Z2560 50),Z3616⟩,⟨Z1009,(R u6 Z1925 6),Z2782,Z3874⟩,⟨Z1198,(R (R u42 Z2141 42) u58 58),(R u57 Z2925 57),Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4153,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R u26 Z1294 26) u58 58),Z2230,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z627 u69 69),Z1587,Z2414,Z3352⟩,⟨(R u26 Z847 26),Z1801,Z2647,Z3716⟩,⟨(R u6 Z1067 6),(R u71 Z1988 71),Z2837,Z4026⟩⟩,⟨⟨(R u1 Z379 1),Z1453,Z2276,Z3231⟩,⟨(R u70 Z677 70),Z1637,Z2440,Z3437⟩,⟨Z928,Z1847,Z2692,Z3778⟩,⟨(R u7 Z1116 7),(R Z2033 u8 8),Z2857,(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u62 Z1491 62),(R u42 Z2330 42),(R u62 Z3266 62)⟩,⟨(R u71 Z726 71),(R u42 Z1704 42),Z2484,Z3564⟩,⟨Z983,Z1895,(R (R Z2752 u113 113) u125 125),Z3830⟩,⟨(R u71 Z1156 71),(R u57 (R u42 Z2074 42) 57),Z2906,Z4086⟩⟩,⟨⟨Z575,Z1544,Z2382,(R u124 Z3309 124)⟩,⟨Z775,(R Z1769 u3 3),(R (R u50 Z2566 50) u58 58),Z3651⟩,⟨(R Z1027 u5 5),(R u70 Z1941 70),(R (R Z2804 u114 114) u126 126),Z3878⟩,⟨Z1207,Z2191,(R (R u57 Z2929 57) u58 58),Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4161,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u26 Z1387 26),Z2241,(R u57 Z3118 57)⟩,⟨(R u6 Z647 6),Z1611,Z2419,Z3375⟩,⟨(R u50 (R u26 Z860 26) 50),Z1825,Z2653,Z3722⟩,⟨(R u70 Z1086 70),(R u71 Z1997 71),Z2841,(R (R Z4033 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1476 u89 89) u125 125),Z2299,Z3235⟩,⟨(R u7 Z694 7),(R u1 Z1650 1),Z2458,Z3446⟩,⟨(R (R Z948 u67 67) u91 91),Z1851,Z2712,Z3786⟩,⟨(R u7 Z1126 7),Z2043,Z2865,(R (R Z4069 u27 27) u91 91)⟩⟩,⟨⟨Z513,(R u62 Z1497 62),(R u62 (R u42 Z2341 42) 62),Z3273⟩,⟨(R u71 Z732 71),Z1720,(R u57 (R u50 Z2490 50) 57),Z3570⟩,⟨Z994,Z1905,(R u62 (R u50 Z2758 50) 62),Z3839⟩,⟨Z1176,(R u42 Z2119 42),Z2910,Z4093⟩⟩,⟨⟨Z579,Z1562,Z2388,Z3318⟩,⟨(R Z786 u72 72),Z1777,Z2616,Z3658⟩,⟨Z1039,(R u70 Z1949 70),Z2808,Z3882⟩,⟨(R Z1214 u72 72),Z2196,(R u124 (R u122 Z3089 122) 124),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4135,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1235 57),(R (R Z2220 u105 105) u123 123),(R u124 (R u122 Z3094 122) 124)⟩,⟨(R Z602 u5 5),Z1575,Z2399,Z3327⟩,⟨(R u1 Z809 1),Z1786,Z2630,Z3690⟩,⟨(R Z1051 u69 69),(R u7 Z1962 7),Z2821,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u124 Z1420 124),Z2258,(R u62 (R Z3179 u58 58) 62)⟩,⟨(R u70 Z664 70),Z1620,Z2425,Z3384⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1833,(R u124 Z2678 124),Z3759⟩,⟨(R u70 Z1097 70),(R u71 Z2004 71),Z2847,Z4039⟩⟩,⟨⟨(R u26 Z433 26),Z1481,(R (R Z2323 u105 105) u125 125),Z3247⟩,⟨(R u7 Z703 7),(R u65 Z1673 65),Z2465,Z3510⟩,⟨Z962,(R Z1875 u5 5),Z2730,Z3803⟩,⟨(R u71 Z1144 71),(R Z2059 u72 72),Z2885,Z4077⟩⟩,⟨⟨Z529,(R (R Z1529 u90 90) u126 126),(R u62 (R u42 Z2348 42) 62),Z3284⟩,⟨Z751,Z1746,(R u57 Z2505 57),Z3610⟩,⟨Z1002,(R u6 Z1920 6),(R u62 Z2768 62),Z3866⟩,⟨Z1191,(R u42 Z2135 42),(R u57 Z2922 57),Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4142,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R u26 Z1291 26) u58 58),(R u42 Z2225 42),(R u124 (R Z3103 u123 123) 124)⟩,⟨Z619,(R Z1583 u91 91),Z2411,Z3337⟩,⟨(R u65 Z830 65),(R Z1798 u67 67),(R (R Z2644 u113 113) u123 123),Z3710⟩,⟨Z1057,(R u7 Z1974 7),Z2834,Z4022⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1440,(R u124 Z2268 124),(R u62 (R Z3184 u58 58) 62)⟩,⟨(R u70 Z673 70),Z1634,Z2434,Z3390⟩,⟨Z905,Z1841,Z2683,Z3763⟩,⟨(R u70 Z1103 70),Z2023,Z2854,Z4044⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R u26 Z1487 26),(R (R Z2327 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z720 71),(R u42 Z1695 42),Z2479,Z3545⟩,⟨Z978,Z1886,(R (R Z2748 u113 113) u125 125),Z3827⟩,⟨(R u71 Z1152 71),(R u57 (R u42 Z2067 42) 57),Z2902,Z4082⟩⟩,⟨⟨Z567,Z1534,(R (R Z2378 u106 106) u126 126),Z3300⟩,⟨Z766,Z1760,(R (R u50 Z2562 50) u58 58),Z3619⟩,⟨Z1013,(R u70 Z1935 70),Z2783,Z3875⟩,⟨Z1200,(R (R u42 Z2142 42) u58 58),(R u57 Z2926 57),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4154,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R (R u26 Z1295 26) u58 58),(R u42 Z2234 42),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z633,Z1595,Z2415,Z3353⟩,⟨(R u50 (R u26 Z854 26) 50),Z1805,(R u50 Z2648 50),Z3718⟩,⟨(R u6 Z1071 6),(R u71 Z1991 71),Z2838,Z4027⟩⟩,⟨⟨(R u1 Z382 1),Z1457,Z2278,Z3232⟩,⟨(R u70 Z679 70),Z1638,Z2444,Z3441⟩,⟨Z931,Z1848,(R u124 Z2693 124),Z3780⟩,⟨(R u7 Z1118 7),(R Z2034 u8 8),Z2858,(R (R Z4065 u27 27) u91 91)⟩⟩,⟨⟨Z501,(R u26 Z1492 26),(R u62 Z2332 62),(R u62 Z3267 62)⟩,⟨(R u71 Z727 71),(R u50 Z1705 50),Z2485,Z3566⟩,⟨Z988,(R Z1900 u69 69),Z2753,Z3833⟩,⟨Z1158,(R u57 Z2076 57),Z2907,Z4089⟩⟩,⟨⟨Z576,Z1549,Z2383,Z3310⟩,⟨Z778,Z1773,(R (R u50 Z2567 50) u58 58),Z3653⟩,⟨Z1032,(R u70 Z1944 70),(R (R Z2805 u114 114) u126 126),Z3879⟩,⟨(R Z1210 u72 72),Z2192,(R u57 Z3010 57),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4164,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1389 26),Z2254,(R u57 Z3122 57)⟩,⟨(R u6 Z648 6),Z1613,Z2420,Z3376⟩,⟨(R u50 (R u26 Z863 26) 50),Z1828,(R u50 Z2659 50),Z3733⟩,⟨(R u70 Z1089 70),(R u71 Z1999 71),Z2843,Z4034⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1477 u89 89) u125 125),Z2304,Z3236⟩,⟨(R u7 Z695 7),(R u1 Z1653 1),Z2459,Z3469⟩,⟨(R (R Z949 u67 67) u91 91),Z1852,Z2713,Z3787⟩,⟨(R u7 Z1127 7),Z2045,Z2880,(R (R Z4071 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u62 (R u26 Z1499 26) 62),(R u42 Z2342 42),Z3274⟩,⟨Z735,(R (R Z1742 u66 66) u114 114),(R u57 (R u50 Z2493 50) 57),Z3589⟩,⟨Z998,(R u6 Z1909 6),(R u62 Z2761 62),Z3840⟩,⟨Z1178,(R u42 Z2121 42),Z2911,Z4094⟩⟩,⟨⟨Z580,Z1563,Z2389,Z3319⟩,⟨(R Z787 u72 72),Z1778,Z2618,Z3661⟩,⟨Z1041,(R u70 Z1950 70),Z2811,Z3883⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2201,(R u124 (R u122 Z3090 122) 124),Z4128⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650183 ok1650183)
